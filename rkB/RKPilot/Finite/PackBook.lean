module
public import RKPilot.Finite.PackLimit

/-! Sparse input records. The low five bits encode step degree, the next five spatial degree and the remaining bits the signed integer coefficient. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

abbrev Book := Key → List ℕ

namespace Book
def degX (u : ℕ) := u/32%32
def degH (u : ℕ) := u%32
def mag (u : ℕ) := u/2048
def positive (u : ℕ) := u/1024%2 == 0
def coeff (u : ℕ) : ℤ := if positive u then mag u else -↑(mag u)
def slot (i : Key) (u : ℕ) : Slot := (i,degX u,degH u)
def cell (i : Key) (u : ℕ) : Form := single (slot i u) (coeff u)
def row (i : Key) (l : List ℕ) : Form := (l.map (cell i)).sum
def form (b : Book) : Form := ∑ i ∈ keys.toFinset, row i (b i)

def part (u : ℕ) := mag u*radix^(26*degX u+degH u)
def signedSum (l : List ℕ) : ℕ × ℕ :=
  l.foldr (fun u r => if positive u then (part u+r.1,r.2) else (r.1,part u+r.2)) (0,0)
def read (i : Key) (l : List ℕ) :=
  let r := signedSum l
  (r.1 + (modulus i - r.2 % modulus i)) % modulus i
def code (b : Book) : Code := fun i => read i (b i)

theorem row_compress (i : Key) (l : List ℕ) :
    compress (row i l) = single i ((signedSum l).1-(signedSum l).2 : ℤ) := by
  induction l with
  | nil => simp [row,signedSum]
  | cons u l h =>
    rw [show row i (u::l) = cell i u+row i l by simp [row],map_add,h,cell,compress_single,
      show (slot i u).1 = i from rfl,← single_add]
    congr 1
    unfold signedSum
    rw [List.foldr_cons]
    unfold coeff
    split <;> simp [part,digit,slot] <;> ring

theorem row_read (i : Key) (l : List ℕ) :
    (compress (row i l)).coeff i ≡ (read i l:ℤ) [ZMOD (modulus i:ℤ)] := by
  rw [row_compress,coeff_single,Finsupp.single_eq_same,sub_eq_add_neg]
  unfold read; dsimp only
  rw [Int.natCast_mod,Nat.cast_add]
  exact ((Int.ModEq.refl _).add (complement _ _ (modulus_pos i))).trans (Int.mod_modEq _ _).symm

/-- The row argument works over any cover. Specializing afterwards keeps
the concrete enumeration out of the coefficient calculation. -/
theorem fits_cover (b : Book) (s : Finset Key) (m : ∀ i, cost i < 25 → i ∈ s) :
    Fits (∑ i ∈ s, row i (b i)) (code b) := by
  intro i
  by_cases h : cost i < 25
  · rw [map_sum,coeff_sum,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (m i h)]
    · exact row_read i (b i)
    intro j _ ne
    rw [row_compress,coeff_single,Finsupp.single_eq_of_ne (Ne.symm ne)]
  rw [show modulus i = 1 by simp [modulus,length,Nat.sub_eq_zero_of_le (le_of_not_gt h)],
    Int.natCast_one,Int.modEq_iff_dvd]
  exact one_dvd _

theorem fits (b : Book) : Fits (form b) (code b) := by
  unfold form
  exact fits_cover b keys.toFinset (fun _ h => List.mem_toFinset.mpr (keys_mem.mpr h))

def quota : ℕ := 10^10
def charge (i : Key) (u : ℕ) :=
  quota * mag u / weight 4 (slot i u) + 1
def load (b : Book) :=
  (keys.map (fun i => ((b i).map (charge i)).sum)).sum
def valid (b : Book) : Bool :=
  keys.all fun i => (b i).all fun u => degX u+cost i ≤ 24 && degH u ≤ degX u+cost i

variable {b : Book} {i : Key} {u : ℕ}

theorem charge_le (i : Key) (u : ℕ) : size 4 (cell i u) ≤ (charge i u:ℝ)/quota := by
  have m : |(coeff u:ℝ)| = (mag u:ℝ) := by unfold coeff; split <;> simp
  have p := weight_pos (by decide : 0 < 4) (slot i u)
  have e : quota * mag u < charge i u * weight 4 (slot i u) := by
    rw [← Nat.div_lt_iff_lt_mul p]
    exact Nat.lt_succ_self _
  rw [cell,size_single,m,radius,← div_eq_mul_inv,div_le_div_iff₀
    (by exact_mod_cast p) (by norm_num [quota]),mul_comm]
  exact_mod_cast e.le

theorem valid_cell (v : valid b = true) (h : i ∈ keys) (e : u ∈ b i) :
    degX u+cost i ≤ 24 ∧ degH u ≤ degX u+cost i := by
  simpa using List.all_eq_true.mp ((List.all_eq_true.mp v) i h) u e

theorem valid_row (v : valid b = true) (h : i ∈ keys) :
    Span (row i (b i)) 0 ∧ size 4 (row i (b i)) ≤ (((b i).map (charge i)).sum:ℕ)/ (quota:ℝ) := by
  suffices ∀ l : List ℕ, l ⊆ b i →
      Span (row i l) 0 ∧ size 4 (row i l) ≤ ((l.map (charge i)).sum:ℕ)/(quota:ℝ) from
    this _ (List.Subset.refl _)
  intro l
  induction l with
  | nil => simp [row,Span.zero]
  | cons u l a =>
    intro sub
    obtain ⟨p,q⟩ := a fun _ he => sub (List.mem_cons_of_mem _ he)
    obtain ⟨_,e⟩ := valid_cell v h (sub List.mem_cons_self)
    rw [show row i (u::l) = cell i u + row i l by simp [row]]
    refine ⟨(Span.atom _ ?_).add p,?_⟩
    · simp only [slot,level]; omega
    rw [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact (size_add ..).trans (add_le_add (charge_le i u) q)

theorem distinct : keys.Nodup := keys_nodup

theorem mass (v : valid b = true) : size 4 (form b) ≤ (load b:ℝ)/quota := by
  rw [load,← List.sum_toFinset _ distinct,Nat.cast_sum,Finset.sum_div]
  exact (size_sum ..).trans (Finset.sum_le_sum fun i hi =>
    (valid_row v (List.mem_toFinset.mp hi)).2)

theorem limits (v : valid b = true) {r : ℝ} (h : (load b:ℝ) ≤ r*quota) :
    Limit (form b) 0 r := by
  refine ⟨Span.sum (fun _ h => (valid_row v (List.mem_toFinset.mp h)).1),?_⟩
  exact (size_mono (by decide : 0 < 4) (by decide) _).trans
    ((mass v).trans ((div_le_iff₀ (by norm_num [quota] : (0:ℝ)<quota)).mpr h))

end Book

end Pack

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.PackKeys

/-! Recovering polynomial identities from bounded integer residues. The spatial variable occupies every twenty-sixth digit. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

def radix : ℕ := 2^240
def length (i : Key) := 26*(25-cost i)
def modulus (i : Key) := radix^length i

theorem modulus_pos (i : Key) : 0 < modulus i := pow_pos (by norm_num [radix]) _
theorem modulus_div {i j : Key} (e : cost i ≤ cost j) : modulus j ∣ modulus i :=
  pow_dvd_pow _ (by unfold length; omega)

def encoding : Multiplicative Slot →* Row where
  toFun u := single u.toAdd.1 ((radix:ℤ)^digit u.toAdd)
  map_one' := by
    change single 0 ((radix:ℤ)^digit 0) = _
    rw [digit_zero,pow_zero]
    rfl
  map_mul' := by
    intro u v
    change single (u.toAdd+v.toAdd).1 ((radix:ℤ)^digit (u.toAdd+v.toAdd)) = _
    rw [digit_add,pow_add,single_mul_single]
    rfl

def compress : Form →+* Row := (AddMonoidAlgebra.lift ℤ Row Slot encoding).toRingHom

@[simp] theorem compress_single (u : Slot) (a : ℤ) :
    compress (single u a) = single u.1 (a*(radix:ℤ)^digit u) := by
  change ((AddMonoidAlgebra.lift ℤ Row Slot) encoding) (single u a) = _
  rw [lift_single]
  change a • single u.1 ((radix:ℤ)^digit u) = _
  rw [← smul_eq_mul a,smul_single]

theorem compress_coeff (p : Form) (i : Key) :
    (compress p).coeff i =
      ∑ u ∈ p.coeff.support, if u.1 = i then p.coeff u * (radix:ℤ)^digit u else 0 := by
  have s : (∑ u ∈ p.coeff.support, single u (p.coeff u)) = p := by
    apply AddMonoidAlgebra.ext
    simp only [coeff_sum,coeff_single]
    exact Finsupp.sum_single _
  conv_lhs => rw [← s,map_sum,coeff_sum,Finsupp.finsetSum_apply]
  simp only [compress_single,coeff_single,Finsupp.single_apply]

abbrev Code := Key → ℕ

def Fits (p : Form) (v : Code) : Prop :=
  ∀ i, (compress p).coeff i ≡ v i [ZMOD (modulus i:ℤ)]

namespace Code
def add (v w : Code) (i : Key) := (v i+w i) % modulus i
def neg (v : Code) (i : Key) := modulus i - v i % modulus i
def sub (v w : Code) (i : Key) := (v i+neg w i) % modulus i
def mul (v w : Code) (i : Key) :=
  ((below i).map (fun j => v j * w (i-j))).sum % modulus i
def atom (j : Key) (a : ℕ) (i : Key) := if j = i then a else 0
def shift (j : Key) (a : ℕ) (v : Code) (i : Key) :=
  if j ≤ i then a*v (i-j)%modulus i else 0
def scale (a : ℕ) (v : Code) (i : Key) := a*v i % modulus i
end Code

theorem residue (m x : ℕ) : (x:ℤ) ≡ (↑(x % m):ℤ) [ZMOD (m:ℤ)] := by
  rw [Int.natCast_mod]; exact (Int.mod_modEq ..).symm
theorem complement (m x : ℕ) (h : 0 < m) :
    -(x:ℤ) ≡ (↑(m-x % m):ℤ) [ZMOD (m:ℤ)] := by
  rw [Int.natCast_sub (Nat.mod_lt x h).le]
  have e := (Int.modEq_zero_iff_dvd.mpr (dvd_refl (m:ℤ))).symm.sub (residue m x)
  rwa [zero_sub] at e

variable {p q : Form} {v w : Code}

namespace Fits
theorem zero : Fits 0 (fun _ => 0) := by intro i; simp
theorem add (a : Fits p v) (b : Fits q w) : Fits (p+q) (Code.add v w) := by
  intro i
  rw [map_add,coeff_add,Finsupp.add_apply]
  exact ((a i).add (b i)).trans (by simpa only [Nat.cast_add,Code.add] using residue (modulus i) (v i+w i))
theorem neg (a : Fits p v) : Fits (-p) (Code.neg v) := by
  intro i; rw [map_neg,coeff_neg,Finsupp.neg_apply]
  exact (a i).neg.trans (complement _ _ (modulus_pos i))
theorem sub (a : Fits p v) (b : Fits q w) : Fits (p-q) (Code.sub v w) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem mul (a : Fits p v) (b : Fits q w) : Fits (p*q) (Code.mul v w) := by
  intro i; rw [map_mul,convolution]
  apply Int.ModEq.trans _ (residue _ _)
  have h {l : List Key} (u : l ⊆ below i) :
      (l.map (fun j => (compress p).coeff j*(compress q).coeff (i-j))).sum ≡
      (↑(l.map (fun j => v j * w (i-j))).sum:ℤ) [ZMOD (modulus i:ℤ)] := by
    induction l with
    | nil => simp
    | cons j l t =>
      have e := below_mem.mp (u List.mem_cons_self)
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
      exact (((a j).of_dvd (Int.natCast_dvd_natCast.mpr (modulus_div (cost_mono e)))).mul
        ((b (i-j)).of_dvd (Int.natCast_dvd_natCast.mpr (modulus_div (cost_sub e))))).add
        (t (fun _ hx => u (List.mem_cons_of_mem _ hx)))
  exact h (List.Subset.refl _)
end Fits

end Pack

end
end RKPilot.Physical.Finite

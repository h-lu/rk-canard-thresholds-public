module
public import RKPilot.Finite.SeriesUniform
public import Mathlib.Data.Int.ModEq

/-! Exact integer polynomial checks. The outer key records the slow power and four independent table entries. The two remaining powers are spatial degree and step degree. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Slot := Key × ℕ × ℕ
abbrev Form := AddMonoidAlgebra ℤ Slot
abbrev Row := AddMonoidAlgebra ℤ Key

def cost (i : Key) := 2*i.1 + 4*(i.2.1+i.2.2.1+i.2.2.2.1) + 8*i.2.2.2.2
def level (u : Slot) := cost u.1 + u.2.1
def digit (u : Slot) := 26*u.2.1 + u.2.2

theorem cost_add (i j : Key) : cost (i+j) = cost i+cost j := by
  simp only [cost,Prod.fst_add,Prod.snd_add]; omega
theorem level_add (i j : Slot) : level (i+j) = level i+level j := by
  simp only [level,Prod.fst_add,Prod.snd_add,cost_add]; omega
theorem digit_add (i j : Slot) : digit (i+j) = digit i+digit j := by
  simp only [digit,Prod.fst_add,Prod.snd_add]; omega
@[simp] theorem cost_zero : cost 0 = 0 := rfl
@[simp] theorem level_zero : level 0 = 0 := rfl
@[simp] theorem digit_zero : digit 0 = 0 := rfl

theorem cost_mono {i j : Key} (h : i ≤ j) : cost i ≤ cost j := by
  have a := h.1
  have b := h.2.1
  have c := h.2.2.1
  have d := h.2.2.2.1
  have e := h.2.2.2.2
  unfold cost; omega

def below (i : Key) : List Key :=
  (List.range (i.1+1)) ×ˢ (List.range (i.2.1+1)) ×ˢ (List.range (i.2.2.1+1)) ×ˢ
    (List.range (i.2.2.2.1+1)) ×ˢ (List.range (i.2.2.2.2+1))

theorem below_ok (i : Key) : (below i).Nodup :=
  List.nodup_range.product (List.nodup_range.product (List.nodup_range.product
    (List.nodup_range.product List.nodup_range)))

theorem below_mem {i j : Key} : j ∈ below i ↔ j ≤ i := by
  rcases j with ⟨a,b,c,d,e⟩
  simp only [below,List.mem_product,List.mem_range,Nat.lt_succ_iff]; rfl

theorem cost_sub {i j : Key} (_h : j ≤ i) : cost (i-j) ≤ cost i :=
  cost_mono ⟨Nat.sub_le ..,Nat.sub_le ..,Nat.sub_le ..,Nat.sub_le ..,Nat.sub_le ..⟩
theorem key_sum {i j : Key} (h : j ≤ i) : j+(i-j) = i := by
  rcases h with ⟨u,v,w,x,y⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega

def enumerate {T : Type} (n : ℕ) (f : ℕ → List T) : List (ℕ × T) :=
  (List.range (n+1)).flatMap fun i => (f i).map (Prod.mk i)

theorem enumerate_mem {T : Type} {n : ℕ} {f : ℕ → List T} {a : ℕ} {b : T} :
    (a,b) ∈ enumerate n f ↔ a ≤ n ∧ b ∈ f a := by
  simp [enumerate]

theorem enumerate_nodup {T : Type} {n : ℕ} {f : ℕ → List T} (e : ∀ i, (f i).Nodup) :
    (enumerate n f).Nodup := by
  rw [enumerate,List.nodup_flatMap]
  refine ⟨fun i _ => (e i).map (fun _ _ h => (Prod.mk.inj h).2),?_⟩
  apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
  intro i j h u a b
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨_,_,k⟩ := List.mem_map.mp b
  exact h (Prod.mk.inj k).1.symm

def keys : List Key :=
  enumerate 12 fun i =>
    enumerate ((12-i)/2) fun j =>
      enumerate ((12-i-2*j)/2) fun k =>
        enumerate ((12-i-2*j-2*k)/2) fun l =>
          List.range ((12-i-2*j-2*k-2*l)/4+1)

theorem keys_mem {i : Key} : i ∈ keys ↔ cost i < 25 := by
  rcases i with ⟨a,b,c,d,e⟩
  simp only [keys,enumerate_mem,List.mem_range,cost]
  omega

theorem keys_nodup : keys.Nodup := enumerate_nodup fun _ =>
  enumerate_nodup fun _ => enumerate_nodup fun _ => enumerate_nodup fun _ => List.nodup_range

theorem convolution (p q : Row) (i : Key) :
    (p*q).coeff i = ((below i).map (fun j => p.coeff j*q.coeff (i-j))).sum := by
  rw [← List.sum_toFinset _ (below_ok i)]
  induction p using induction_linear with
  | zero => simp
  | add p r u v =>
    simp only [add_mul,coeff_add,Finsupp.add_apply,u,v,Finset.sum_add_distrib]
  | single j a =>
    induction q using induction_linear with
    | zero => simp
    | add p r u v =>
      simp only [mul_add,coeff_add,Finsupp.add_apply,u,v,Finset.sum_add_distrib]
    | single k b =>
      rw [single_mul_single]
      simp only [coeff_single,Finsupp.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
        List.mem_toFinset,below_mem]
      split
      · rename_i e
        subst i
        have m : j ≤ j+k := ⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,
          Nat.le_add_right ..,Nat.le_add_right ..⟩
        have r : j+k-j=k := by ext <;> simp
        simp [m,r]
      rename_i e
      split
      · rename_i l
        have ne : k ≠ i-j := fun f => e (by rw [f,key_sum l])
        simp [ne]
      rfl

end Pack

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.PackAtoms

/-! Soundness of the radix test for signed coefficients. The first nonzero digit would have to be divisible by the radix, contradicting its strict size bound. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

def Quiet (p : Form) := ∀ u ∈ p.coeff.support, 25 ≤ level u
def Width (p : Form) (a : ℕ) := ∀ u ∈ p.coeff.support, u.2.2 ≤ level u+a
def Small (p : Form) := ∀ u ∈ p.coeff.support, level u < 25 → (p.coeff u).natAbs < radix

theorem digit_unique {u v : Slot} (c : u.1 = v.1) (h : u.2.2 ≤ 25) (k : v.2.2 ≤ 25)
    (e : digit u = digit v) : u = v := by
  unfold digit at e
  exact Prod.ext c (Prod.ext (by omega) (by omega))

theorem level_of_digit {u : Slot} (h : digit u < length u.1) : level u < 25 := by
  unfold digit length at h; unfold level; omega

theorem quiet {p : Form} (b : Fits p (fun _ => 0)) (s : Small p) (w : Width p 1) : Quiet p := by
  unfold Quiet
  by_contra! g
  obtain ⟨u,hu,v⟩ := g
  let t := p.coeff.support.filter (fun i => level i < 25)
  obtain ⟨k,a,l⟩ := Finset.exists_min_image t digit ⟨u,Finset.mem_filter.mpr ⟨hu,v⟩⟩
  obtain ⟨hk,low⟩ := Finset.mem_filter.mp a
  have d : digit k < length k.1 := by
    have j := w k hk
    unfold level at low j; unfold digit length; omega
  have e : (radix:ℤ)^(digit k+1) ∣ (compress p).coeff k.1 := by
    have z := Int.modEq_zero_iff_dvd.mp (show _ ≡ 0 [ZMOD (modulus k.1:ℤ)] by
      simpa only [Nat.cast_zero] using b k.1)
    rw [modulus,Nat.cast_pow] at z
    exact dvd_trans (pow_dvd_pow _ d) z
  rw [compress_coeff,← Finset.add_sum_erase _ _ hk,ite_eq_left rfl] at e
  have n : (radix:ℤ)^(digit k+1) ∣ p.coeff k*(radix:ℤ)^digit k := by
    apply (dvd_add_left _).mp e
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hi
    split
    · rename_i r
      apply dvd_mul_of_dvd_right
      apply pow_dvd_pow
      by_contra! f
      have b' := level_of_digit (u := i) (by rw [r]; omega)
      have q := l i (Finset.mem_filter.mpr ⟨m,b'⟩)
      exact ne (digit_unique r (by have := w i m; omega) (by have := w k hk; omega) (by omega))
    exact dvd_zero _
  rw [pow_succ,mul_comm (p.coeff k)] at n
  have i := (mul_dvd_mul_iff_left (show (radix:ℤ)^digit k ≠ 0 by
    unfold radix; positivity)).mp n
  exact Finsupp.mem_support_iff.mp hk
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs i (by simpa using s k hk low))

def test (v : Code) : Bool := keys.all fun i => v i % modulus i == 0

theorem verify {p : Form} {v : Code} (e : Fits p v) (s : Small p)
    (w : Width p 1) (h : test v = true) : Quiet p := by
  refine quiet (e.same ?_) s w
  intro i hi
  simpa using (eq_of_beq ((List.all_eq_true.mp h) i hi) : v i % modulus i = 0)

end Pack

end
end RKPilot.Physical.Finite

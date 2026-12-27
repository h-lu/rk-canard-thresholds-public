module
public import RKPilot.Finite.BackwardWeights

/-! A uniform contraction criterion for the backward equations with a prescribed final phase. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Backward
open Recurrence
open scoped ContDiff Matrix.Norms.Elementwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def back (target : P →L[ℝ] ℝ) (F : P × Plane → Plane) : Rule P Plane :=
  fun i w => ((if i = 0 then target w.1 else w.2.1.1) - (F (w.1,w.2.2.1)).1,
    (F (w.1,w.2.2.2)).2)

namespace Scale
variable (r : Scale) (target : P →L[ℝ] ℝ) (F : P × Plane → Plane)
  {p : P} {h v : ℝ} {X Y : Plane} {s : Set P}

def horiz (p : P) (X : Plane) := (F (p,r.stretch X)).1
def vert (p : P) (X : Plane) := (F (p,r.stretch X)).2/r.K

def Control (p : P) (h v : ℝ) :=
  (∀ X Y, |r.horiz F p X-r.horiz F p Y| ≤ h*‖X-Y‖) ∧
    ∀ X Y, |r.vert F p X-r.vert F p Y| ≤ v*‖X-Y‖

structure Margin (h v : ℝ) : Prop where
  hpos : 0 ≤ h
  vpos : 0 ≤ v
  hroom : r.a+h < 1
  vroom : v < r.a

def factor (h v : ℝ) := max (r.a+h) (v/r.a)

theorem Margin.factor_lt {r : Scale} (m : r.Margin h v) : r.factor h v < 1 :=
  max_lt m.hroom (by rw [div_lt_iff₀ r.pos,one_mul]; exact m.vroom)

theorem Margin.factor_pos {r : Scale} (m : r.Margin h v) : 0 ≤ r.factor h v :=
  le_trans (add_nonneg r.pos.le m.hpos) (le_max_left ..)

theorem delta_scale (i : ℕ) (X Y : Plane) :
    ‖(X.1/r.a^i,X.2/r.a^i)-(Y.1/r.a^i,Y.2/r.a^i)‖ = ‖X-Y‖/r.a^i := by
  have e : (X.1/r.a^i,X.2/r.a^i)-(Y.1/r.a^i,Y.2/r.a^i) = (r.a^i)⁻¹ • (X-Y) := by
    ext <;> simp [div_eq_mul_inv] <;> ring
  rw [e,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (pow_pos r.pos _),div_eq_mul_inv,mul_comm]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem control_first (a : r.Control F p h v) (i : ℕ) (X Y : Plane) :
    |(F (p,(r.weight i).symm X)).1-(F (p,(r.weight i).symm Y)).1| ≤ h*(‖X-Y‖/r.a^i) := by
  rw [r.inv,r.inv,← r.delta_scale i X Y]
  exact a.1 _ _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem control_second (a : r.Control F p h v) (i : ℕ) (X Y : Plane) :
    |(F (p,(r.weight i).symm X)).2/r.K-(F (p,(r.weight i).symm Y)).2/r.K| ≤
      v*(‖X-Y‖/r.a^i) := by
  rw [r.inv,r.inv,← r.delta_scale i X Y]
  exact a.2 _ _

theorem prev (i : ℕ) (p : P) (X Y : Block Plane) :
    r.a^i*|(if i=0 then target p else ((r.weight (i-1)).symm X.1).1)-
      (if i=0 then target p else ((r.weight (i-1)).symm Y.1).1)| ≤ r.a*‖X-Y‖ := by
  cases i with
  | zero => simpa using mul_nonneg r.pos.le (norm_nonneg (X-Y))
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
    change r.a^(j+1)*|X.1.1/r.a^j-Y.1.1/r.a^j| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (pow_pos r.pos j),pow_succ]
    have u : |X.1.1-Y.1.1| ≤ ‖X-Y‖ := (le_max_left ..).trans (le_max_left ..)
    have t := r.pos
    field_simp
    exact u

theorem first (m : r.Margin h v) (a : r.Control F p h v) (i : ℕ) (X Y : Block Plane) :
    |(atParam (rescale r.weight (back target F)) p i X).1 -
      (atParam (rescale r.weight (back target F)) p i Y).1| ≤ r.factor h v*‖X-Y‖ := by
  let prev := fun A : Block Plane => if i=0 then target p else ((r.weight (i-1)).symm A.1).1
  let inc := fun A : Block Plane => (F (p,(r.weight i).symm A.2.1)).1
  have u : ‖X.2.1-Y.2.1‖ ≤ ‖X-Y‖ := (le_max_left ..).trans (le_max_right ..)
  have b : r.a^i*|inc X-inc Y| ≤ h*‖X-Y‖ := by
    refine (mul_le_mul_of_nonneg_left (r.control_first F a i X.2.1 Y.2.1)
      (pow_pos r.pos i).le).trans ?_
    have e := r.pos
    calc
      _ = h*‖X.2.1-Y.2.1‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left u m.hpos
  change |r.a^i*(prev X-inc X)-r.a^i*(prev Y-inc Y)| ≤ _
  rw [← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (pow_pos r.pos i)]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (pow_pos r.pos i).le).trans ?_
  rw [mul_add]
  exact (add_le_add (r.prev target i p X Y) b).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))

theorem second (m : r.Margin h v) (a : r.Control F p h v) (i : ℕ) (X Y : Block Plane) :
    |(atParam (rescale r.weight (back target F)) p i X).2 -
      (atParam (rescale r.weight (back target F)) p i Y).2| ≤ r.factor h v*‖X-Y‖ := by
  let H := fun A : Block Plane => (F (p,(r.weight (i+1)).symm A.2.2)).2
  have u : ‖X.2.2-Y.2.2‖ ≤ ‖X-Y‖ := (le_max_right ..).trans (le_max_right ..)
  change |r.a^i*H X/r.K-r.a^i*H Y/r.K| ≤ _
  rw [mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_of_pos (pow_pos r.pos i)]
  refine (mul_le_mul_of_nonneg_left (r.control_second F a (i+1) X.2.2 Y.2.2)
    (pow_pos r.pos i).le).trans ?_
  have e := r.pos
  calc
    _ = v/r.a*‖X.2.2-Y.2.2‖ := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul (le_max_right ..) u (norm_nonneg _) m.factor_pos

theorem stable (m : r.Margin h v) (hF : ∀ p ∈ s, r.Control F p h v) :
    Stable s (back target F) r.weight ⟨r.factor h v,m.factor_pos⟩ where
  small := m.factor_lt
  norm := r.small
  lip p hp i := lipschitzWith_iff_norm_sub_le.mpr fun X Y =>
    max_le (r.first target F m (hF p hp) i X Y) (r.second target F m (hF p hp) i X Y)

end Scale

theorem light_margin {k : ℝ} (h : k ∈ stepRange) :
    (light h).Margin (66/10000*k) (1-78/10000*k) := by
  constructor <;> (try simp only [light]) <;> linarith [h.1,h.2]

theorem heavy_margin {k : ℝ} (h : k ∈ stepRange) :
    (heavy h).Margin (115/10000*k) (1-15/1000*k) := by
  constructor <;> (try simp only [heavy,light]) <;>
    nlinarith only [h.1,h.2,mul_le_mul_of_nonneg_left h.2 h.1.le,sq_nonneg k]

end Backward

end
end RKPilot.Physical.Finite

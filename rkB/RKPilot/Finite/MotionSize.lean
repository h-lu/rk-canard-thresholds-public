module
public import RKPilot.Finite.MotionGraph

/-! Weighted tangent size, cost of inverse projection, and homogeneous bounds on the two derivatives. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

variable {f : Rule} {Z H : Surface} {x y c b ρ τ A B : ℝ}

def size (c : ℝ) (u : Plane) := max (c*|u.1|) |u.2|
theorem size_ge (c : ℝ) (u : Plane) : 0 ≤ size c u :=
  (abs_nonneg _).trans (le_max_right ..)
theorem first_le (c : ℝ) (u : Plane) : c*|u.1| ≤ size c u := le_max_left ..
theorem second_le (c : ℝ) (u : Plane) : |u.2| ≤ size c u := le_max_right ..
theorem norm_le (hc : 1 ≤ c) (u : Plane) : ‖u‖ ≤ size c u := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le_max (le_mul_of_one_le_left (abs_nonneg _) hc) le_rfl

theorem size_smul (c t : ℝ) (u : Plane) : size c (t • u) = |t| * size c u := by
  rw [size,plane_fst,plane_snd,abs_mul,abs_mul,mul_left_comm c,← mul_max_of_nonneg _ _ (abs_nonneg _)]
  rfl

theorem size_line (hc : 0 < c) (u : Plane) :
    ∃ v, size c v ≤ 1 ∧ u = size c u • v := by
  rcases (size_ge c u).eq_or_lt with e|e
  · have a : u.1 = 0 :=
      abs_nonpos_iff.mp ((mul_le_mul_iff_right₀ hc).mp (by rw [mul_zero]; exact (first_le c u).trans e.ge))
    have d : u.2 = 0 := abs_nonpos_iff.mp ((second_le c u).trans e.ge)
    exact ⟨u,by linarith,by rw [← e,zero_smul]; exact Prod.ext a d⟩
  refine ⟨(size c u)⁻¹ • u,?_,(smul_inv_smul₀ e.ne' _).symm⟩
  rw [size_smul,abs_of_pos (inv_pos.mpr e),inv_mul_cancel₀ e.ne']

def First (Z : Surface) (x c b : ℝ) : Prop := ∀ u, |lin Z (base x) u| ≤ b*size c u
def Second (Z : Surface) (x c b : ℝ) : Prop := ∀ u, |quad Z (base x) u| ≤ b*size c u^2

theorem first_from_axes (p : |param Z x| ≤ A*c) (s : |side Z x| ≤ B) (ha : 0 ≤ A)
    (hb : 0 ≤ B) : First Z x c (A+B) := by
  intro u
  rw [expand,add_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right p (abs_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (first_le ..) ha))
    (mul_le_mul s (second_le ..) (abs_nonneg _) hb)

theorem quad_smul (Z : Surface) (x t : ℝ) (u : Plane) :
    quad Z (base x) (t • u) = t^2 * quad Z (base x) u := by
  simp only [quad,map_smul,smul_apply,smul_eq_mul]
  ring

theorem second_from_unit (hc : 0 < c) (h : ∀ u, size c u ≤ 1 → |quad Z (base x) u| ≤ b) :
    Second Z x c b := by
  intro u
  obtain ⟨v,hv,e⟩ := size_line hc u
  conv_lhs => rw [e,quad_smul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (h _ hv) (sq_nonneg _)

structure Invert (f : Rule) (Z : Surface) (x c ρ : ℝ) : Prop where
  positive : 0 < ρ
  cheap : ρ ≤ 1
  charge : ¬ (land f Z x vertical).2 = 0
  valid : ∀ u, ρ*size c u ≤ size c (land f Z x u)

theorem invert (a : 0 < ρ) (e : ρ ≤ 1) (b : 0 ≤ τ)
    (i : ρ+τ ≤ (land f Z x vertical).2)
    (h : |(land f Z x horizontal).2| ≤ τ*c) : Invert f Z x c ρ := by
  have v := show 0 < (land f Z x vertical).2 by linarith
  refine ⟨a,e,v.ne',fun u => ?_⟩
  rcases le_total (c*|u.1|) |u.2| with g|g
  · have l := second_le c (land f Z x u)
    rw [land_expand] at l
    have s := abs_sub ((land f Z x horizontal).2*u.1 + (land f Z x vertical).2*u.2)
      ((land f Z x horizontal).2*u.1)
    rw [add_sub_cancel_left,abs_mul,abs_of_pos v,abs_mul (land f Z x horizontal).2] at s
    rw [size,max_eq_right g]
    linarith only [l,s,mul_le_mul_of_nonneg_right h (abs_nonneg u.1),
      mul_le_mul_of_nonneg_right i (abs_nonneg u.2),mul_le_mul_of_nonneg_left g b]
  rw [size,max_eq_left g]
  exact (mul_le_of_le_one_left ((abs_nonneg _).trans g) e).trans (first_le c (land f Z x u))

theorem Invert.pre (i : Invert f Z x c ρ) (u : Plane) : ∃ v, land f Z x v = u := by
  let v : Plane := (u.1,(u.2-(land f Z x horizontal).2*u.1)/(land f Z x vertical).2)
  refine ⟨v,Prod.ext rfl ?_⟩
  rw [land_expand]
  dsimp only [v]
  rw [mul_div_cancel₀ _ i.charge]
  ring

end Motion

end
end RKPilot.Physical.Finite

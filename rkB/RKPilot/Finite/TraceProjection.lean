module
public import RKPilot.Finite.TraceForcing

/-! The scalar correction equation in the two physical charts. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def drive (w : Wing) (η p δ x z : ℝ) := w.sign * Field.force η p (sourceU w x) z δ
def turnODE (w : Wing) (η p c δ : ℝ) (Z : ℝ → ℝ) (x v : ℝ) :=
  -turnA w η p x (Z x) (Z x)*v + (turnB w η x (Z x)*c + Circle.gate x*drive w η p δ x (Z x))
def rawODE (w : Wing) (η p c δ : ℝ) (Z : ℝ → ℝ) (x v : ℝ) :=
  -rawA w η p x (Z x) (Z x)*v + (rawB w η x (Z x)*c + drive w η p δ x (Z x))

namespace Frame
open Trace.Field
variable (r : Frame) {p c x z : ℝ} {Z W : ℝ → ℝ}

theorem raw_project (p : ℝ) (hu : 0 < sourceU r.w x) (hz : 0 < z) :
    normal (rawRate r.w r.η p x z) (r.projected (p,x,z)) =
      progress r.w r.η x z * drive r.w r.η p r.δ x z := by
  let U := sourceU r.w x
  have he := r.positive
  have b : r.base (p,x,z) = point r.η U z := rfl
  have e (Y : Plane) : normal (rawRate r.w r.η p x z) (r.push (r.base (p,x,z)) Y) =
      normal (grad r.η p U z) Y/r.η := by
    unfold U
    rw [grad_eq r.w r.slow p _ hz]
    simp only [normal,push,base,df]
    field_simp
    ring
  rw [projected,e,trees,b]
  change normal (grad r.η p U z) (tree (oriented r.w.sign r.η p) (point r.η U z) r.δ) / r.η =
    r.η*response U*z/width * (r.w.sign * force r.η p U z r.δ)
  rw [tree_normal hu hz]
  unfold force fan stem speed width
  field_simp
  ring

theorem turn_project (p : ℝ) (hz : z ∈ band) :
    normal (turnRate r.w r.η p x z) (r.inputTrees (p,x,z)) =
      (r.turn (p,x,z)).1 * (Circle.gate x*drive r.w r.η p r.δ x z) := by
  rw [inputTrees,scalar_normal]
  by_cases a : Circle.gate x = 0
  · simp [a]
  have b := Circle.window_plateau (Circle.gate_window a)
  have u := source_pos r.w (Circle.plateau_ramp b)
  have j := r.raw_agree (s := (p,x,z)) b
  have eq : turnRate r.w r.η p x z = rawRate r.w r.η p x z := by
    have t : turnRate r.w r.η p x z = (r.turn (p,x,z)).2/(r.turn (p,x,z)).1 := rfl
    rw [t,← j]
    exact (div_eq_iff (progress_pos r.slow u (band_last hz)).ne').mpr
      (raw_tangent r.w r.slow p x (band_last hz))
  rw [eq,← j,r.raw_project p u (last_height (band_last hz))]
  change Circle.gate x * (progress r.w r.η x z * _) = progress r.w r.η x z * _
  ring

theorem turn_consistent (hx : warm (src p Z x))
    (z : Profile r.turn p Z (fun t => turnRate r.w r.η p t (Z t)) x)
    (m : HasStrictDerivAt W (turnODE r.w r.η p c r.δ Z x (W x)) x) :
    Consistent r.switched p c Z W x := by
  have i : Z x ∈ interior Circle.tube := hx.2
  refine consistent z hx (r.turn_motion hx) m ?_
  rw [r.turn_jac i p c W]
  unfold src
  rw [r.turn_project p (interior_subset (tube_band i))]
  unfold turnODE
  ring

theorem raw_consistent (hx : warm (src p Z x)) (b : x ∈ Circle.rawArc)
    (z : Profile r.raw p Z (fun t => rawRate r.w r.η p t (Z t)) x)
    (m : HasStrictDerivAt W (rawODE r.w r.η p c r.δ Z x (W x)) x) :
    Consistent r.step p c Z W x := by
  have i : Z x ∈ interior Circle.tube := hx.2
  have h := r.active_domain (interior_subset hx.1) b (interior_subset i)
    (left_mem_Icc.mpr (by norm_num))
  have u : 0 < sourceU r.w x := r.base_pos h
  refine consistent z hx (r.raw_motion h) m ?_
  rw [r.raw_jac i u p c W]
  unfold src
  rw [r.raw_project p u (last_height (interior_subset (tube_end i)))]
  unfold rawODE raw
  ring

end Frame

end Trace

end
end RKPilot.Physical.Finite

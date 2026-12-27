module
public import RKPilot.Finite.TraceTube

/-! Control of the two divided differences needed to resolve cancellation in the elementary differentials. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

structure Match (η p : ℝ) : Prop where
  slow : η ∈ slowBox
  param : p ∈ pBox
  pin : |p-centerP η| ≤ 10000*η^3

theorem at_selected {y : ℝ} (hy : y ∈ yRange) : Match (eta y) (selected y) :=
  ⟨slow_mem hy,interior_subset (selected_valid hy),
    pin (slow_mem hy) (interior_subset (selected_valid hy)) (selected_eq hy)⟩

def phi (η U z : ℝ) := (z-leading U)/η
def radial (η p U z : ℝ) := (Field.grad η p U z-Field.df U)/η
def sigma (η p U z : ℝ) := (radial η p U z-leadingD U)/η

theorem phi_eq (he : η ∈ slowBox) (U z : ℝ) : z = leading U+η*phi η U z := by
  rw [phi,mul_div_cancel₀ _ (slow_pos he).ne',add_sub_cancel]

theorem radial_eq (he : η ∈ slowBox) (p U z : ℝ) :
    Field.grad η p U z = Field.df U+η*radial η p U z := by
  rw [radial,mul_div_cancel₀ _ (slow_pos he).ne',add_sub_cancel]

theorem sigma_eq (he : η ∈ slowBox) (p U z : ℝ) :
    radial η p U z = leadingD U+η*sigma η p U z := by
  rw [sigma,mul_div_cancel₀ _ (slow_pos he).ne',add_sub_cancel]

theorem phi_exact (w : Wing) (he : η ∈ slowBox) (p x : ℝ) :
    let U := sourceU w x
    phi η U (joined w η p x) =
      correction U + η*(secondZ U+η*(thirdZ U + deviation w η p x/η^3)) := by
  have a := slow_pos he
  dsimp only
  unfold phi deviation approx centerZ
  field_simp
  ring

theorem radial_exact (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    let U := sourceU w x
    let z := joined w η p x
    radial η p U z = centerD η U - w.sign *
      ((linear w η p x - 2*distU x/η)*deviation w η p x + residue w η p x)/z := by
  have i := turn_positive w (turn_across (action_sub hx))
  have q := last_height (join_high w m.slow m.param (action_sub hx))
  have d := difference w m.slow p i q
  have k := slow_pos m.slow
  dsimp only
  rw [radial,Field.grad_eq w m.slow p x q]
  unfold deviation approx
  have nd : width ≠ 0 := by norm_num [width]
  rw [sub_eq_iff_eq_add.mp d]
  cases w <;> simp only [Wing.sign] <;> field_simp <;> ring

theorem sigma_exact (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    let U := sourceU w x
    let z := joined w η p x
    sigma η p U z = correctionD U + η*(secondD U + η*thirdD U) -
      w.sign*η*((η*linear w η p x-2*distU x)*(deviation w η p x/η^3) +
        η*(residue w η p x/η^3))/z := by
  have k := slow_pos m.slow
  have q := last_height (join_high w m.slow m.param (action_sub hx))
  dsimp only
  rw [sigma,radial_exact w m hx]
  unfold centerD
  field_simp
  ring

theorem divided_bounds (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    deviation w η p x/η^3 ∈ box (-8200) 8200 ∧ residue w η p x/η^3 ∈ box (-54000) 54000 := by
  have h := action_sub hx
  have d := enclosed w m.slow m.param m.pin hx
  have q := error_estimate w m.slow m.pin (global_error w m.slow h) h
  have i := pow_pos (slow_pos m.slow) 3
  norm_num [box,IntervalRat.mem_def,le_div_iff₀ i,div_le_iff₀ i]
  obtain ⟨a,b⟩ := abs_le.mp d
  obtain ⟨c,e⟩ := abs_le.mp q
  constructor <;> constructor <;> linarith only [a,b,c,e]

theorem phi_bound (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    phi η (sourceU w x) (joined w η p x) ∈ box (-1/10) (22/10) := by
  have i := slow_rat m.slow
  have d := (divided_bounds w m hx).1
  obtain ⟨_,_,a,_,b,_,c,_⟩ := global_boxes w (action_sub hx)
  rw [phi_exact w m.slow]
  flow_bound

theorem z_bound (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    joined w η p x ∈ box (109/1000) (46/100) := by
  have i := slow_rat m.slow
  have d := phi_bound w m hx
  have k := (global_boxes w (action_sub hx)).1
  rw [phi_eq m.slow (sourceU w x) (joined w η p x)]
  flow_bound

theorem sigma_bound (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    sigma η p (sourceU w x) (joined w η p x) ∈ box (-21) 1 := by
  have i := slow_rat m.slow
  have j := sign_mem w
  have l := linear_mem w m.slow m.param (action_sub hx)
  have D := D_range (action_sub hx)
  have z := z_bound w m hx
  obtain ⟨d,e⟩ := divided_bounds w m hx
  obtain ⟨_,_,_,a,_,b,_,c⟩ := global_boxes w (action_sub hx)
  rw [sigma_exact w m hx]
  flow_bound

end Higher

end Trace

end
end RKPilot.Physical.Finite

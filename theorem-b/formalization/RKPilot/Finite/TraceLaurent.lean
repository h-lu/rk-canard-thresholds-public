module
public import RKPilot.Finite.TraceRemainder

/-! Horner forms in the reciprocal coordinate give elementary interval bounds without loss from repeated powers of U. -/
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

theorem c₁ (h : 0 < U) :
    correction U = 81/25600*prey U/U*(45+(26+4/U)/U) := by
  unfold correction
  field_simp
  ring

theorem c₁d (h : 0 < U) :
    correctionD U = -(243/128000)*(75+(43+(28+4/U)/U)/U/U) := by
  unfold correctionD
  field_simp
  ring

theorem c₂ (h : 0 < U) :
    secondZ U = 729/16384000*prey U/U*(15525+(6930+(2692+(664+64/U)/U)/U)/U) := by
  unfold secondZ
  field_simp
  ring

theorem c₂d (h : 0 < U) :
    secondD U = -(729/81920000)*(77625+(29785+(28756+(15084+(3680+320/U)/U)/U)/U)/U/U) := by
  unfold secondD
  field_simp
  ring

theorem c₃ (h : 0 < U) :
    thirdZ U = 6561/5242880000*prey U/U*
      (5214375+(2218050+(869940+(296396+(78344+(12656+864/U)/U)/U)/U)/U)/U) := by
  unfold thirdZ
  field_simp
  ring

theorem c₃d (h : 0 < U) :
    thirdD U = -(6561/26214400000)*(26071875+
      (9736875+(8431660+(4991412+(2185968+(623240+(96672+6048/U)/U)/U)/U)/U)/U)/U/U) := by
  unfold thirdD
  field_simp
  ring

theorem U_range (w : Wing) (h : x ∈ across) : sourceU w x ∈ box (18/100) (62/100) := by
  norm_num [box,IntervalRat.mem_def,sourceU,u,width]
  unfold across beginRaw at h
  cases w <;> simp only [Wing.sign] <;> constructor <;> linarith only [h.1,h.2]

theorem D_range (h : x ∈ across) : distU x ∈ box 0 (22/100) := by
  norm_num [box,IntervalRat.mem_def,distU,width]
  unfold across beginRaw at h
  constructor <;> linarith only [h.1,h.2]

theorem f_range (w : Wing) (h : x ∈ across) : prey (sourceU w x) ∈ box (31/100) (36/100) := by
  have a := D_range h
  have e : (sourceU w x-u)^2 = distU x * distU x := by
    rw [source_eq,add_sub_cancel_left,sq,mul_mul_mul_comm,sign_sq,one_mul]
  rw [prey_eq,e]
  flow_bound

theorem global_boxes (w : Wing) (hx : x ∈ across) :
    let U := sourceU w x
    leading U ∈ box (11/100) (45/100) ∧ leadingD U ∈ box (-2) 0 ∧
    correction U ∈ box 0 (21/10) ∧ correctionD U ∈ box (-20) 0 ∧
    secondZ U ∈ box 0 30 ∧ secondD U ∈ box (-450) 0 ∧
    thirdZ U ∈ box 0 700 ∧ thirdD U ∈ box (-15000) 0 := by
  have a := U_range w hx
  have b := f_range w hx
  have i := turn_positive w (turn_across hx)
  dsimp only
  rw [c₁ i,c₁d i,c₂ i,c₂d i,c₃ i,c₃d i]
  unfold leading leadingD Physical.b
  rw [sq]
  exact ⟨by flow_bound,by flow_bound,by flow_bound,by flow_bound,by flow_bound,by flow_bound,
    by flow_bound,by flow_bound⟩

theorem local_boxes (w : Wing) (hx : x ∈ lastArc) :
    let U := sourceU w x
    secondZ U ∈ box 0 4 ∧ secondD U ∈ box (-26) 0 ∧
    thirdZ U ∈ box 0 45 ∧ thirdD U ∈ box (-400) 0 := by
  have a := last_source w hx
  have b := last_prey w hx
  have i := last_pos w hx
  dsimp only
  rw [c₂ i,c₂d i,c₃ i,c₃d i]
  exact ⟨by flow_bound,by flow_bound,by flow_bound,by flow_bound⟩

end Higher

end Trace

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.CircleSwitch

/-! Uniform damping, velocities and switch mismatch for the completed physical field. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def rawV (w : Wing) (η p x z : ℝ) :=
  response (sourceU w x) * rawNumer w η p x z
def outerV (η p z : ℝ) := (15/100*chartAttack η p-z)/2
def gap (w : Wing) (η p x z : ℝ) := rawV w η p x z - outerV η p z
def loss (w : Wing) (η p x : ℝ) :=
  response (sourceU w x) * (2*distU x - η * tilt w η p x)

variable {w : Wing} {η p x y z : ℝ}

theorem tube_box (hz : z ∈ tube) : z ∈ box (5/100) (545/1000) := by
  norm_num [box,IntervalRat.mem_def,tube] at hz ⊢
  exact hz

theorem vertical_gap (w : Wing) (η p x z : ℝ) :
    vertical w η p x z = outerV η p z + weight x * gap w η p (localX x) z := by
  rw [vertical_eq]
  unfold unused gap outerV rawV
  ring

theorem rawV_eq (w : Wing) (η p : ℝ) (hx : x ∈ ramp) (z : ℝ) :
    rawV w η p x z = w.sign*(chartAttack η p * response (sourceU w x)-m) *
      (prey (sourceU w x)+η*z) - 2*distU x*response (sourceU w x)*z := by
  unfold rawV rawNumer
  rw [mul_sub,← mul_assoc,tilt_eq w η p x (source_pos w hx)]
  ring

theorem loss_mem (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ ramp) :
    loss w η p x ∈ Icc (29/1000) (1/2) := by
  have e := slow_rat he
  have t := tilt_mem w he hp hx
  have h : loss w η p x ∈ box (29/1000) (1/2) := by
    rcases le_total (34/1000) (distU x) with ha|ha
    · have d : distU x ∈ box (34/1000) (24/100) := ⟨by norm_num [box]; linarith,
        (distance_box hx).2⟩
      have r := response_box w hx
      unfold loss; flow_bound
    · have d : distU x ∈ box (228/10000) (34/1000) :=
        ⟨(distance_box hx).1,by norm_num [box]; linarith⟩
      have a := sign_mem w
      have u : sourceU w x ∈ box (366/1000) (434/1000) := by
        rw [source_eq]; unfold Physical.u; flow_bound
      have r : response (sourceU w x) ∈ box (646/1000) (7/10) := by
        rw [response_eq (source_pos w hx)]; unfold b; flow_bound
      unfold loss; flow_bound
  norm_num [box,IntervalRat.mem_def] at h
  exact h

theorem damp_bound (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ) :
    damping w η p x ∈ Icc (29/1000) (1/2) :=
  blend_range x (loss_mem w he hp (localX_mem x)) ⟨by norm_num,le_rfl⟩

theorem gap_bound (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ ramp)
    (hz : z ∈ tube) : |gap w η p x z| ≤ 174/1000 := by
  let c := 15/100*chartAttack η p
  let l := 2*distU x*response (sourceU w x)
  let e := response (sourceU w x)*η *
    (w.sign*p*prey (sourceU w x) + tilt w η p x*z)
  have d := distance_box hx
  have a := a_box he hp
  have r := response_box w hx
  have f := prey_box w hx
  have u := source_box w hx
  have v := tube_box hz
  have t := tilt_mem w he hp hx
  have k := sign_mem w
  have b := slow_rat he
  have q := p_rat hp
  have err : e ∈ box (-1/10^6) (1/10^6) := by unfold e; flow_bound
  have m : l ∈ box 0 (1/2) := by unfold l; flow_bound
  have y₁ : leading (sourceU w x)-c ∈ box (-343/1000) (343/1000) := by
    unfold leading c; flow_bound
  have y₂ : z-c ∈ box (-343/1000) (343/1000) := by unfold c; flow_bound
  norm_num [box,IntervalRat.mem_def] at err m y₁ y₂
  have g : gap w η p x z = e + (l * (leading (sourceU w x)-c)+(1/2-l)*(z-c)) := by
    rw [gap,rawV,recenter]
    unfold outerV e l c; ring
  rw [g]
  have m' := sub_nonneg.mpr m.2
  have h₁ : |leading (sourceU w x)-c| ≤ 343/1000 := by
    rw [abs_le]; constructor <;> linarith only [y₁.1,y₁.2]
  have h₂ : |z-c| ≤ 343/1000 := by rw [abs_le]; constructor <;> linarith only [y₂.1,y₂.2]
  have s := add_le_add (mul_le_mul_of_nonneg_left h₁ m.1)
    (mul_le_mul_of_nonneg_left h₂ m')
  refine (abs_add_le ..).trans (add_le_add (abs_le.mpr err) ((abs_add_le ..).trans ?_) |>.trans
    (by norm_num : 1/1000000 + (1/2:ℝ)*(343/1000) ≤ 174/1000))
  rw [abs_mul l,abs_mul (1/2-l),abs_of_nonneg m.1,abs_of_nonneg m']
  exact s.trans_eq (by ring)

theorem speed_bound (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ ramp) (hz : z ∈ tube) : |rawV w η p x z| ≤ 174/1000 := by
  have d := distance_box hx
  have r := response_box w hx
  have f := prey_box w hx
  have u := source_box w hx
  have v := tube_box hz
  have t := tilt_mem w he hp hx
  have k := sign_mem w
  have b := slow_rat he
  have q := p_rat hp
  have g : rawV w η p x z ∈ box (-174/1000) (174/1000) := by
    rw [rawV,recenter]; unfold leading; flow_bound
  norm_num [box,IntervalRat.mem_def] at g
  rw [abs_le]; constructor <;> linarith [g.1,g.2]

theorem height_speed (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (x : ℝ) (hz : z ∈ tube) : |vertical w η p x z| ≤ 174/1000 := by
  rw [vertical_eq,abs_le]
  have a := a_mem he hp
  exact blend_range x (abs_le.mp (speed_bound w he hp (localX_mem x) hz))
    ⟨by linarith [a.1,hz.2],by linarith [a.2,hz.1]⟩

end Circle

end
end RKPilot.Physical.Finite

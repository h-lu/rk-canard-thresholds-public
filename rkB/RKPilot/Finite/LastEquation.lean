module
public import RKPilot.Finite.FlowInlet

/-! Unswitched spatial equations from the common plateau to the physical section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {x η p q z t : ℝ}

def rawRate (w : Wing) (η p x z : ℝ) := width * rawNumer w η p x z / (η*z)
def rawA (w : Wing) (η p x z t : ℝ) :=
  width * tilt w η p x * prey (sourceU w x) / (η*z*t)
def rawB (w : Wing) (η x z : ℝ) := w.sign * width * (prey (sourceU w x) + η*z) / z

theorem last_distance (hx : x ∈ lastArc) : distU x ∈ box 0 (46/1000) := by
  norm_num [box,IntervalRat.mem_def,distU,width]
  unfold lastArc handoff at hx
  constructor <;> linarith [hx.1,hx.2]

theorem last_source (w : Wing) (hx : x ∈ lastArc) :
    sourceU w x ∈ box (35/100) (45/100) := by
  have hd := last_distance hx
  have hw := sign_mem w
  rw [source_eq]
  unfold u
  flow_bound

theorem last_pos (w : Wing) (hx : x ∈ lastArc) : 0 < sourceU w x :=
  lt_of_lt_of_le (by norm_num [box]) (last_source w hx).1

theorem last_prey (w : Wing) (hx : x ∈ lastArc) :
    prey (sourceU w x) ∈ box (35/100) (36/100) := by
  have h := last_distance hx
  have eq : (sourceU w x-u)^2 = distU x * distU x := by
    rw [source_eq,add_sub_cancel_left,sq,mul_mul_mul_comm,sign_sq,one_mul]
  rw [prey_eq,eq]
  flow_bound

theorem last_leading (w : Wing) (hx : x ∈ lastArc) :
    leading (sourceU w x) ∈ box (17/100) (24/100) := by
  have h := last_prey w hx
  have e := last_source w hx
  unfold leading
  flow_bound

theorem last_tilt (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ lastArc) :
    tilt w η p x ∈ box (-1/10^6) (6/100) := by
  have hd := last_distance hx
  have hu := last_source w hx
  have ee := slow_rat he
  have pp := p_rat hp
  have hw := sign_mem w
  unfold tilt
  flow_bound

theorem last_band (hz : z ∈ lastBand) : z ∈ box (2/100) (62/100) := by
  norm_num [box,IntervalRat.mem_def,lastBand] at hz ⊢
  exact hz

theorem last_height (hz : z ∈ lastBand) : 0 < z := lt_of_lt_of_le (by norm_num) hz.1

theorem raw_diff (w : Wing) (he : η ∈ slowBox) (p q x : ℝ)
    (hz : z ∈ lastBand) (ht : t ∈ lastBand) :
    rawRate w η q x t - rawRate w η p x z =
    -rawA w η p x z t * (t-z) + rawB w η x t * (q-p) := by
  have hv := last_height hz
  have hw := last_height ht
  have ha := slow_pos he
  have eq : tilt w η q x = tilt w η p x + w.sign * η * (q-p) := by unfold tilt; ring
  unfold rawRate rawA rawB rawNumer
  rw [eq]
  field_simp
  ring

theorem raw_normal_cont (w : Wing) (he : η ∈ slowBox) :
    ContinuousOn (fun s : ℝ × ℝ × ℝ × ℝ => rawA w η s.1 s.2.1 s.2.2.1 s.2.2.2)
      (pBox ×ˢ lastArc ×ˢ lastBand ×ˢ lastBand) := by
  let I := pBox ×ˢ lastArc ×ˢ lastBand ×ˢ lastBand
  have ht : ContinuousOn (fun s : ℝ × ℝ × ℝ × ℝ => tilt w η s.1 s.2.1) I := by
    unfold tilt
    refine ContinuousOn.add (ContinuousOn.div ?_ ?_ (fun _ h => (last_pos w h.2.1).ne')) ?_ <;>
      fun_prop
  unfold rawA
  exact ContinuousOn.div ((continuousOn_const.mul ht).mul (by fun_prop))
    (by fun_prop) (fun _ h => (mul_pos (mul_pos (slow_pos he) (last_height h.2.2.1))
      (last_height h.2.2.2)).ne')

theorem raw_field_cont (w : Wing) (he : η ∈ slowBox) (p : ℝ) :
    ContinuousOn (Function.uncurry (rawRate w η p)) (lastArc ×ˢ lastBand) := by
  have ht : ContinuousOn (fun s : ℝ × ℝ => tilt w η p s.1) (lastArc ×ˢ lastBand) := by
    unfold tilt
    refine ContinuousOn.add (ContinuousOn.div ?_ ?_ (fun _ h => (last_pos w h.1).ne')) ?_ <;>
      fun_prop
  unfold Function.uncurry rawRate rawNumer
  exact ContinuousOn.div (continuousOn_const.mul ((ht.mul (by fun_prop)).sub (by fun_prop)))
    (by fun_prop) (fun _ h => (mul_pos (slow_pos he) (last_height h.2)).ne')

def lastODE (w : Wing) (he : η ∈ slowBox) :
    SecantODE handoff 0 (2/100) (62/100) pBox where
  F := rawRate w η
  A := rawA w η
  B := rawB w η
  field := fun p _ => raw_field_cont w he p
  normal := fun p hp => (raw_normal_cont w he).comp
    (f:=fun t : ℝ × ℝ × ℝ => (p,t)) (s:=lastArc ×ˢ lastBand ×ˢ lastBand)
    (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hp,ht⟩)
  source := by
    unfold Function.uncurry rawB
    exact ContinuousOn.div (by fun_prop) continuousOn_snd (fun _ h => (last_height h.2).ne')
  diff := fun p _ q _ x _ _ hz _ ht => raw_diff w he p q x hz ht

theorem raw_agree (w : Wing) (η p z : ℝ) (hx : overlap x) :
    turnRate w η p x z = rawRate w η p x z := by
  have hr : x ∈ ramp := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hp : 0 < response (sourceU w x) :=
    lt_of_lt_of_le (by norm_num [box]) (response_box w hr).1
  rw [turnRate,vertical_eq]
  simp only [base,active,unused,localX_eq hr,weight_one hx,one_mul,sub_self,zero_mul,add_zero]
  unfold rawRate
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev,mul_inv_rev,
    mul_inv_rev,inv_inv]
  field_simp

theorem raw_forcing (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ lastArc) (hz : z ∈ lastBand) :
    |w.sign * p * prey (sourceU w x) + tilt w η p x * z| ≤ 15/100 := by
  have hs := sign_mem w
  have ht := last_tilt w he hp hx
  have h := last_prey w hx
  have pp := p_rat hp
  have zz := last_band hz
  have h' : w.sign * p * prey (sourceU w x) + tilt w η p x * z ∈
      box (-15/100) (15/100) := by flow_bound
  rw [abs_le]
  norm_num [box,IntervalRat.mem_def] at h' ⊢
  exact h'

theorem raw_source_pos (w : Wing) (he : η ∈ slowBox) (hx : x ∈ lastArc)
    (hz : z ∈ lastBand) : 1/5 < w.sign * rawB w η x z := by
  have hf := last_prey w hx
  norm_num [box,IntervalRat.mem_def] at hf
  unfold rawB
  rw [← mul_div_assoc,← mul_assoc,← mul_assoc,sign_sq,one_mul]
  apply (lt_div_iff₀ (last_height hz)).mpr
  unfold width
  linarith [hf.1,hz.2,mul_pos (slow_pos he) (last_height hz)]

theorem raw_normal_pos (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ lastArc) (hx' : x ≤ -6/100)
    (hz : z ∈ lastBand) (ht : t ∈ lastBand) :
    0 < rawA w η p x z t := by
  have hr : x ∈ ramp := ⟨by linarith [show -12/100 ≤ x from hx.1],hx'⟩
  have f : 0 < prey (sourceU w x) := lt_of_lt_of_le (by norm_num [box]) (last_prey w hx).1
  have p : 0 < tilt w η p x := lt_of_lt_of_le (by norm_num [box]) (tilt_mem w he hp hr).1
  exact div_pos (mul_pos (mul_pos (by norm_num [width]) p) f)
    (mul_pos (mul_pos (slow_pos he) (last_height hz)) (last_height ht))

end
end RKPilot.Physical.Finite

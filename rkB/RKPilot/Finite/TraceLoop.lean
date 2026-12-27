module
public import RKPilot.Finite.TraceLinear

/-! Ordinary strict derivatives of the base and corrected inlet on the covering line, including both representatives of the seam. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def repeatTurn (v : ℝ → ℝ) (x : ℝ) := v (phase x)

variable {w : Wing} {η p x c δ : ℝ} {Z W : ℝ → ℝ}

theorem repeat_per (v : ℝ → ℝ) : Function.Periodic (repeatTurn v) 2 :=
  fun t => congrArg v (phase_two t)

theorem repeat_value (e : Z (-1) = Z 1) (hx : x ∈ fullTurn) : repeatTurn Z x = Z x := by
  unfold repeatTurn
  rcases hx.2.eq_or_lt with i|i
  · subst x
    rwa [show phase 1 = -1 by norm_num [phase]]
  rw [phase_on ⟨hx.1,i⟩]

theorem sheet_near (hx : x ∈ fullTurn) : ∀ᶠ t in 𝓝 x, t ∈ Circle.sheet :=
  Icc_mem_nhds (lt_of_lt_of_le (by norm_num) hx.1) (lt_of_le_of_lt hx.2 (by norm_num))

theorem off_gate (h : Circle.outside x) : Circle.gate x = 0 :=
  Circle.gate_off (h.imp (fun u => by linarith) (fun u => by linarith))

theorem repeat_inside (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ) :
    repeatTurn (incident w η p) x ∈ inside :=
  (incident_spec w he hp).2 (Ico_subset_Icc_self (phase_in x))

theorem repeat_profile (r : Frame) (hp : p ∈ pBox) (hx : x ∈ fullTurn) :
    Profile r.turn p (repeatTurn (incident r.w r.η p))
      (fun t => turnRate r.w r.η p t (repeatTurn (incident r.w r.η p) t)) x := by
  let Z := repeatTurn (incident r.w r.η p)
  have i := (incident_spec r.w r.slow hp).1
  have d : ∀ᶠ t in 𝓝 x, HasDerivAt Z (turnRate r.w r.η p t (Z t)) t := by
    filter_upwards [sheet_near hx] with t ht
    have b := seam i.sol i.periodic (end_rate r.w r.η p) t
    have e : turnRate r.w r.η p (phase t) (Z t) = turnRate r.w r.η p t (Z t) := by
      rcases Circle.phase_sheet ht with f|⟨f,g⟩
      · rw [f]
      simp [turnRate,base,vertical_eq,active,unused,weight_off f,weight_off g]
    exact b.congr_deriv e
  have mt (t : ℝ) := mul_pos r.positive (base_pos r.w t (inside_band (repeat_inside r.w r.slow hp t)))
  refine ⟨d,?_,Eventually.of_forall fun t => (div_mul_cancel₀ _ (mt t).ne').symm⟩
  have a := d.self_of_nhds.continuousAt
  change ContinuousAt (fun t => turnRate r.w r.η p t (Z t)) x
  have b : 0 < r.η * base r.w x (Z x) := mt x
  have d : ContinuousAt (fun t => base r.w t (Z t)) x := by unfold base; fun_prop
  unfold turnRate vertical
  fun_prop (disch := exact b.ne')

theorem repeat_continuous {v : ℝ → ℝ} {G : ℝ → ℝ → ℝ} (s : Solves (-1) 1 G v)
    (e : v (-1) = v 1) (j : ∀ z, G 1 z = G (-1) z) :
    Continuous (repeatTurn v) :=
  continuous_iff_continuousAt.mpr fun x => (seam s e j x).continuousAt

theorem repeat_jet (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ fullTurn)
    (C : Column w η p (physicalInput c δ)) :
    HasStrictDerivAt (repeatTurn C.loop)
      (turnODE w η p c δ (repeatTurn (incident w η p)) x (repeatTurn C.loop x)) x := by
  let Z := repeatTurn (incident w η p)
  let g := repeatTurn C.loop
  let A := loopD w η p
  let B := loopQ w η p (physicalInput c δ)
  let G := fun t y => -A t*y+B t
  have j (v) : G 1 v = G (-1) v := by
    have l : Circle.outside (-1) := Or.inl (by norm_num)
    have r : Circle.outside 1 := Or.inr (by norm_num)
    simp [G,A,B,loopD,loopQ,turnA,turnB,turnDet,intercept,damping,active,unused,
      forcing,base,off_gate l,off_gate r,weight_off l,weight_off r]
  have h : Solves (-1) 1 G C.loop := C.periodic
  have dg : ∀ᶠ t in 𝓝 x, HasDerivAt g (turnODE w η p c δ Z t (g t)) t := by
    filter_upwards [sheet_near hx] with t ht
    apply (seam h C.closed j t).congr_deriv
    change G (phase t) (g t) = _
    rcases Circle.phase_sheet ht with i|⟨i,b⟩
    · simp only [G,A,B,loopD,loopQ,physicalInput,turnODE,Z,repeatTurn,drive,Field.force,sourceTerm,i]
      ring
    simp [G,A,B,loopD,loopQ,physicalInput,turnODE,turnA,turnB,turnDet,intercept,damping,
      active,unused,forcing,base,off_gate i,off_gate b,weight_off i,weight_off b]
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt dg
  have t := (incident_spec w he hp).1
  have z : Continuous Z := repeat_continuous t.sol t.periodic (end_rate w η p)
  have u : Continuous g := repeat_continuous h C.closed j
  have v : Continuous Circle.gate := (Circle.envelope_smooth ..).continuous
  have a : ContinuousAt (fun s => drive w η p δ s (Z s)) x := by
    have i := turn_positive w hx
    have l := last_height (band_last (inside_band (repeat_inside w he hp x)))
    have b : 0 < Physical.b+sourceU w x := add_pos (by norm_num [Physical.b]) i
    have e := slow_pos he
    unfold drive Field.force Field.stem Field.fan Field.tr Field.bend Field.curv normal
      Field.act Field.quad Field.grad Field.theta Field.speed Field.dxx Field.dx Field.gx
      Field.gy Field.point Field.dp Field.ddp Field.df response
    dsimp only
    change 0 < Z x at l
    fun_prop (disch := positivity)
  have b := base_pos w x (inside_band (repeat_inside w he hp x))
  have n := slow_pos he
  change 0 < base w x (Z x) at b
  have d : Continuous (fun s => base w s (Z s)) := by unfold base; fun_prop
  have q : Continuous (fun s => forcing w η s (Z s)) := by unfold forcing; fun_prop
  unfold turnODE turnA turnB turnDet
  fun_prop (disch := positivity)

end Trace

end
end RKPilot.Physical.Finite

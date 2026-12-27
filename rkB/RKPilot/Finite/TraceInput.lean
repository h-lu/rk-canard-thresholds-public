module
public import RKPilot.Finite.TraceContinuation

/-! Linear sources for the attack derivative and the two independent third-order trees. The switch stays at one on the raw continuation. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def rampUp (x : ℝ) := Real.smoothTransition ((x-riseStart)/(crest-riseStart))

theorem ramp_equal {x : ℝ} (h : x ≤ -11/100) : rampUp x = Circle.gate x := by
  rw [Circle.gate,Circle.envelope,opening_eq,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤
    (-95/1000-x)/(-95/1000 - -11/100) by rw [le_div_iff₀ (by norm_num)]; linarith),mul_one]
  rfl

theorem ramp_zero {x : ℝ} (h : x ≤ riseStart) : rampUp x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num [riseStart,crest]))

theorem ramp_one {x : ℝ} (h : crest ≤ x) : rampUp x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by norm_num [riseStart,crest])).mpr (by linarith))

theorem ramp_smooth : ContDiff ℝ 2 rampUp :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

structure Input where
  control : ℝ
  bushy : ℝ
  linear : ℝ

def control : Input := ⟨1,0,0⟩
def fitted : Input := ⟨0,1/48,0⟩
def unitChain : Input := ⟨0,0,1⟩
def physicalInput (c δ : ℝ) : Input := ⟨c,1/48,δ⟩

variable {w : Wing} {η p x c δ : ℝ} {g : ℝ → ℝ} {I : Set ℝ}

def sourceTerm (w : Wing) (η p : ℝ) (H : Input) (x z : ℝ) :=
  w.sign*(H.linear*Field.stem η p (sourceU w x) z + H.bushy*Field.fan η p (sourceU w x) z)

def loopD (w : Wing) (η p x : ℝ) :=
  turnA w η p x (incident w η p x) (incident w η p x)
def loopQ (w : Wing) (η p : ℝ) (H : Input) (x : ℝ) :=
  turnB w η x (incident w η p x)*H.control + Circle.gate x * sourceTerm w η p H x (incident w η p x)
def pathD (w : Wing) (η p x : ℝ) := rawA w η p x (joined w η p x) (joined w η p x)
def pathQ (w : Wing) (η p : ℝ) (H : Input) (x : ℝ) :=
  rawB w η x (joined w η p x)*H.control + rampUp x * sourceTerm w η p H x (joined w η p x)

theorem source_cont (w : Wing) (he : η ∈ slowBox) (p : ℝ) (H : Input)
    (hi : I ⊆ fullTurn) (a : ContinuousOn g I) (b : MapsTo g I lastBand) :
    ContinuousOn (fun x => sourceTerm w η p H x (g x)) I := by
  have d (x : ℝ) (h : x ∈ I) := turn_positive w (hi h)
  have e (x : ℝ) (h : x ∈ I) := last_height (b h)
  have k := slow_pos he
  have m (x : ℝ) (h : x ∈ I) := add_pos (by norm_num [Physical.b] : 0 < Physical.b) (d x h)
  unfold sourceTerm Field.stem Field.fan Field.tr Field.bend Field.curv normal
    Field.act Field.quad Field.grad Field.theta Field.speed Field.dxx Field.dx Field.gx
    Field.gy Field.point Field.dp Field.ddp Field.df response
  dsimp only
  fun_prop (disch := intro x hx; have j := d x hx; have u := e x hx; have o := m x hx; positivity)

theorem loopD_cont (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ContinuousOn (loopD w η p) fullTurn := by
  have a := (incident_spec w he hp).1
  have t := (turn_normal_cont w he p).comp (s := fullTurn) (f := fun x => (x,incident w η p x,incident w η p x))
    (continuousOn_id.prodMk (a.sol.cont.prodMk a.sol.cont)) (fun _ h => ⟨h,a.maps h,a.maps h⟩)
  exact t

theorem loopD_pos (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ fullTurn) :
    0 < loopD w η p x :=
  (turn_margin w he hp x ((incident_spec w he hp).1.maps hx) ((incident_spec w he hp).1.maps hx)).1

theorem loopQ_cont (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (H : Input) :
    ContinuousOn (loopQ w η p H) fullTurn := by
  have a := (incident_spec w he hp).1
  have i := source_cont w he p H (Subset.refl fullTurn) a.sol.cont (a.maps.mono_right band_last)
  have d : ContinuousOn Circle.gate fullTurn := (Circle.envelope_smooth ..).continuous.continuousOn
  have m := (turn_source_cont w η).comp (continuousOn_id.prodMk a.sol.cont)
    (fun _ h => ⟨h,a.maps h⟩)
  exact (m.mul continuousOn_const).add (d.mul i)

theorem pathD_cont (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ContinuousOn (pathD w η p) across := by
  have a := (join_sol w he hp).cont
  have d (x : ℝ) (h : x ∈ across) := turn_positive w (turn_across h)
  have e (x : ℝ) (h : x ∈ across) := last_height (join_high w he hp h)
  have m := slow_pos he
  unfold pathD rawA tilt
  fun_prop (disch := intro x hx; have j := d x hx; have i := e x hx; positivity)

theorem pathQ_cont (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (H : Input) :
    ContinuousOn (pathQ w η p H) across := by
  have a := (join_sol w he hp).cont
  have i := source_cont w he p H turn_across a (join_high w he hp)
  refine ContinuousOn.add (ContinuousOn.mul ?_ continuousOn_const) (ramp_smooth.continuous.continuousOn.mul i)
  unfold rawB
  fun_prop (disch := exact fun _ hx => (last_height (join_high w he hp hx)).ne')

end Trace

end
end RKPilot.Physical.Finite

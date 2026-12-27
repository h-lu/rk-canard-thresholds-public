module
public import RKPilot.Finite.CircleSaturation
public import RKPilot.Finite.BackwardGerm

/-! Ordinary C² representatives for the raw step, the switched step and their joint parameters. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

abbrev Params := Method × ℝ × ℝ × ℝ
abbrev Query := Params × ℝ
abbrev Source := Params × Plane
def Setup.params (r : Setup) (p : ℝ) : Params := (r.T,r.η,p,r.k)
def Setup.query (r : Setup) (p x : ℝ) : Query := (r.params p,x)

def stageInput (a : Source) := RK.input a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2
def stageMean (w : Wing) (a : Source) :=
  RK.product a.1.1.2.1 (RK.stages w (stageInput a))
def rawStep (w : Wing) (a : Source) : Plane :=
  (RK.nextD w a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2,
   RK.nextZ w a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2)

def toPhase (a : Source) : Source := (a.1,distU a.2.1,a.2.2)
def methodStep (w : Wing) (a : Source) : Plane :=
  (-((rawStep w (toPhase a)).1)/width, (rawStep w (toPhase a)).2)
def flowStep (w : Wing) (a : Source) :=
  trueFlow w (a.1.2.1,a.1.2.2.1,a.1.2.2.2,a.2)
def combined (w : Wing) (a : Source) :=
  flowStep w a + gate a.2.1 • (methodStep w a - flowStep w a)

variable {T : Method} {w : Wing} {η p k D z : ℝ}

theorem rawStep_smooth (h : RK.Domain w T η p k D z) :
    ContDiffAt ℝ 2 (rawStep w) ((T,η,p,k),D,z) := by
  let a : Source := ((T,η,p,k),D,z)
  have d : ContDiff ℝ 2 stageInput := by unfold stageInput RK.input; fun_prop
  have u := (h.smooth.of_le (m := 2) (by decide)).comp a d.contDiffAt
  have s : ContDiffAt ℝ 2 (stageMean w) a := by
    have v : ContDiff ℝ 2 (fun t : Source × RK.Rate => RK.product t.1.1.1.2.1 t.2) := by
      unfold RK.product RK.sumRow; fun_prop
    have c := v.contDiffAt.comp a (contDiffAt_id.prodMk u)
    exact c
  let f := fun v : Source × Plane =>
    (v.1.2.1 - v.1.1.2.1*v.1.1.2.2.2*v.2.1,
      RK.excess v.1.1.2.1 v.1.1.2.2.2 v.1.2.1 v.1.2.2 v.2.1 v.2.2)
  have c : ContDiff ℝ 2 f := by unfold f RK.excess; fun_prop
  have b := c.contDiffAt.comp a (contDiffAt_id.prodMk s)
  exact b

namespace Setup
variable (r : Setup) {X : Plane}

theorem methodStep_eq (p : ℝ) (X : Plane) : methodStep r.w (r.params p,X) = r.discrete p X := by
  apply Prod.ext
  · change -(distU X.1-r.η*r.k*(RK.mean r.w r.T r.η p r.k (distU X.1) X.2).1)/width =
      X.1+r.k*(r.η*(RK.mean r.w r.T r.η p r.k (distU X.1) X.2).1/width)
    unfold distU width; ring
  · rfl

theorem methodStep_smooth (hp : p ∈ pBox) (hx : X.1 ∈ window) (hz : X.2 ∈ tube) :
    ContDiffAt ℝ 2 (methodStep r.w) (r.params p,X) := by
  have h := (r.data hp (window_arc hx) hz).dom
  have a : ContDiffAt ℝ 2 (rawStep r.w) (toPhase (r.params p,X)) := rawStep_smooth h
  have g : ContDiff ℝ 2 toPhase := by unfold toPhase distU; fun_prop
  have b := a.comp (r.params p,X) g.contDiffAt
  exact (b.fst.neg.div_const _).prodMk b.snd

theorem flowStep_smooth (hp : p ∈ pBox) (hz : X.2 ∈ tube) :
    ContDiffAt ℝ 2 (flowStep r.w) (r.params p,X) := by
  have c : ContDiff ℝ 2 (fun a : Source => (a.1.2.1,a.1.2.2.1,a.1.2.2.2,a.2)) := by fun_prop
  exact (exact_smooth r.w r.slow hp r.step hz).comp (r.params p,X) c.contDiffAt

theorem combined_eq (hp : p ∈ pBox) (hz : X.2 ∈ tube) :
    combined r.w (r.params p,X) = r.mix p X := by
  have a : flowStep r.w (r.params p,X) = r.exactFlow p X := exact_eq r.w r.slow hp r.step hz
  simp only [combined,a,r.methodStep_eq,mix]

theorem combined_smooth (hp : p ∈ pBox) (hz : X.2 ∈ tube) :
    ContDiffAt ℝ 2 (combined r.w) (r.params p,X) := by
  have a := r.flowStep_smooth hp hz
  by_cases h : X.1 ∈ window
  · have g : ContDiff ℝ 2 (fun a : Source => gate a.2.1) :=
      (envelope_smooth ..).comp (by fun_prop)
    exact a.add (g.contDiffAt.smul ((r.methodStep_smooth hp h hz).sub a))
  apply a.congr_of_eventuallyEq
  have c : Continuous (fun a : Source => a.2.1) := by fun_prop
  filter_upwards [c.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds h)] with v hv
  have b : gate v.2.1 = 0 := Classical.byContradiction fun n => hv (gate_window n)
  simp [combined,b]
end Setup

end Circle

end
end RKPilot.Physical.Finite

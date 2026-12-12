module
public import RKPilot.GeneralTableau.DotMatchedTrialCubic
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.AdmissionStageJets
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import all RKPilot.FoldCubic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section


def movedGraphError {n : ℕ} (T : Table n) (v : Plane → Plane) (g u : ℝ → ℝ)
    (x d t : ℝ) : ℝ :=
  let p : Plane := (x,g x+t^2*u x)
  let out := stepOutput T.2.1 v t p (boxStages T v d t p)
  out.2-g out.1-t^2*u out.1

set_option maxHeartbeats 1000000 in
theorem moved_graph_contact {n : ℕ} {T : Table n} {v : Plane → Plane}
    {g u : ℝ → ℝ} {x d B K : ℝ} (hq : ‖(x,g x)‖ < d) (kp : 0≤K) (bp : 1≤B)
    (row : A06.RowBound T.1 B) (ord : orderTwo T)
    (lip : ∀ p a, ‖p‖≤d → ‖a‖≤d → ‖v p-v a‖≤K*‖p-a‖)
    (reg : ContDiffAt ℝ ω v (x,g x)) (gg : ContDiffAt ℝ 3 g x) (uu : ContDiffAt ℝ 3 u x)
    (tan : ∀ᶠ y in 𝓝 x, (v (y,g y)).2=(v (y,g y)).1*deriv g y)
    (eq : let q := (x,g x)
          let D := Cubic.defect (Cubic.alpha T) (Cubic.beta T) v q + fderiv ℝ v q (0,u x)
          D.2-deriv g x*D.1=deriv u x*(v q).1) :
    CubicContact (movedGraphError T v g u x d) (fun _ => 0) 0 := by
  let q := (x,g x)
  let b : Plane := (0,u x)
  let D := Cubic.defect (Cubic.alpha T) (Cubic.beta T) v q + fderiv ℝ v q b
  obtain ⟨a,ax,ra,ode⟩ := graph_orbit gg (reg.of_le (by decide)) tan
  let e := fun t => (a t,g (a t))
  have re : ContDiffAt ℝ 3 e 0 := ra.prodMk ((ax.symm ▸ gg : ContDiffAt ℝ 3 g (a 0)).comp _ ra)
  have e0 : e 0 = q := by simp [e,q,ax]
  have a1 : deriv a 0=(v q).1 := by
    have ea : deriv e 0 = v q := by rw [ode.eq_of_nhds,Function.comp_apply,ax]
    have ej := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
      (re.differentiableAt (by decide)).hasDerivAt
    rw [ea] at ej
    exact ej.deriv
  let S := fun t : ℝ => boxStages T v d t (q+t^2 • b)
  let f := fun t : ℝ => stepOutput T.2.1 v t q (S t)
  obtain ⟨rs,rows⟩ := translated_box_germ hq kp bp row lip reg b
  have si (i : Fin n) : ContDiffAt ℝ 3 (fun t => S t i) 0 :=
    (contDiffAt_apply ℝ (fun _ : Fin n => Plane) i (S 0)).comp _ (rs.of_le (by decide))
  have fi (i : Fin n) : ContDiffAt ℝ 3 (fun t => v (S t i)) 0 := by
    have z : S 0 i = q := by simpa [S] using rows.self_of_nhds i
    exact ((z.symm ▸ reg : ContDiffAt ℝ ω v (S 0 i)).of_le (by decide)).comp (f:=fun t => S t i) 0 (si i)
  have rf : ContDiffAt ℝ 3 f 0 := by
    unfold f stepOutput
    exact contDiffAt_const.add (contDiffAt_id.smul
      (ContDiffAt.sum (fun j _ => (fi j).const_smul _)))
  obtain ⟨v0,v1,v2,v3⟩ := Cubic.translated_step_jet b ord (reg.of_le (by decide)) si rows re e0 ode
  have ca : CubicContact (fun t => (f t).1) a D.1 :=
    cubic_components rf re v0 v1 v2 v3 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have cb : CubicContact (fun t => (f t).2) (g ∘ a) D.2 :=
    cubic_components rf re v0 v1 v2 v3 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have fx : (f 0).1 = x := ca.value.trans ax
  have cu := cubic_motion ((fx.symm ▸ uu : ContDiffAt ℝ 3 u (f 0).1).comp (f:=fun t => (f t).1) 0 ca.left)
  have c := (cb.sub (ca.comp (ax.symm ▸ gg : ContDiffAt ℝ 3 g (a 0)))).sub cu
  have u1 : deriv (u ∘ (fun t => (f t).1)) 0 = deriv u x*(v q).1 := by
    rw [deriv_comp 0 (by rw [fx]; exact uu.differentiableAt (by decide))
      (ca.left.differentiableAt (by decide)),ca.velocity,a1,fx]
  change D.2-deriv g x*D.1=deriv u x*(v q).1 at eq
  rw [u1,ax,eq,sub_self] at c
  simp only [Function.comp_apply,fx,sub_self] at c
  have same : movedGraphError T v g u x d =
      fun t => (f t).2-g (f t).1-t^2*(u (f t).1-u x) := by
    funext t
    have p : (x,g x+t^2*u x) = q+t^2 • b := by simp [q,b,Prod.mk_add_mk,Prod.smul_mk]
    unfold movedGraphError
    dsimp only
    rw [p]
    change ((q+t^2 • b)+t • ∑ j, T.2.1 j • v (S t j)).2- _ - _ = _
    simp only [stepOutput,f,show b.1=0 from rfl,show b.2=u x from rfl,Prod.fst_add,
      Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero]
    ring
  rw [same]
  exact c

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

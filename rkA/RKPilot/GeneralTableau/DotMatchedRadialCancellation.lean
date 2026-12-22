module
public import RKPilot.GeneralTableau.DotMatchedRadialStages
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.AdmissionStageJets
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section


variable {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf B : ℝ} {X : FittedData ρ}
    {J : Data ρ} {r h : ℝ} {θ : F.Param} {w : Wing} {V : Plane → ℝ}

variable {ψ : ℝ → ℝ} {z : Plane} {n : ℕ} {T : Table n} {d τ : ℝ}

/-- Move the divided height on an affine radius-squared ray through Γ.
The velocity u is arbitrary. Its contribution to the physical input is
quadratic in the radius parameter. -/
def radialIncrement (J : Data ρ) (T : Table n) (ψ : ℝ → ℝ)
    (d τ : ℝ) (z : Plane) (u t : ℝ) :=
  (rawIncrement T J ψ d ((z,collarGamma J ψ z+t*u),(t,τ))).2

set_option maxHeartbeats 1500000 in
theorem FittedFamily.radial_flat (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hj : J∈G) (θ : F.Param) (hz : z∈normalBase X.base w)
    (ht : |τ|≤H) (u : ℝ) :
    let f := radialIncrement J (oriented (F.atParam θ) w) (φ J) X.d τ z u
    f 0 = 0 ∧ HasDerivAt f 0 0 := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,_,h₀,geo⟩ := fit.chart
  have dp := geo.field.radius_pos
  have cap : |τ| ≤ H₀ := ht.trans (fit.sizes.2.2.2.2.2.2.trans h₀)
  have kp := zero_le_one.trans geo.field.bound_one
  have bp := zero_le_one.trans geo.budget
  have small : |τ| * Bt*K ≤ 1/2 :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap bp) kp).trans geo.steps).trans
      (by linarith only [fit.small])
  obtain ⟨_,_,x⟩ := fit.critical_region hz
  obtain ⟨yb,eq,pr,_⟩ := geo.graph J hj _ x.le
  let p : Plane := (z.1,φ J z.1)
  let T := oriented (F.atParam θ) w
  let γ := collarGamma J (φ J) z
  let q := fun t : ℝ => (z.1,φ J z.1+t*(γ+t*u))
  let v := fun b : ℝ × Plane => vector J b.1 (b.1*z.2) b.2
  let s := fun t => boxStages T (fun y => v (t,y)) X.d τ (q t)
  let out := fun t => stepOutput T.2.1 (vector J t (t*z.2)) τ (q t) (s t)
  have bd : ‖p‖<X.d := by
    rw [Prod.norm_def,max_lt_iff]
    exact ⟨x.trans (geo.room.trans (by linarith)),yb.trans_lt (by linarith)⟩
  have q0 : q 0 = p := by simp [q,p]
  have e0 : vector J 0 0 p = 0 := Prod.ext eq (by simp [vector])
  have lip0 (a b) (ha : ‖a‖ ≤ X.d) (hb : ‖b‖ ≤ X.d) :
      ‖vector J 0 0 a-vector J 0 0 b‖ ≤ K*‖a-b‖ := by
    simpa using signed_vector_lip geo.field hj (ν:=0) (L:=z.2) (by simp)
      (by simpa using dp.le) (by simpa using dp.le) ha hb
  let ss := fun _ : Fin (F.stages θ.1) => p
  have sb : ‖ss‖ < X.d := (pi_norm_lt_iff dp).mpr fun _ => bd
  have rows : Stages T.1 (vector J 0 0) τ p ss := by intro i; simp [ss,e0]
  have row := (geo.tables θ w).1
  have e : s 0=ss := by
    unfold s v
    simp only [q0,zero_mul]
    apply boxStages_eq sb rows
    intro y hy ry
    have c := update_contraction (p:=(τ,p)) kp row lip0 small hy.le sb.le
    rw [show stageUpdate T.1 (vector J 0 0) (τ,p) y=y from (funext ry).symm,
      show stageUpdate T.1 (vector J 0 0) (τ,p) ss=ss from (funext rows).symm] at c
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [c]))
  have out0 : out 0=p := by simp [out,e,ss,e0,q0,stepOutput]
  obtain ⟨_,_,_,_,_,field⟩ := uniform_critical_rate_jets hΩ hn geo 1
  have vc : ContDiffAt ℝ ω v (0,p) := by
    let l := fun b : ℝ × Plane => (b.2,(b.1,b.1*z.2))
    have b : ‖l (0,p)‖ ≤ X.d/2 := by
      refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
        ⟨x.le.trans geo.room.le,yb.trans (by linarith)⟩,?_⟩
      simp [l,Prod.norm_def]; positivity
    have r := (field J hj _ b).regular.comp (0,p) (f:=l) (by unfold l; fun_prop)
    exact r.fst.prodMk (contDiffAt_fst.mul r.snd)
  have lip : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b : Plane, ‖a‖≤X.d → ‖b‖≤X.d →
      ‖τ • v (t,a)-τ • v (t,b)‖ ≤ |τ| * K*‖a-b‖ := by
    have a : ∀ᶠ t : ℝ in 𝓝 0, |t|<1 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp)
    have b : ∀ᶠ t : ℝ in 𝓝 0, |t|<X.d :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using dp)
    have c : ∀ᶠ t : ℝ in 𝓝 0, |t*z.2|<X.d :=
      (show Continuous (fun t => |t*z.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (by simpa using dp)
    filter_upwards [a,b,c] with t ht hd hl y x hy hx
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (signed_vector_lip geo.field hj ht.le hd.le hl.le hy hx)
      (abs_nonneg τ)).trans_eq (by ring)
  obtain ⟨ds,rs⟩ := variable_step_germ (T:=T) (V:=v) (q:=q) (τ:=fun _ => τ)
    (z:=0) sb (by simpa [v,q0] using rows) (by unfold q; fun_prop) contDiffAt_const
    (fun _ => vc) (mul_nonneg (abs_nonneg τ) kp) row (by linarith only [small]) lip
  have dq : HasDerivAt q (0,γ) 0 := by
    have a := (hasDerivAt_id' (0:ℝ)).mul (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add γ)
    simpa [Pi.mul_def,q] using (hasDerivAt_const (0:ℝ) z.1).prodMk (a.const_add (φ J z.1))
  obtain ⟨reg,_,neg⟩ := fit.critical_rate hn hj hz
  have critical : ∀ᶠ a in 𝓝 z.1, (parts J 0 0 (a,φ J a)).1=0 := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const x] with a ha
    exact (geo.graph J hj a ha.le).2.1
  obtain ⟨a,da⟩ := radial_stage_derivative (s:=s) (T:=T) kp row small reg
    (radial_velocity_lip reg kp bd lip0) (pr.differentiableAt (by decide)) critical
    (collarGamma_root reg (neg.trans_lt (neg_lt_zero.mpr (half_pos fit.base.1))))
    dq (ds.differentiableAt (by decide)) rs (fun i => congrFun e i)
  change HasDerivAt out ((0,γ)+a • ((1,deriv (φ J) z.1):Plane)) 0 at da
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 da
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 da
  have dc := (pr.differentiableAt (by decide)).hasDerivAt.comp_of_eq (0:ℝ) dx
    (by simp [out0,p])
  have dh := (hasDerivAt_id' (0:ℝ)).mul (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add γ)
  change (out 0).2-φ J (out 0).1-0*(γ+0*u)=0 ∧
    HasDerivAt (fun t => (out t).2-φ J (out t).1-t*(γ+t*u)) 0 0
  refine ⟨by simp [out0,p],?_⟩
  have final := (dy.sub dc).sub dh
  convert final using 1
  · rfl
  change (0:ℝ) = γ+a*deriv (φ J) z.1-deriv (φ J) z.1*(0+a*1)-
    (1*(γ+0*u)+0*(1*u))
  ring

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

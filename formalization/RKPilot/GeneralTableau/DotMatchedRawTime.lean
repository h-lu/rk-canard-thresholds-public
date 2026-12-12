module
public import RKPilot.GeneralTableau.DotMatchedJetFamilies
public import RKPilot.GeneralTableau.DotMatchedFittedTransport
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


def radiusLast (y : (BaseInput × ℝ) × ℝ) : StepInput :=
  (y.1.1,(y.2,y.1.2))

def scaledIncrement {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (d ν : ℝ) (y : BaseInput × ℝ) :=
  ν⁻¹ • rawIncrement T J φ d (radiusLast (y,ν))

theorem rectangle_bound (U : Uniform) :
    ∃ C ≥ (1:ℝ), ∀ z ∈ chartRectangle U, ‖z‖ ≤ C := by
  have kc : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,b⟩ := kc.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  exact ⟨max 1 C,le_max_left ..,fun z hz => (b z hz).trans (le_max_right ..)⟩

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf : ℝ} {X : FittedData ρ}

set_option maxHeartbeats 1300000 in
/-- The physical output divided by the radius squared retains its
time derivatives. We take the radius as the last coordinate and use
the zero-radius identity on a neighbourhood in *all* other inputs. -/
theorem FittedFamily.timed_increments (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0 < H) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ J ∈ G, ∀ θ : F.Param, ∀ w, ∀ r ∈ Ioc 0 R, r≤1/2 →
      ∀ z ∈ chartRectangle X.base, ∀ v, |v|≤X.A+1 → ∀ τ, |τ|≤H/2 →
      FiniteJetBound m C (scaledIncrement (oriented (F.atParam θ) w) J (φ J) X.d (r^2)) ((z,v),τ) := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,rr,hh,geo⟩ := fit.chart
  have hcap : H≤H₀ := fit.sizes.2.2.2.2.2.2.trans hh
  have hp₀ := hp.trans_le hcap
  obtain ⟨C,c,raw⟩ := uniform_raw_increment_jets hΩ hn geo fit.base fit.small
    fit.sizes.2.1.le hp₀ (m+1)
  obtain ⟨M,m1,mb⟩ := rectangle_bound X.base
  let L : ((BaseInput × ℝ) × ℝ) →L[ℝ] StepInput :=
    { toFun := radiusLast
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by unfold radiusLast; fun_prop }
  let D := max ‖L‖ (max (max M (X.A+1)) (max 1 (H/2)))
  have d1 : 1 ≤ D := le_max_of_le_right (le_max_of_le_left (le_max_of_le_left m1))
  let B := ((m+1).factorial:ℝ)*C*D^(m+1)
  have bp : 0 ≤ B := by unfold B; have : 0 < C := zero_lt_one.trans_le c
                        have : 0 < D := zero_lt_one.trans_le d1
                        positivity
  refine ⟨max 1 B,le_max_left ..,?_⟩
  intro J hj θ w r hr rh z hz v hv τ ht
  have vv : 0<r^2 := sq_pos_of_pos hr.1
  have rbox : r∈Ioc 0 R₀ := ⟨hr.1,hr.2.trans rr⟩
  let T := oriented (F.atParam θ) w
  let f := rawIncrement T J (φ J) X.d ∘ L
  have reg (u) (hu : u ∈ Icc 0 (r^2)) : FiniteJetBound (m+1) B f (((z,v),τ),u) := by
    have bound : ‖L (((z,v),τ),u)‖ ≤ D := by
      change ‖((z,v),(u,τ))‖ ≤ D
      apply le_max_of_le_right
      simp only [Prod.norm_def,Real.norm_eq_abs]
      exact max_le_max (max_le_max (mb _ hz) hv)
        (max_le_max (by rw [abs_of_nonneg hu.1]; exact hu.2.trans (geo.radii r rbox).1) ht)
    have hz' := raw J hj θ w r rbox rh (H/2) ⟨(half_pos hp).le,by linarith only [hcap]⟩
      z hz v hv u hu τ (abs_le.mp ht)
    exact (FiniteJetBound.of_jetBound hz').comp (f:=L) (x:=(((z,v),τ),u))
      (FiniteJetBound.linear L (le_max_left ..) bound (m+1)) d1
  have zero : ∀ i < 1, ∀ᶠ y in 𝓝 ((z,v),τ), iteratedDeriv i (fun u => f (y,u)) 0 = 0 := by
    intro i hi
    have eq : i=0 := by omega
    have x0 : |z.1|<3*X.base.δ := by linarith only [abs_le.mpr hz.1,fit.base.1]
    have t0 : |τ| < H₀ := by linarith only [ht,hcap,hp]
    have cx : Continuous (fun y : BaseInput × ℝ => |y.1.1.1|) := by fun_prop
    have ct : Continuous (fun y : BaseInput × ℝ => |y.2|) := by fun_prop
    filter_upwards [cx.continuousAt.eventually (gt_mem_nhds x0),
      ct.continuousAt.eventually (gt_mem_nhds t0)] with y xy ty
    rw [eq,iteratedDeriv_zero]
    exact (zero_radius_germ hΩ hn geo hj fit.small (θ:=θ) (w:=w)
      (q:=y.1) (τ:=y.2) (le_of_lt ty) xy).eq_of_nhds
  have est := (finite_jet_parameter 1 m vv.le bp reg zero).smul (r^2)⁻¹
  rw [pow_one,abs_of_pos (inv_pos.mpr vv),mul_left_comm,inv_mul_cancel₀ vv.ne',mul_one] at est
  exact est.mono le_rfl (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

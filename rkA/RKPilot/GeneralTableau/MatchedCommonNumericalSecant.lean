module
public import RKPilot.GeneralTableau.MatchedCommonInterpolatedSource
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate the actual fixed-target variation along the interpolated
numerical inverse sources. The conclusion is a uniform pairwise C⁰
secant estimate on the specified C¹ strip/slope test class; it is not
an invariant graph class or a high-jet graph transform. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow MeasureTheory
open scoped Topology ContDiff BigOperators NNReal Interval
noncomputable section

def interpolatedHeightVelocity (P : State→State) (S Y : Plane→ℝ)
    (σ : ℝ→Plane→Plane) (t : ℝ) (z : Plane) : ℝ :=
  interpolatedNumericalMultiplier P S Y σ t z*(Y (σ t z)-S (σ t z))

/-- The exact conclusion for arbitrary pairs of test graphs. Each
source in the integral is a two-sided inverse of the actual
numerical input-base map for that interpolated graph. -/
def NumericalInterpolationSecant (P : State→State) (Sf : Plane→ℝ) (L C Q : ℝ) : Prop :=
  ∀ (S Y : Plane→ℝ), ContDiff ℝ 1 S → ContDiff ℝ 1 Y →
    (∀ z, (z,S z)∈normalStrip Sf) → (∀ z, (z,Y z)∈normalStrip Sf) →
    (∀ z u, |S z-S u|≤L*‖z-u‖) → (∀ z u, |Y z-Y u|≤L*‖z-u‖) →
    ∀ E : ℝ, (∀ z, |Y z-S z|≤E) →
    ∃ σ : ℝ→Plane→Plane,
      (∀ t∈Icc (0:ℝ) 1,
        Function.LeftInverse (σ t) (numericalGraphBase P (interpolatedGraph S Y t)) ∧
        Function.RightInverse (σ t) (numericalGraphBase P (interpolatedGraph S Y t)) ∧
        (∀ z u, ‖σ t z-σ t u‖≤2*‖z-u‖) ∧
        ∀ z, DifferentiableAt ℝ (σ t) z ∧ |interpolatedNumericalMultiplier P S Y σ t z|≤Q) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ u∈Icc (0:ℝ) 1, ∀ z,
        ‖σ t z-σ u z‖≤2*C*E*|t-u|) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ z,
        HasDerivWithinAt (fun u=>σ u z) (interpolatedSourceVelocity P S Y σ t z) (Icc (0:ℝ) 1) t ∧
        ‖interpolatedSourceVelocity P S Y σ t z‖≤2*C*E ∧
        HasDerivWithinAt (fun u=>interpolatedNumericalHeight P S Y σ u z)
          (interpolatedHeightVelocity P S Y σ t z) (Icc (0:ℝ) 1) t ∧
        |interpolatedHeightVelocity P S Y σ t z|≤Q*E) ∧
      ∀ z, IntervalIntegrable (fun t=>interpolatedHeightVelocity P S Y σ t z) volume 0 1 ∧
        numericalGraphHeight P Y (σ 1) z-numericalGraphHeight P S (σ 0) z=
          ∫ t in (0:ℝ)..1, interpolatedHeightVelocity P S Y σ t z ∧
        |numericalGraphHeight P Y (σ 1) z-numericalGraphHeight P S (σ 0) z|≤Q*E

theorem numerical_vertical_base_column_bound {P : State→State} {p : State} {C : ℝ}
    (dp : DifferentiableAt ℝ P p) (bj : FiniteJetBound 1 C (fun q=>(P q).1-q.1) p) :
    ‖(verticalColumn P p).1‖≤C := by
  let X := ContinuousLinearMap.fst ℝ Plane ℝ
  have d : HasFDerivAt (fun q=>(P q).1-q.1) (X.comp (fderiv ℝ P p)-X) p :=
    dp.hasFDerivAt.fst.fun_sub X.hasFDerivAt
  have b : ‖fderiv ℝ (fun q=>(P q).1-q.1) p‖≤C := by
    rw [←norm_iteratedFDeriv_one]
    exact bj.bound 1 le_rfl
  have e := (fderiv ℝ (fun q=>(P q).1-q.1) p).le_opNorm verticalUnit
  rw [d.fderiv,vertical_unit_norm,mul_one] at e
  have eq : (X.comp (fderiv ℝ P p)-X) verticalUnit=(verticalColumn P p).1 := by
    change (verticalColumn P p).1-(0:Plane)=(verticalColumn P p).1
    exact sub_zero _
  rw [eq] at e
  exact e.trans (d.fderiv ▸ b)

/-- With a genuine source-parametric derivative on the closed unit
interval, the bounded multiplier integrand is interval integrable.
We use measurability of the actual scalar derivative on the interior;
no differentiability/continuity of an arbitrary chosen inverse outside
the convex interpolation interval is required. -/
theorem interpolated_height_integral {P : State→State} {S Y : Plane→ℝ}
    {σ : ℝ→Plane→Plane} {z : Plane} {C : ℝ}
    (der : ∀ t∈Icc (0:ℝ) 1, HasDerivWithinAt (fun u=>interpolatedNumericalHeight P S Y σ u z)
      (interpolatedHeightVelocity P S Y σ t z) (Icc (0:ℝ) 1) t)
    (bound : ∀ t∈Icc (0:ℝ) 1, |interpolatedHeightVelocity P S Y σ t z|≤C) :
    IntervalIntegrable (fun t=>interpolatedHeightVelocity P S Y σ t z) volume 0 1 ∧
      numericalGraphHeight P Y (σ 1) z-numericalGraphHeight P S (σ 0) z=
        ∫ t in (0:ℝ)..1, interpolatedHeightVelocity P S Y σ t z ∧
      |numericalGraphHeight P Y (σ 1) z-numericalGraphHeight P S (σ 0) z|≤C := by
  let f := fun t=>interpolatedNumericalHeight P S Y σ t z
  let d := fun t=>interpolatedHeightVelocity P S Y σ t z
  have zer : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have C0 := (abs_nonneg _).trans (bound 0 zer)
  have da (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt f (d t) t :=
    (der t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have eq : EqOn (deriv f) d (uIoo (0:ℝ) 1) := by
    rw [uIoo_of_le zero_le_one]
    exact fun t ht=>(da t ht).deriv
  have aeBd : (fun t=>‖deriv f t‖) ≤ᵐ[volume.restrict (uIoc (0:ℝ) 1)] fun _=>‖C‖ := by
    rw [uIoc_of_le zero_le_one,←Measure.restrict_congr_set Ioo_ae_eq_Ioc,EventuallyLE,ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall (fun t ht=>by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg C0,(da t ht).deriv]
      exact bound t ⟨ht.1.le,ht.2.le⟩)
  have di : IntervalIntegrable (deriv f) volume 0 1 :=
    (intervalIntegrable_const (c:=C)).mono_fun (aestronglyMeasurable_deriv f _) aeBd
  have int : IntervalIntegrable d volume 0 1 := (intervalIntegrable_congr_uIoo eq).mp di
  have ct : ContinuousOn f (Icc 0 1) := fun t ht=>(der t ht).continuousWithinAt
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one ct da int
  have diff : numericalGraphHeight P Y (σ 1) z-numericalGraphHeight P S (σ 0) z=f 1-f 0 := by
    unfold f interpolatedNumericalHeight
    rw [interpolated_graph_one,interpolated_graph_zero]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=C) (f:=d)
    (fun t ht=>by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      exact bound t ⟨ht.1.le,ht.2⟩)
  rw [integral,Real.norm_eq_abs,sub_zero,abs_one,mul_one,←diff] at e
  exact ⟨int, diff.trans integral.symm,e⟩

set_option maxHeartbeats 2500000 in
/-- The R11 numerical graph base and multiplier conclusions, together
with the already certified ambient first jets, imply the integrated
fixed-target nonlinear secant on the exact C¹ test class. -/
theorem numerical_interpolation_secant {P : State→State} {Sf : Plane→ℝ} {A C Cv L Q : ℝ}
    (C0 : 0≤C) (refBound : ∀ z, |Sf z|≤A)
    (jets : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 Cv (fun q=>P q-q) p ∧ FiniteJetBound 1 C (fun q=>(P q).1-q.1) p)
    (inverse : ∀ G : Plane→ℝ, ContDiff ℝ 1 G →
      (∀ z, (z,G z)∈normalStrip Sf) → (∀ z u, |G z-G u|≤L*‖z-u‖) →
      ∃ σ : Plane→Plane,
        Function.LeftInverse σ (numericalGraphBase P G) ∧
        Function.RightInverse σ (numericalGraphBase P G) ∧
        (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
        ∀ z, DifferentiableAt ℝ σ z ∧ |numericalFixedTargetMultiplier P G σ z|≤Q) :
    NumericalInterpolationSecant P Sf L C Q := by
  classical
  intro S Y sr yr ss ys sl yl E diff
  let G := interpolatedGraph S Y
  have E0 := (abs_nonneg _).trans (diff 0)
  have tst (t : ℝ) (ht : t∈Icc 0 1) :=
    interpolated_graph_test_bounds ht ss ys sl yl
  have cap (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) : |G t z|≤A+1 := by
    have bd : |G t z-Sf z|≤1 := (tst t ht).1 z
    have a := abs_add_le (G t z-Sf z) (Sf z)
    rw [sub_add_cancel] at a
    linarith only [a,bd,refBound z]
  have existsInv (t : ℝ) : ∃ σ : Plane→Plane, t∈Icc 0 1 →
      Function.LeftInverse σ (numericalGraphBase P (G t)) ∧
      Function.RightInverse σ (numericalGraphBase P (G t)) ∧
      (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
      ∀ z, DifferentiableAt ℝ σ z ∧ |numericalFixedTargetMultiplier P (G t) σ z|≤Q := by
    by_cases ht : t∈Icc 0 1
    · obtain ⟨σ,spec⟩ := inverse (G t) (interpolated_graph_regular sr yr t) (tst t ht).1 (tst t ht).2
      exact ⟨σ,fun _=>spec⟩
    · exact ⟨id,fun h=>(ht h).elim⟩
  choose σ inv using existsInv
  have zero : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have Q0 := (abs_nonneg _).trans (((inv 0 zero).2.2.2 0).2)
  have bj (p : State) (hv : |p.2|<A+2) := (jets p hv).2
  have dp (p : State) (hv : |p.2|<A+2) : DifferentiableAt ℝ P p := by
    have reg := ((jets p hv).1.regular.add (contDiffAt_id (x:=p)))
    have e : ContDiffAt ℝ 1 P p := reg.congr_of_eventuallyEq
      (Eventually.of_forall fun q=>show P q=P q-q+q by abel)
    exact e.differentiableAt (by decide)
  have lip (t : ℝ) (ht : t∈Icc 0 1) (u : ℝ) (hu : u∈Icc 0 1) (z : Plane) :
      ‖σ t z-σ u z‖≤2*C*E*|t-u| := by
    let q := σ u z
    let Tu := numericalGraphBase P (G u)
    let Tt := numericalGraphBase P (G t)
    have b := ambient_base_increment_lipschitz bj (q,G u q) (q,G t q) (cap u hu q) (cap t ht q)
    have eq : ‖((q,G u q):State)-(q,G t q)‖=|G u q-G t q| := by
      change max ‖q-q‖ |G u q-G t q|=_
      rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)]
    rw [eq] at b
    have d : ‖Tu q-Tt q‖≤C*(|t-u| *E) := by
      change ‖(Tu q-q)-(Tt q-q)‖≤C*|G u q-G t q| at b
      rw [sub_sub_sub_cancel_right] at b
      have e := interpolated_graph_difference diff u t q
      rw [abs_sub_comm u t] at e
      exact b.trans (mul_le_mul_of_nonneg_left e C0)
    have rt : Tu q=z := (inv u hu).2.1 z
    have lt : σ t (Tt q)=q := (inv t ht).1 q
    calc ‖σ t z-σ u z‖=‖σ t (Tu q)-σ t (Tt q)‖ := by rw [rt,lt]
      _≤2*‖Tu q-Tt q‖ := (inv t ht).2.2.1 _ _
      _≤2*(C*(|t-u| *E)) := mul_le_mul_of_nonneg_left d zero_le_two
      _=_ := by ring
  have sc (z : Plane) : ContinuousOn (fun t=>σ t z) (Icc (0:ℝ) 1) := by
    have lipOn : LipschitzOnWith ⟨2*C*E,by positivity⟩ (fun t=>σ t z) (Icc (0:ℝ) 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro t ht u hu
      rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
      exact lip t ht u hu z
    exact lipOn.continuousOn
  have derivs (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) :=
    interpolated_source_and_height_derivative ht sr yr (inv t ht).1
      (fun u hu=>(inv u hu).2.1) ((inv t ht).2.2.2 z).1 (sc z t ht)
      (dp (σ t z,G t (σ t z)) ((cap t ht (σ t z)).trans_lt (by linarith)))
  have vel (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) :
      ‖interpolatedSourceVelocity P S Y σ t z‖≤2*C*E := by
    let p := (σ t z,G t (σ t z))
    have hv : |p.2|<A+2 := (cap t ht (σ t z)).trans_lt (by linarith)
    have cb := numerical_vertical_base_column_bound (dp p hv) (bj p hv)
    have li : LipschitzWith 2 (σ t) := LipschitzWith.of_dist_le_mul fun a b=>by
      rw [dist_eq_norm,dist_eq_norm]
      exact (inv t ht).2.2.1 a b
    have db : ‖fderiv ℝ (σ t) z‖≤2 := norm_fderiv_le_of_lipschitz ℝ li
    unfold interpolatedSourceVelocity
    rw [norm_neg,map_smul,norm_smul,Real.norm_eq_abs]
    have b := ((fderiv ℝ (σ t) z).le_opNorm (verticalColumn P p).1).trans
      (mul_le_mul db cb (norm_nonneg _) zero_le_two)
    calc _≤E*(2*C) := mul_le_mul (diff _) b (norm_nonneg _) E0
      _=_ := by ring
  have hb (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) :
      |interpolatedHeightVelocity P S Y σ t z|≤Q*E := by
    unfold interpolatedHeightVelocity
    rw [abs_mul]
    exact mul_le_mul ((inv t ht).2.2.2 z).2 (diff _) (abs_nonneg _) Q0
  refine ⟨σ,inv,lip,?_,?_⟩
  · intro t ht z
    exact ⟨(derivs t ht z).1,vel t ht z,(derivs t ht z).2,hb t ht z⟩
  · intro z
    exact interpolated_height_integral (fun t ht=>(derivs t ht z).2) (fun t ht=>hb t ht z)

/-- The endpoint inequality is independent of any choice of actual
inverse made previously. A left inverse at an endpoint must equal
the two-sided inverse furnished along the interpolation. -/
theorem numerical_secant_endpoint_contraction {P : State→State} {Sf S Y : Plane→ℝ}
    {σ τ : Plane→Plane} {L C Q E : ℝ}
    (sec : NumericalInterpolationSecant P Sf L C Q)
    (sr : ContDiff ℝ 1 S) (yr : ContDiff ℝ 1 Y)
    (ss : ∀ z, (z,S z)∈normalStrip Sf) (ys : ∀ z, (z,Y z)∈normalStrip Sf)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖) (yl : ∀ z u, |Y z-Y u|≤L*‖z-u‖)
    (diff : ∀ z, |Y z-S z|≤E)
    (sInv : Function.LeftInverse σ (numericalGraphBase P S))
    (yInv : Function.LeftInverse τ (numericalGraphBase P Y)) :
    ∀ z, |numericalGraphHeight P Y τ z-numericalGraphHeight P S σ z|≤Q*E := by
  obtain ⟨η,inv,_,_,bound⟩ := sec S Y sr yr ss ys sl yl E diff
  have zmem : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have omem : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have r0 := (inv 0 zmem).2.1
  have r1 := (inv 1 omem).2.1
  rw [interpolated_graph_zero] at r0
  rw [interpolated_graph_one] at r1
  have eq0 : η 0=σ := by
    funext z
    calc η 0 z=σ (numericalGraphBase P S (η 0 z)) := (sInv _).symm
      _=σ z := by rw [r0 z]
  have eq1 : η 1=τ := by
    funext z
    calc η 1 z=τ (numericalGraphBase P Y (η 1 z)) := (yInv _).symm
      _=τ z := by rw [r1 z]
  intro z
  have b := (bound z).2.2
  rwa [eq0,eq1] at b


end
end RKPilot.SmallStep.CompactFold.CommonCompletion

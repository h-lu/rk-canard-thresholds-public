module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusSlopeAlignment

/-! R37. Same-cell ratio of the literal continuous normal kernel.
The local normal integral is taken between the two actual moving
numerical radii. It is not a continuous flight substituted for the
numerical step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def retainedContinuousNormalRatio (U : Uniform) (f : Selection) (w : Wing) (r : ℝ)
    (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  fixedRadiusNormalKernel U f w r ((p l).1/r,l)/fixedRadiusNormalKernel U f w r ((q l).1/r,l)

def fixedRadiusNormalCellIntegral (U : Uniform) (f : Selection) (w : Wing) (r : ℝ)
    (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  ∫ z in (q l).1/r..(p l).1/r,fixedRadiusNormalRate U f w r (z,l)

def fixedRadiusRatioBudget (C S : ℝ) : ℝ := Real.exp (C+S)*(C+S)^2+C

/-- Exact continuous normal ratio on the moving admitted endpoints. -/
theorem fixed_radius_continuous_ratio_integral {U : Uniform} {f : Selection} {w : Wing}
    {r L : ℝ} {p q : ℝ→Plane}
    (cont : ContinuousOn (fixedRadiusNormalRate U f w r) (fixedRadiusQuadratureRect U r))
    (rp : 0<r) (valid : U.valid)
    (x : ((p L).1/r,L)∈fixedRadiusQuadratureRect U r)
    (y : ((q L).1/r,L)∈fixedRadiusQuadratureRect U r) :
    retainedContinuousNormalRatio U f w r p q L=
      Real.exp (-fixedRadiusNormalCellIntegral U f w r p q L) := by
  have Z0 : 0≤fixedRadiusQuadratureEnd U r := by unfold fixedRadiusQuadratureEnd; have := valid.1; positivity
  have i := intervalIntegral.integral_add_adjacent_intervals
    (quadrature_slice_integrable cont y.2 ⟨le_rfl,Z0⟩ y.1)
    (quadrature_slice_integrable cont y.2 y.1 x.1)
  unfold retainedContinuousNormalRatio fixedRadiusNormalKernel responseKernel fixedRadiusNormalCellIntegral
  rw [←Real.exp_sub,←i]
  congr 1
  ring

set_option maxHeartbeats 2000000 in
/-- Actual normal ratio and its derivative to first order in H.
The O(H²) normal quadrature is the R36 moving-cell theorem;
the exponentiation step uses its derivative, with both endpoints. -/
theorem actual_fixed_radius_continuous_ratio {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh Cmult L K Dtime Btime Ctime S : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1) (hl : L∈Icc U.Llo U.Lhi)
    (Km0 : 0≤Kmesh) (K1 : 1≤K) (D0 : 0≤Dtime) (C0 : 0≤Ctime)
    (geom : ActualFlowComparatorGeometry U f w r)
    (normal : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
      (quadratureRateColumn U f w r) K)
    (speed : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (quadratureSpeedColumn U f w r) K)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (near : ∀ i≤N,∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p i l).1/r,l)∈fixedRadiusQuadratureRect U r)
    {k : ℕ} (hk : k<N)
    (time : FixedRadiusMeshTimeExpansion U f w r h L Dtime Btime Ctime (p (k+1)) (p k))
    (slope : DetuningJetBound (Icc U.Llo U.Lhi) L S (retainedFixedRadiusFlowSlope U f w r (p k))) :
    let I := Icc U.Llo U.Lhi
    let H := h*r
    let R := retainedContinuousNormalRatio U f w r (p (k+1)) (p k)
    let s := retainedFixedRadiusFlowSlope U f w r (p k)
    let C := fixedRadiusQuadratureCellBudget K (Kmesh*U.δ) Dtime Ctime
    DetuningJetBound I L (fixedRadiusRatioBudget C S*H^2) (fun l=>R l-(1-H*s l)) ∧
    DetuningJetBound I L ((fixedRadiusRatioBudget C S+S)*H) (fun l=>R l-1) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let C := fixedRadiusQuadratureCellBudget K (Kmesh*U.δ) Dtime Ctime
  let E := fixedRadiusMovingQuadratureCell U f w r h (fixedRadiusNormalRate U f w r) (p (k+1)) (p k)
  let t := fixedRadiusNormalCellIntegral U f w r (p (k+1)) (p k)
  let s := retainedFixedRadiusFlowSlope U f w r (p k)
  let R := retainedContinuousNormalRatio U f w r (p (k+1)) (p k)
  let Kc := fixedRadiusRatioBudget C S
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have Hp := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have H2 : H^2≤H := by nlinarith only [mul_le_mul_of_nonneg_right H1 Hp.le]
  have a := actual_fixed_radius_moving_cell_quadrature valid rp hp hl Km0 K1 D0 C0 geom normal speed chart motion hk near time
  have eb : DetuningJetBound I L (C*H^2) E := ⟨a.column,a.value,a.rate⟩
  have eg : (fun l=>t l-H*s l)=ᶠ[𝓝[I] L] E := by
    filter_upwards [near k hk.le] with l hy
    let y := (p k l).1/r
    let j := innerComparatorColumns U f w r l
    have aa : 0<j.a y := (by norm_num : (0:ℝ)<1/16).trans_le
      ((actual_inner_comparator_derivatives valid rp hy.2 geom).physical y (quadrature_rect_subset valid rp hy).1).2.2.1
    change t l-H*j.p y=t l-H*(j.a y*(j.p y/j.a y))
    field_simp [aa.ne']
  have err := eb.congr hl eg
  have hs := slope.const_mul uid H
  rw [abs_of_pos Hp] at hs
  have tB : DetuningJetBound I L ((C+S)*H) t := by
    have e := err.add uid hs
    have eq : (fun l=>t l-H*s l+H*s l)=t := by funext l; ring
    rw [eq] at e
    apply e.mono
    have C0 : 0≤C := by
      unfold C fixedRadiusQuadratureCellBudget
      have := valid.1
      positivity
    nlinarith only [mul_le_mul_of_nonneg_left H2 C0]
  have fc : ContinuousOn (fixedRadiusNormalRate U f w r) (fixedRadiusQuadratureRect U r) :=
    fun q hq=>(normal.regular q hq).continuousWithinAt
  have Rg : R=ᶠ[𝓝[I] L] fun l=>Real.exp (-t l) := by
    filter_upwards [near (k+1) (by omega),near k hk.le] with l hx hy
    exact fixed_radius_continuous_ratio_integral fc rp valid hx hy
  have expErr := tB.exp_linear_error uid Hp.le H1 (add_nonneg (by unfold C fixedRadiusQuadratureCellBudget; have := valid.1; positivity) slope.nonneg)
  have addErr := expErr.sub uid err
  have err' := addErr.congr hl (show (fun l=>R l-(1-H*s l))=ᶠ[𝓝[I] L]
      fun l=>(Real.exp (-t l)-(1-t l))-(t l-H*s l) by
    filter_upwards [Rg] with l h
    rw [h]; ring)
  have cellErr : DetuningJetBound I L (Kc*H^2) (fun l=>R l-(1-H*s l)) := by
    apply err'.mono
    unfold Kc fixedRadiusRatioBudget H
    ring_nf
    rfl
  refine ⟨cellErr,?_⟩
  have e := cellErr.sub uid hs
  have eq : (fun l=>R l-(1-H*s l)-H*s l)=fun l=>R l-1 := by funext l; ring
  rw [eq] at e
  apply e.mono
  have K0 : 0≤Kc := by
    unfold Kc fixedRadiusRatioBudget C fixedRadiusQuadratureCellBudget
    have := valid.1
    positivity
  nlinarith only [mul_le_mul_of_nonneg_left H2 K0]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

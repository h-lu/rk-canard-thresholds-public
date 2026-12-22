module
public import RKPilot.GeneralTableau.MatchedCommonActualHermiteMixedResidual
import all RKPilot.GeneralTableau.MatchedCommonActualHermiteQuadrature
import all RKPilot.GeneralTableau.MatchedCommonHermiteCenterTransport

/-! R31. The actual retained R30 comparison charts have the mixed
residual estimate edge by edge. All smallness requirements are
obtained on independent upper faces of the original family. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
/-- No relation between r and h is needed for the new inner-stage
differentiation and the original physical branch readback. The
absolute row and weight bounds use the same compact tableau family. -/
theorem uniform_hermite_mixed_faces (F : Family) (U : Uniform) {d : ℝ}
    (valid : U.valid) (dp : 0<d) :
    ∃ B≥(1:ℝ), ∃ R>0, ∃ H>0,
      ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H, ∀ θ : F.Param,
        let T := F.atParam θ
        orderTwo T ∧ RowBound T.1 B ∧ RowBound (inverseTable T).1 B ∧
        (∑ i,|T.2.1 i|≤B) ∧ HermiteMixedFaces T U d r h B := by
  obtain ⟨B,B1,tables⟩ := family_cubic_bounds F
  let W := detuningWidth U
  let A := actualExcessBudget U
  let Q := B^3+1
  let R := min 1 (min (1/(2*(1+W))) (min (1/(8*A*(1+W))) (min (1/(16*Q)) (d/(2*(1+2*U.δ))))))
  let H := min 1 (min (U.δ/80) (1/(32*B^2*(1+2*U.δ))))
  have A0 := (actual_excess_budget_pos valid).le
  have Ap := actual_excess_budget_pos valid
  have W0 : 0≤W := detuningWidth_nonneg U
  have δp := valid.1
  have B0 := zero_le_one.trans B1
  have Qp : 0<Q := by unfold Q; positivity
  have Rp : 0<R := by unfold R; positivity
  have Hp : 0<H := by unfold H; positivity
  have rfaces : R≤1 ∧ R≤1/(2*(1+W)) ∧ R≤1/(8*A*(1+W)) ∧ R≤1/(16*Q) ∧ R≤d/(2*(1+2*U.δ)) := by
    have e : R≤R := le_rfl
    simpa only [R,le_min_iff] using e
  have hfaces : H≤1 ∧ H≤U.δ/80 ∧ H≤1/(32*B^2*(1+2*U.δ)) := by
    have e : H≤H := le_rfl
    simpa only [H,le_min_iff] using e
  refine ⟨B,B1,R,Rp,H,Hp,?_⟩
  intro r hr h hh θ
  let T := F.atParam θ
  obtain ⟨ord,row,wt,_,row',_,_,_,α,β⟩ := tables θ
  have rp := hr.1
  have hp := hh.1
  have r1 := hr.2.trans rfaces.1
  have h1 := hh.2.trans hfaces.1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have ν1 : r^2≤1 := νr.trans r1
  have Qbound : |heightShift T|≤Q := by
    unfold heightShift Q
    rw [abs_div,show |(2:ℝ)|=2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (Cubic.alpha T) (Cubic.beta T),α,β]
  have par : r*W<1 := by
    have e := (le_div_iff₀ (show 0<2*(1+W) by positivity)).mp (hr.2.trans rfaces.2.1)
    linarith only [e,rp]
  have env : A*(r^2+r*W)≤1/8 := by
    have e := (le_div_iff₀ (show 0<8*A*(1+W) by positivity)).mp (hr.2.trans rfaces.2.2.1)
    nlinarith only [e,mul_le_mul_of_nonneg_left νr A0]
  have sh : |heightShift T| *(h*r)^2≤1/16 := by
    have e := (le_div_iff₀ (show 0<16*Q by positivity)).mp (hr.2.trans rfaces.2.2.2.1)
    have hrle : h*r≤r := mul_le_of_le_one_left rp.le h1
    have sq : (h*r)^2≤r := (pow_le_pow_left₀ (mul_nonneg hp.le rp.le) hrle 2).trans νr
    exact (mul_le_mul Qbound sq (sq_nonneg _) Qp.le).trans (by linarith only [e])
  have tube : r*(1+2*U.δ)≤d/2 := by
    have e := (le_div_iff₀ (show 0<2*(1+2*U.δ) by positivity)).mp (hr.2.trans rfaces.2.2.2.2)
    linarith only [e]
  have st : h*B^2*(r+2*U.δ)≤1/32 := by
    have e := (le_div_iff₀ (show 0<32*B^2*(1+2*U.δ) by positivity)).mp (hh.2.trans hfaces.2.2)
    have f := mul_le_mul_of_nonneg_left (show r+2*U.δ≤1+2*U.δ by linarith only [r1])
      (show 0≤h*B^2 by positivity)
    nlinarith only [e,f]
  have launch : 5*(h*r^2)≤U.δ/16 := by
    linarith only [hh.2.trans hfaces.2.1,mul_le_of_le_one_right hp.le ν1]
  exact ⟨ord,row,row',wt,⟨⟨rp,r1⟩,⟨hp,h1⟩,par,env,sh,tube,st,launch⟩⟩

/-- The mixed flow-side Taylor remainder on the actual retained
R30 fixed-count graph, with both moving source and target columns. -/
def ActualRetainedMixedFlowTaylor {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L Kflow Kmesh : ℝ) (N : ℕ)
    (p : ℕ→ℝ→Plane) : Prop :=
  ∀ k<N,
    let target := fun l=>(p k l).1
    let I := Icc U.Llo U.Lhi
    let H := h*r
    let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
    let x := ξ L/r
    let y := target L/r
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
    let v := (deriv target L-A (0,1))/A (1,0)
    let vx := v/r
    let vy := deriv target L/r
    let j := innerComparatorColumns U f w r L
    let Δ := y-x
    let Bf := mixedFlowColumnBudget U Kflow
    AlignedResidualDerivative (ρ:=ρ) T U f w d r h L target ∧
    HasDerivWithinAt (fun l=>orientedFlowHeight f w (ξ l,l)/r^2)
      (j.p x*vx+j.Q x) I L ∧
    HasDerivWithinAt (fun l=>orientedFlowHeight f w (target l,l)/r^2)
      (j.p y*vy+j.Q y) I L ∧
    |j.p y*vy+j.Q y-(j.p x+j.b x*Δ+j.c x*Δ^2/2)*vy-
        (j.Q x+j.Q₁ x*Δ+j.Q₂ x*Δ^2/2)|≤
      20000000*Bf^4*(Kmesh+1)*H^3*r*(1+x)^5

theorem actual_retained_mixed_flow_taylor {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h C Cx Cl Kmesh Kflow Cmult L : ℝ} {N : ℕ}
    {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p) :
    ActualRetainedMixedFlowTaylor (ρ:=ρ) T U f w d r h L Kflow Kmesh N p := by
  intro k hk
  exact actual_aligned_mixed_flow_taylor valid rp r1 hp Km0 Kf0 geom param cells inverse (chart.2.2.2 k hk).1

/-- R30 same-chart witnesses, with the new mixed flow-side Taylor bound appended. -/
def SameCompletedHermiteMixedFlowTaylor {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K C : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop :=
  ∃ b : Rates,
    b.lower=1/8 ∧ b.upper=3 ∧ b.decay=finiteDampingRate U ∧ b.loss=finiteDampingLoss U Cjet ∧
    let I := Icc U.Llo U.Lhi
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Cl := C27*(1+Kflow)
    let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
    ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
      (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      ∃ g : TargetChart (q (N L+1)) (t,L),
        (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
        FiniteJetBound 1 ((1+Kmesh*U.δ)*Couter*h^3*r^4)
          (movingCorrectedLaunchError q g w r h (f.m w) V) L ∧
        ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k)) ∧
        ActualRetainedHermiteComparison (ρ:=ρ) T U f w d r h L B ((1+Kmesh*U.δ)*Couter) Mv b (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k)) V
          (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L)
          (movingCorrectedLaunchError q g w r h (f.m w) V L) ∧
        ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult
          ((1+Kmesh*U.δ)*Couter) Mv b (N L+1) (fun k=>retainedMovingPoint q g (N L+1-k)) V
          (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L) ∧
        ActualRetainedMixedFlowTaylor (ρ:=ρ) T U f w d r h L Kflow Kmesh (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k))


set_option maxHeartbeats 2500000 in
theorem same_completed_hermite_mixed_flow_taylor {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K C Couter : ℝ}
    {f : Selection} {S V : Plane→ℝ} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h)
    (Kf0 : 0≤Kflow) (Csec0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed)
    (aligned : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (quadrature : SameCompletedHermiteQuadratureTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K C f S V Couter a N) :
    SameCompletedHermiteMixedFlowTaylor (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K C f S V Couter a N := by
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  have δp := valid.1
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  obtain ⟨b,blo,bhi,bdec,bloss,read⟩ := quadrature
  refine ⟨b,blo,bhi,bdec,bloss,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,launch,finite,old,quad⟩ := read L hl
  refine ⟨t,ht,zero,g,germ,launch,finite,old,quad,?_⟩
  exact actual_retained_mixed_flow_taylor valid rp r1 hp Km0 Kf0 aligned.geometry
    aligned.parameterColumn aligned.cells aligned.inverse quad.1

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

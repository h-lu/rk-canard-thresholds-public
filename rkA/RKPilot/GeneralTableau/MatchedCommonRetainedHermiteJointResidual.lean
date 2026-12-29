module
public import RKPilot.GeneralTableau.MatchedCommonActualHermiteJointResidual
import all RKPilot.GeneralTableau.MatchedCommonRetainedHermiteMixedResidual
import all RKPilot.GeneralTableau.NumericTransport
import all RKPilot.GeneralTableau.SharpChain

/-! R32. Read the total differentiated Hermite remainder on every
actual retained R31 edge. Its polynomial has a genuine finite
Gaussian mass with the original numerical prefix multipliers.
This is not a bound for the whole differentiated center error. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The literal R29 Hermite-subtracted remainder on a moving
retained numerical target q. -/
def retainedHermiteRemainder {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (q : ℝ→Plane) : ℝ→ℝ :=
  fun l=>movingFiniteResidual (ρ:=ρ) T U f w d r h q l+
    outward w*(h*r)^4*FoldResidual.gamma T*
      FoldResidual.hermite (movingAlignedSource (ρ:=ρ) T U f w d r h q l/r)

/-- The exact R27 column plus the differentiated quartic term
at the actual aligned inverse of q, not at the numerical source. -/
def retainedHermiteRemainderDerivative {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L : ℝ) (q : ℝ→Plane) : ℝ :=
  let target := fun l=>(q l).1
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target+
    outward w*(h*r)^4*FoldResidual.gamma T*(2*m.x L*m.vx)

/-- The uniform total derivative bound on every actual retained
fixed-count edge, with the polynomial measured at its numerical
predecessor z_{k+1}. -/
def ActualRetainedHermiteJointResidual {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L B Kflow Cl Kmesh : ℝ)
    (N : ℕ) (p : ℕ→ℝ→Plane) : Prop :=
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let z := fun k=>(p k L).1/r
  ∀ k<N,
    let Q := retainedHermiteRemainder (ρ:=ρ) T U f w d r h (p k)
    let D := retainedHermiteRemainderDerivative (ρ:=ρ) T U f w d r h L (p k)
    HasDerivWithinAt Q D I L ∧ derivWithin Q I L=D ∧
    |D|≤(2:ℝ)^24*jointHermiteResidualBudget U B Kflow Cl Kmesh*
      H^3*r*(6+z (k+1))^24

theorem joint_hermite_residual_budget_nonneg {U : Uniform} {B Kflow Cl Kmesh : ℝ}
    (B0 : 0≤B) (Kf0 : 0≤Kflow) (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) :
    0≤jointHermiteResidualBudget U B Kflow Cl Kmesh := by
  unfold jointHermiteResidualBudget hermiteMotionConstant mixedFlowColumnBudget
  have := detuningWidth_nonneg U
  positivity

set_option maxHeartbeats 1500000 in
theorem actual_retained_hermite_joint_residual {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh Kflow Cmult L : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p) :
    ActualRetainedHermiteJointResidual (ρ:=ρ) T U f w d r h L B Kflow Cl Kmesh N p := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let z := fun k=>(p k L).1/r
  let C₀ := jointHermiteResidualBudget U B Kflow Cl Kmesh
  have C0 : 0≤C₀ := joint_hermite_residual_budget_nonneg (zero_le_one.trans B1) Kf0 Cl0 Km0
  have rp := faces.radius.1
  have Hp := mul_pos faces.step.1 rp
  have H1 : H≤1 := (mul_le_mul faces.step.2 faces.radius.2 rp.le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨_,nodes,_,edges⟩ := chart
  intro k hk
  let target := fun l=>(p k l).1
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let Q := retainedHermiteRemainder (ρ:=ρ) T U f w d r h (p k)
  let D := retainedHermiteRemainderDerivative (ρ:=ρ) T U f w d r h L (p k)
  have e := (edges k hk).1
  have derivative := actual_aligned_hermite_joint_residual_derivative (ρ:=ρ) (T:=T)
    (U:=U) (f:=f) (w:=w) (d:=d) (r:=r) (h:=h) (B:=B) (C:=C)
    (Cx:=Cx) (Cl:=Cl) (Kmesh:=Kmesh) (Kflow:=Kflow) (L:=L)
    (p:=p (k+1) L) (q:=p k L) (target:=target)
    valid region B1 ord rows inv weights Cl0 Km0 Kf0 faces geom param cells inverse e
  have der : HasDerivWithinAt Q D I L := derivative.1
  have eq := der.derivWithin (uniqueDiffOn_Icc valid.2.1 L e.targetRoom.2)
  have bg := e.source.2.1
  change |ξ-(p (k+1) L).1|≤5*(h*r^2) at bg
  have gap : |ξ/r-z (k+1)|≤5*H := by
    unfold z
    rw [←sub_div,abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact bg.trans_eq (by unfold H; ring)
  have x0 : 0≤ξ/r := div_nonneg e.source.1.1.le rp.le
  have high : 1+2*(ξ/r)≤2*(6+z (k+1)) := by linarith only [(abs_le.mp gap).2,H1]
  have pow := pow_le_pow_left₀ (show 0≤1+2*(ξ/r) by positivity) high 24
  have bd : |D|≤C₀*H^3*r*(1+2*(ξ/r))^24 := derivative.2
  have up := mul_le_mul_of_nonneg_left pow (show 0≤C₀*H^3*r by positivity)
  change HasDerivWithinAt Q D I L ∧ derivWithin Q I L=D ∧
    |D|≤(2:ℝ)^24*C₀*H^3*r*(6+z (k+1))^24
  exact ⟨der,eq,bd.trans (up.trans_eq (by rw [mul_pow]; ring))⟩

def jointHermiteMassBudget (b : Rates) : ℝ :=
  transportAmplitude b*6^24*momentBudget b.exponent 24

/-- Absolute mass of just the new total derivative forcing,
with the actual R28 numerical prefix product. It is a genuine
summability statement, not the derivative of the complete
weighted sum or of the center error. -/
theorem actual_hermite_joint_forcing_mass {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B Kflow Cl Kmesh Cmult : ℝ} {N : ℕ}
    {p : ℕ→ℝ→Plane}
    (b : Rates) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (const0 : 0≤jointHermiteResidualBudget U B Kflow Cl Kmesh)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (joint : ActualRetainedHermiteJointResidual (ρ:=ρ) T U f w d r h L B Kflow Cl Kmesh N p) :
    let I := Icc U.Llo U.Lhi
    let H := h*r
    let P := fun j=>∏ k∈Finset.range j,movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k) L
    (∑ k∈Finset.range N,P k*|derivWithin (retainedHermiteRemainder (ρ:=ρ) T U f w d r h (p k)) I L|)≤
      (2:ℝ)^24*jointHermiteResidualBudget U B Kflow Cl Kmesh*jointHermiteMassBudget b*H^2*r := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let z := fun k=>(p k L).1/r
  let Q := fun k=>retainedHermiteRemainder (ρ:=ρ) T U f w d r h (p k)
  let P := fun j=>∏ k∈Finset.range j,movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k) L
  let C := (2:ℝ)^24*jointHermiteResidualBudget U B Kflow Cl Kmesh
  have C0 : 0≤C := by unfold C; positivity
  have Hp : 0<H := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨zz,nodes,mesh,_⟩ := chart
  have pre := finite.2.2.1
  change ∀ j≤N,0<P j ∧ P j≤transportAmplitude b*Real.exp (-b.exponent*(z j)^2) at pre
  have ap : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have A0 : 0≤transportAmplitude b := (Real.exp_pos _).le
  have mas := mesh_gaussian_sum ap Hp H1 zz nodes mesh 24
  have bd (k : ℕ) (hk : k∈Finset.range N) : P k*(6+z (k+1))^24≤
      (transportAmplitude b*6^24)*(Real.exp (-b.exponent*(z k)^2)*(1+z (k+1))^24) := by
    have z0 := nodes (k+1) (by have := Finset.mem_range.mp hk; omega)
    have e := pow_le_pow_left₀ (show 0≤6+z (k+1) by positivity)
      (show 6+z (k+1)≤6*(1+z (k+1)) by linarith only [z0]) 24
    have p := (pre k (Finset.mem_range.mp hk).le).2
    exact (mul_le_mul p e (by positivity) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have sb := Finset.sum_le_sum bd
  rw [←Finset.mul_sum] at sb
  have a := mul_le_mul_of_nonneg_left sb Hp.le
  have b' := mul_le_mul_of_nonneg_left mas (show 0≤transportAmplitude b*6^24 by positivity)
  have mass : H*(∑ k∈Finset.range N,P k*(6+z (k+1))^24)≤jointHermiteMassBudget b := by
    unfold jointHermiteMassBudget
    nlinarith only [a,b']
  have leTerm (k : ℕ) (hk : k∈Finset.range N) :
      P k*|derivWithin (Q k) I L|≤(C*H^2*r)*(H*(P k*(6+z (k+1))^24)) := by
    have e := joint k (Finset.mem_range.mp hk)
    have e' : |derivWithin (Q k) I L|≤C*H^3*r*(6+z (k+1))^24 := by
      rw [e.2.1]
      exact e.2.2
    exact (mul_le_mul_of_nonneg_left e' (pre k (Finset.mem_range.mp hk).le).1.le).trans_eq (by ring)
  have sum := Finset.sum_le_sum leTerm
  rw [←Finset.mul_sum,←Finset.mul_sum] at sum
  exact sum.trans ((mul_le_mul_of_nonneg_left mass (show 0≤C*H^2*r by positivity)).trans_eq (by unfold C; ring))


/-- Append the actual joint residual and its absolute derivative mass
to every R31 same-chart clause. No change of graph or terminal data. -/
def SameCompletedHermiteJointResidual {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C : ℝ)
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
          (fun k=>retainedMovingPoint q g (N L+1-k)) ∧
        let p := fun k=>retainedMovingPoint q g (N L+1-k)
        let H := h*r
        let P := fun j=>∏ k∈Finset.range j,movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k) L
        ActualRetainedHermiteJointResidual (ρ:=ρ) T U f w d r h L Bmix Kflow Cl Kmesh (N L+1) p ∧
        (∑ k∈Finset.range (N L+1),P k*
          |derivWithin (retainedHermiteRemainder (ρ:=ρ) T U f w d r h (p k)) I L|)≤
          (2:ℝ)^24*jointHermiteResidualBudget U Bmix Kflow Cl Kmesh*jointHermiteMassBudget b*H^2*r

set_option maxHeartbeats 2000000 in
theorem same_completed_hermite_joint_residual {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
    {d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Couter : ℝ}
    {f : Selection} {S V : Plane→ℝ} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d)
    (B1 : 1≤Bmix) (ord : orderTwo T) (rows : RowBound T.1 Bmix)
    (inv : RowBound (inverseTable T).1 Bmix) (weights : ∑ i,|T.2.1 i|≤Bmix)
    (C270 : 0≤C27) (Kf0 : 0≤Kflow) (Csec0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed)
    (faces : HermiteMixedFaces T U d r h Bmix)
    (aligned : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (mixed : SameCompletedHermiteMixedFlowTaylor (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K C f S V Couter a N) :
    SameCompletedHermiteJointResidual (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C f S V Couter a N := by
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  have δp := valid.1
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  have C0 := joint_hermite_residual_budget_nonneg (U:=U) (B:=Bmix) (Kflow:=Kflow) (Cl:=Cl) (Kmesh:=Kmesh)
    (zero_le_one.trans B1) Kf0 Cl0 Km0
  obtain ⟨b,blo,bhi,bdec,bloss,read⟩ := mixed
  refine ⟨b,blo,bhi,bdec,bloss,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,launch,finite,old,quad,mixedFlow⟩ := read L hl
  refine ⟨t,ht,zero,g,germ,launch,finite,old,quad,mixedFlow,?_⟩
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (N L+1-k)
  have chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L (N L+1) p := quad.1
  have joint := actual_retained_hermite_joint_residual valid region B1 ord rows inv weights Cl0 Km0 Kf0
    faces aligned.geometry aligned.parameterColumn aligned.cells aligned.inverse chart
  exact ⟨joint,actual_hermite_joint_forcing_mass b faces.radius.1 faces.step.1
    faces.radius.2 faces.step.2 C0 chart finite joint⟩

/-- Uniform extension of the already established R31 same-chart data
on independent positive upper faces. In application one intersects
these faces with those of the accepted family theorem. The selected
f, S, V, physical sections and phase/count witnesses are arguments,
not new existential choices. -/
theorem uniform_same_completed_hermite_joint_residual {ρ : Radii} (F : Family)
    {φ : ℝ→ℝ} {U : Uniform} {d C27 Cjet Kflow Csection Cpar Kseed B Mv K C Couter : ℝ}
    (valid : U.valid) (dp : 0<d) (region : U.stageRegion=ball 0 d)
    (C270 : 0≤C27) (Kf0 : 0≤Kflow) (Csec0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) :
    ∃ Bmix≥(1:ℝ), ∃ R>0, ∃ H>0,
      ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H, ∀ θ : F.Param, ∀ w : Wing,
        ∀ (f : Selection) (S V : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ),
          SameCompletedAlignedFlow (ρ:=ρ) (F.atParam θ) φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
          SameCompletedHermiteMixedFlowTaylor (ρ:=ρ) (F.atParam θ) φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K C f S V Couter a N →
          SameCompletedHermiteJointResidual (ρ:=ρ) (F.atParam θ) φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C f S V Couter a N := by
  obtain ⟨Bmix,B1,R,Rp,H,Hp,read⟩ := uniform_hermite_mixed_faces F U valid dp
  refine ⟨Bmix,B1,R,Rp,H,Hp,?_⟩
  intro r hr h hh θ w f S V a N aligned mixed
  obtain ⟨ord,rows,inv,weights,faces⟩ := read r hr h hh θ
  exact same_completed_hermite_joint_residual valid region B1 ord rows inv weights
    C270 Kf0 Csec0 Cp0 Ks0 faces aligned mixed

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

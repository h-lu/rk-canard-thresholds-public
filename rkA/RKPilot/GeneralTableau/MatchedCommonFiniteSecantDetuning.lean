module
public import RKPilot.GeneralTableau.MatchedCommonMovingChordColumns

/-! R28. The actual finite multiplier is differentiated, including
both moving chord endpoints, physical stage columns, and the
comparator's averaged slope. The value equality is first established
on the local germ so that its product rule is legitimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 2000000 in
/-- The same R27 value identity with its value-only hypotheses.
This form applies along a fixed-count local germ, without having
to assume a new quantitative derivative bound at its neighbours. -/
theorem finite_shifted_comparator_value_on_pair {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C L ξ : ℝ} {p q : Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (h0 : 0≤h) (C0 : 0≤C)
    (small : C*h*(1+comparatorSpatialBudget U)≤1/16)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (hl : L∈Icc U.Llo U.Lhi) (pr : ‖p‖<d/2) (ps : p.1∈Icc 0 U.δ) (cs : ξ∈Icc 0 U.δ)
    (cr : ‖shiftedFlowInput T f w r h (ξ,L)‖<d/2)
    (step : q=cell T (canonicalDatum ρ) w d (r^2) h (p,L))
    (xeq : shiftedFlowBase (ρ:=ρ) T f w d r h (ξ,L)=q.1) :
    let c := shiftedFlowInput T f w r h (ξ,L)
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    let A := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
    let B := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
    let e := averagedComparatorSlope f w r p.1 ξ L
    let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
    A≥3/4 ∧ 1-(-B/A)*e≥3/4 ∧ M∈Icc (1/2:ℝ) 2 ∧
      dividedComparatorError T f w r h L q=M*dividedComparatorError T f w r h L p+
        dividedAlignedResidual (ρ:=ρ) T f w d r h L ξ q.1 := by
  let c := shiftedFlowInput T f w r h (ξ,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let A := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
  let B := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
  let Vx := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (1,0)
  let Vy := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (0,1)
  let e := averagedComparatorSlope f w r p.1 ξ L
  let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
  have reg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (comparatorChord p c s,L) :=
    cells.regular w L hl _ (comparator_chord_room pr cr hs).le
  have bound := comparator_averaged_column_bound (w:=w) h0 C0 cells hl pr cr
  have tx : |A-1|≤C*h := by
    simpa [A,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z) (1,0)
  have ty : |B|≤C*h := by
    simpa [B,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z) (0,1)
  have vx : |Vx|≤C*h := by
    simpa [Vx,Prod.norm_def] using bound (.snd ℝ ℝ ℝ) (fun z=>norm_snd_le z) (1,0)
  have vy : |Vy-1|≤C*h := by
    simpa [Vy,Prod.norm_def] using bound (.snd ℝ ℝ ℝ) (fun z=>norm_snd_le z) (0,1)
  have es := comparator_slope_chord valid rp r1 geom ps cs hl
  have S0 : 0≤comparatorSpatialBudget U := (abs_nonneg _).trans es.1
  have margins := finite_comparator_secant_margins C0 h0 S0 small tx ty vx vy es.1
  have core := physical_column_chord_identity reg (.fst ℝ ℝ ℝ)
  have vert := physical_column_chord_identity reg (.snd ℝ ℝ ℝ)
  change (F (c,L)).1=q.1 at xeq
  change q=F (p,L) at step
  have eqn : A*(p.1-ξ)+B*(p.2-c.2)=0 := by
    change (F (p,L)).1-(F (c,L)).1=A*(p.1-ξ)+B*(p.2-c.2) at core
    rw [←step,xeq,sub_self] at core
    exact core.symm
  have hgt : p.2-c.2=(p.2-shiftedFlowHeight T f w r h (p.1,L))+e*(p.1-ξ) := by
    have er : shiftedFlowHeight T f w r h (p.1,L)-c.2=e*(p.1-ξ) := by
      unfold c shiftedFlowInput shiftedFlowHeight e
      change orientedFlowHeight f w (p.1,L)+_-(orientedFlowHeight f w (ξ,L)+_)=_
      rw [add_sub_add_right_eq_sub]
      exact es.2
    linarith only [er]
  have vz : (q.2-shiftedFlowHeight T f w r h (q.1,L))-
      ((F (c,L)).2-shiftedFlowHeight T f w r h (q.1,L))=Vx*(p.1-ξ)+Vy*(p.2-c.2) := by
    change (F (p,L)).2-(F (c,L)).2=Vx*(p.1-ξ)+Vy*(p.2-c.2) at vert
    rw [←step] at vert
    linarith only [vert]
  have law := finite_comparator_algebra (ne_of_gt (lt_of_lt_of_le (by norm_num) margins.1))
    (ne_of_gt (lt_of_lt_of_le (by norm_num) margins.2.1)) eqn hgt vz
  change _=M*(p.2-shiftedFlowHeight T f w r h (p.1,L))+_ at law
  refine ⟨margins.1,margins.2.1,margins.2.2,?_⟩
  unfold dividedComparatorError dividedAlignedResidual
  change (q.2-shiftedFlowHeight T f w r h (q.1,L))/r^2=
    M*((p.2-shiftedFlowHeight T f w r h (p.1,L))/r^2)+((F (c,L)).2-shiftedFlowHeight T f w r h (q.1,L))/r^2
  rw [law,add_div,mul_div_assoc]

def finiteMultiplierDerivativeBudget (C S J K : ℝ) : ℝ := (12+16*S)*J+8*C*K

set_option maxHeartbeats 2000000 in
theorem finite_multiplier_differentiation {I : Set ℝ} {L C h S J K W : ℝ}
    {A B X Y e : ℝ→ℝ} {da db dx dy de : ℝ}
    (C0 : 0≤C) (h0 : 0≤h) (S0 : 0≤S) (J0 : 0≤J) (K0 : 0≤K) (W0 : 0≤W)
    (small : C*h*(1+S)≤1/16)
    (tx : |A L-1|≤C*h) (ty : |B L|≤C*h) (vx : |X L|≤C*h) (vy : |Y L-1|≤C*h) (es : |e L|≤S)
    (aD : HasDerivWithinAt A da I L) (bD : HasDerivWithinAt B db I L)
    (xD : HasDerivWithinAt X dx I L) (yD : HasDerivWithinAt Y dy I L)
    (eD : HasDerivWithinAt e de I L)
    (daB : |da|≤J*h*W) (dbB : |db|≤J*h*W) (dxB : |dx|≤J*h*W) (dyB : |dy|≤J*h*W)
    (deB : |de|≤K*W) :
    let α := fun l=> -B l/A l
    let dα := (-db-α L*da)/A L
    let dN := dy+dα*X L+α L*dx
    let D := fun l=>1-α l*e l
    let dD := -(dα*e L+α L*de)
    let M := fun l=>finiteComparatorMultiplier (A l) (B l) (X l) (Y l) (e l)
    let dM := (dN-M L*dD)/D L
    HasDerivWithinAt M dM I L ∧ |dM|≤finiteMultiplierDerivativeBudget C S J K*h*W := by
  let α := fun l=> -B l/A l
  let dα := (-db-α L*da)/A L
  let N := fun l=>Y l+α l*X l
  let dN := dy+dα*X L+α L*dx
  let D := fun l=>1-α l*e l
  let dD := -(dα*e L+α L*de)
  let M := fun l=>finiteComparatorMultiplier (A l) (B l) (X l) (Y l) (e l)
  let dM := (dN-M L*dD)/D L
  have margins := finite_comparator_secant_margins C0 h0 S0 small tx ty vx vy es
  have ap : 0<A L := lt_of_lt_of_le (by norm_num) margins.1
  have dp : 0<D L := lt_of_lt_of_le (by norm_num) margins.2.1
  have ch : C*h≤1/16 := by nlinarith only [small,mul_nonneg (mul_nonneg C0 h0) S0]
  have ab : |α L|≤2*C*h := by
    unfold α
    rw [abs_div,abs_neg,abs_of_pos ap,div_le_iff₀ ap]
    have t := mul_le_mul_of_nonneg_right margins.1 (show 0≤2*C*h by positivity)
    nlinarith only [t,ty,mul_nonneg C0 h0]
  have a1 : |α L|≤1 := by linarith only [ab,ch]
  have x1 : |X L|≤1 := by linarith only [vx,ch]
  have mB : |M L|≤2 := by
    rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1/2).trans margins.2.2.1)]
    exact margins.2.2.2
  have alD : HasDerivWithinAt α dα I L := by
    have r := bD.neg.div aD ap.ne'
    convert r using 1
    unfold dα α
    simp only [Pi.neg_apply]
    field_simp [ap.ne']
  have nD : HasDerivWithinAt N dN I L := by
    have r := yD.add (alD.mul xD)
    convert r using 1
    unfold dN
    ring
  have dD' : HasDerivWithinAt D dD I L := by
    have r := (alD.mul eD).const_sub 1
    convert r using 1
  have mm : HasDerivWithinAt M dM I L := by
    have r := nD.div dD' dp.ne'
    convert r using 1
    · rfl
    · unfold dM
      rw [show M L=N L/D L from rfl]
      field_simp [dp.ne']
  refine ⟨mm,?_⟩
  have dA : |dα|≤4*J*h*W := by
    unfold dα
    rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have e := abs_sub (-db) (α L*da)
    rw [abs_neg,abs_mul] at e
    have a := mul_le_mul a1 daB (abs_nonneg _) zero_le_one
    have b := mul_le_mul_of_nonneg_right margins.1 (show 0≤4*J*h*W by positivity)
    nlinarith only [e,a,b,dbB,show 0≤J*h*W by positivity]
  have dNB : |dN|≤6*J*h*W := by
    unfold dN
    have e := abs_add_le (dy+dα*X L) (α L*dx)
    have t := abs_add_le dy (dα*X L)
    rw [abs_mul] at e t
    have a := mul_le_mul dA x1 (abs_nonneg _) (show 0≤4*J*h*W by positivity)
    have b := mul_le_mul a1 dxB (abs_nonneg _) zero_le_one
    nlinarith only [dyB,a,b,e,t]
  have dDB : |dD|≤(4*J*S+2*C*K)*h*W := by
    unfold dD
    rw [abs_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have a := mul_le_mul dA es (abs_nonneg _) (show 0≤4*J*h*W by positivity)
    have b := mul_le_mul ab deB (abs_nonneg _) (show 0≤2*C*h by positivity)
    nlinarith only [a,b]
  change |dM|≤_
  unfold dM
  rw [abs_div,abs_of_pos dp,div_le_iff₀ dp]
  have e := abs_sub dN (M L*dD)
  rw [abs_mul] at e
  have a := mul_le_mul mB dDB (abs_nonneg _) (by norm_num : 0≤(2:ℝ))
  have b := mul_le_mul_of_nonneg_right margins.2.1
    (show 0≤finiteMultiplierDerivativeBudget C S J K*h*W by unfold finiteMultiplierDerivativeBudget; positivity)
  unfold finiteMultiplierDerivativeBudget at b ⊢
  nlinarith only [e,dNB,a,b,show 0≤J*h*W by positivity,show 0≤J*S*h*W by positivity,
    show 0≤C*K*h*W by positivity]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

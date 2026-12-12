module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusFlowColumns

/-! R34. At fixed positive r the entire closed comparator rectangle
has a finite uniform bound for the actual fourth spatial remainder
and for the fourth Taylor remainders of its two first columns.
These bounds do not require a new numerical graph or a higher jet
of the fixed numerical graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit A06 FoldResidual
open scoped ContDiff Topology BigOperators
noncomputable section

def fixedRadiusFlowBudget (U : Uniform) (Kflow r : ℝ) : ℝ :=
  2000*(160000*(mixedFlowColumnBudget U Kflow*(1+U.δ/r))^4)^2

structure FixedRadiusFlowBounds (j : InnerComparatorColumns) (z K : ℝ) : Prop where
  one : 1≤K
  radius : z∈Icc 0 K
  slope : |j.p z|≤K
  curvature : |j.b z|≤K
  third : |j.c z|≤K
  fourth : |j.d z|≤K
  fifth : |fixedRadiusFifth j z|≤K
  detuning : |j.Q z|≤K
  mixedOne : |j.Q₁ z|≤K
  mixedTwo : |j.Q₂ z|≤K
  mixedThree : |j.Q₃ z|≤K
  mixedFour : |fixedRadiusDetuningFourth j z|≤K

set_option maxHeartbeats 2000000 in
theorem actual_fixed_radius_flow_bounds {U : Uniform} {f : Selection} {w : Wing}
    {r L Kflow z : ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (hl : L∈Icc U.Llo U.Lhi) (hz : z∈Icc 0 (U.δ/r))
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) :
    FixedRadiusFlowBounds (innerComparatorColumns U f w r L) z (fixedRadiusFlowBudget U Kflow r) := by
  let j := innerComparatorColumns U f w r L
  let Bf := mixedFlowColumnBudget U Kflow
  let Wz := Bf*(1+z)
  let W := Bf*(1+U.δ/r)
  let M := 160000*W^4
  let K := fixedRadiusFlowBudget U Kflow r
  have δp := valid.1
  have cols := actual_inner_comparator_column_bounds valid rp r1 Kf0 hl hz geom param
  obtain ⟨B1,pB,bB,cB,dB,QB,Q1B,Q2B,Q3B⟩ := cols
  have B0 : 0≤Bf := zero_le_one.trans B1
  have z0 := hz.1
  have Wz1 : 1≤Wz := by unfold Wz; nlinarith only [B1,mul_nonneg B0 z0]
  have Wz0 := zero_le_one.trans Wz1
  have wzW : Wz≤W := mul_le_mul_of_nonneg_left (by linarith only [hz.2]) B0
  have W1 := Wz1.trans wzW
  have W0 := zero_le_one.trans W1
  have Wp (i : ℕ) (hi : i≤4) : W^i≤W^4 := pow_le_pow_right₀ W1 hi
  have BfW : Bf≤W := by
    unfold W
    exact le_mul_of_one_le_right B0 (by linarith only [div_nonneg δp.le rp.le])
  have zW : z≤W := by
    have e : 1+z≤Wz := by unfold Wz; exact le_mul_of_one_le_left (by positivity) B1
    linarith only [e,wzW]
  have M1 : 1≤M := by unfold M; nlinarith only [one_le_pow₀ W1 (n:=4)]
  have M0 := zero_le_one.trans M1
  have kEq : K=2000*M^2 := rfl
  have MK : M≤K := by rw [kEq]; nlinarith only [mul_le_mul_of_nonneg_right M1 M0,M0]
  have WB : W≤M := by unfold M; nlinarith only [Wp 1 (by decide),pow_nonneg W0 4]
  have pM : |j.p z|≤M := (pB.trans wzW).trans WB
  have zM : z≤M := zW.trans WB
  have bM : |j.b z|≤M := by
    have e := bB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Wz0 wzW 2) (by norm_num))
    unfold M
    nlinarith only [e,Wp 2 (by decide),pow_nonneg W0 4]
  have cM : |j.c z|≤M := by
    have e := cB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Wz0 wzW 3) (by norm_num))
    unfold M
    nlinarith only [e,Wp 3 (by decide),pow_nonneg W0 4]
  have dM : |j.d z|≤M := dB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Wz0 wzW 4) (by norm_num))
  have Br : Bf*r≤W := (mul_le_of_le_one_right B0 r1).trans BfW
  have QM : |j.Q z|≤M := (QB.trans Br).trans WB
  have q1M : |j.Q₁ z|≤M := by
    have e : 32*Bf*r*Wz≤32*W^2 := by
      calc
        _=32*(Bf*r)*Wz := by ring
        _≤32*W*W := by gcongr
        _=_ := by ring
    unfold M
    nlinarith only [Q1B,e,Wp 2 (by decide),pow_nonneg W0 4]
  have q2M : |j.Q₂ z|≤M := by
    have e : 1600*Bf*r*Wz^2≤1600*W^3 := by
      calc
        _=1600*(Bf*r)*Wz^2 := by ring
        _≤1600*W*W^2 := by gcongr
        _=_ := by ring
    unfold M
    nlinarith only [Q2B,e,Wp 3 (by decide),pow_nonneg W0 4]
  have q3M : |j.Q₃ z|≤M := by
    calc
      _≤160000*Bf*r*Wz^3 := Q3B
      _=160000*(Bf*r)*Wz^3 := by ring
      _≤160000*W*W^3 := by gcongr
      _=M := by unfold M; ring
  have lo := ((actual_inner_comparator_derivatives valid rp hl geom).physical z hz).2.2.1
  have ap : 0<j.a z := (by norm_num : (0:ℝ)<1/16).trans_le lo
  have b3 : |2-j.b z|≤3*M := (abs_sub ..).trans (by norm_num; linarith only [M1,bM])
  have p3 : |2*z-j.p z|≤3*M := (abs_sub ..).trans (by
    rw [abs_of_nonneg (by positivity : 0≤2*z)]
    linarith only [zM,pM])
  have b6 : |6*j.b z-6|≤12*M := (abs_sub ..).trans (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith only [bM,M1])
  have p6 : |4*j.p z-6*z|≤10*M := (abs_sub ..).trans (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (by positivity : 0≤6*z)]
    linarith only [pM,zM])
  have divB {v : ℝ} (bound : |v|≤40*M^2) : |v/j.a z|≤K := by
    rw [abs_div,abs_of_pos ap,div_le_iff₀ ap,kEq]
    have e := mul_le_mul_of_nonneg_right lo (show 0≤2000*M^2 by positivity)
    nlinarith only [bound,e,sq_nonneg M]
  have fifth : |fixedRadiusFifth j z|≤K := by
    unfold fixedRadiusFifth
    apply divB
    have t :=
      (abs_sub (j.d z*j.p z+4*j.b z*j.c z-6*(2-j.b z)*j.c z) (4*(2*z-j.p z)*j.d z)).trans
        (add_le_add ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)
    refine t.trans ?_
    simp only [abs_mul]
    norm_num
    calc
      _≤M*M+4*M*M+6*(3*M)*M+4*(3*M)*M := by gcongr
      _≤40*M^2 := by nlinarith only [sq_nonneg M]
  have mixed : |fixedRadiusDetuningFourth j z|≤K := by
    unfold fixedRadiusDetuningFourth
    apply divB
    refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add (abs_add_le ..) le_rfl)) le_rfl)).trans ?_
    simp only [abs_mul]
    norm_num
    calc
      _≤M*M+4*M*M+(12*M)*M+(10*M)*M := by gcongr
      _≤40*M^2 := by nlinarith only [sq_nonneg M]
  exact ⟨M1.trans MK,⟨z0,zM.trans MK⟩,pM.trans MK,bM.trans MK,cM.trans MK,dM.trans MK,
    fifth,QM.trans MK,q1M.trans MK,q2M.trans MK,q3M.trans MK,mixed⟩

/-- Required fixed-r Taylor and Lipschitz comparisons, on the
closed inward segment of the *same* continuous flow graph. -/
structure FixedRadiusFlowSegment (j : InnerComparatorColumns) (x y K : ℝ) : Prop where
  heightTaylor : |j.Y y-j.Y x-j.p x*(y-x)-j.b x*(y-x)^2/2-j.c x*(y-x)^3/6|≤K*|y-x|^4
  slopeTaylor : |j.p y-j.p x-j.b x*(y-x)-j.c x*(y-x)^2/2-j.d x*(y-x)^3/6|≤K*|y-x|^4
  detuningTaylor : |j.Q y-j.Q x-j.Q₁ x*(y-x)-j.Q₂ x*(y-x)^2/2-j.Q₃ x*(y-x)^3/6|≤K*|y-x|^4
  heightGap : |j.Y y-j.Y x|≤K*|y-x|
  slopeGap : |j.p y-j.p x|≤K*|y-x|
  detuningGap : |j.Q y-j.Q x|≤K*|y-x|
  thirdGap : |j.c y-j.c x|≤K*|y-x|
  fourthGap : |j.d y-j.d x|≤K*|y-x|
  mixedThreeGap : |j.Q₃ y-j.Q₃ x|≤K*|y-x|

theorem actual_fixed_radius_flow_segment {U : Uniform} {f : Selection} {w : Wing}
    {r L Kflow x y : ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (hl : L∈Icc U.Llo U.Lhi) (hx : x∈Icc 0 (U.δ/r)) (hy : y∈Icc 0 x)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) :
    FixedRadiusFlowSegment (innerComparatorColumns U f w r L) x y (fixedRadiusFlowBudget U Kflow r) := by
  let j := innerComparatorColumns U f w r L
  let K := fixedRadiusFlowBudget U Kflow r
  let I := Icc y x
  let D := actual_inner_comparator_derivatives valid rp hl geom
  have sub : I⊆Icc 0 (U.δ/r) := Icc_subset_Icc hy.1 hx.2
  have bound (u : ℝ) (hu : u∈I) : FixedRadiusFlowBounds j u K :=
    actual_fixed_radius_flow_bounds valid rp r1 Kf0 hl (sub hu) geom param
  have K0 : 0≤K := zero_le_one.trans (bound x ⟨hy.2,le_rfl⟩).one
  have yd (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.Y (j.p u) I u := (D.spatial u (sub hu)).1.mono sub
  have pd (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.p (j.b u) I u := (D.spatial u (sub hu)).2.1.mono sub
  have bd (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.b (j.c u) I u := (D.spatial u (sub hu)).2.2.1.mono sub
  have cd (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.c (j.d u) I u := (D.spatial u (sub hu)).2.2.2.mono sub
  have qd (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.Q (j.Q₁ u) I u := (D.mixed u (sub hu)).1.mono sub
  have q1d (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.Q₁ (j.Q₂ u) I u := (D.mixed u (sub hu)).2.1.mono sub
  have q2d (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.Q₂ (j.Q₃ u) I u := (D.mixed u (sub hu)).2.2.mono sub
  have dd (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.d (fixedRadiusFifth j u) I u :=
    (actual_fixed_radius_high_flow_columns valid rp hl (sub hu) geom).1.mono sub
  have q3d (u : ℝ) (hu : u∈I) : HasDerivWithinAt j.Q₃ (fixedRadiusDetuningFourth j u) I u :=
    (actual_fixed_radius_high_flow_columns valid rp hl (sub hu) geom).2.mono sub
  have gap {g g' : ℝ→ℝ} (der : ∀ u∈I,HasDerivWithinAt g (g' u) I u)
      (B : ∀ u∈I,|g' u|≤K) : |g y-g x|≤K*|y-x| := by
    have e := (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le der
      (fun u hu=>by simpa only [Real.norm_eq_abs] using B u hu) ⟨hy.2,le_rfl⟩ ⟨le_rfl,hy.2⟩
    simpa only [Real.norm_eq_abs] using e
  exact ⟨fixed_radius_closed_third_taylor hy.2 K0 yd pd bd cd (fun u hu=>(bound u hu).fourth),
    fixed_radius_closed_third_taylor hy.2 K0 pd bd cd dd (fun u hu=>(bound u hu).fifth),
    fixed_radius_closed_third_taylor hy.2 K0 qd q1d q2d q3d (fun u hu=>(bound u hu).mixedFour),
    gap yd (fun u hu=>(bound u hu).slope),
    gap pd (fun u hu=>(bound u hu).curvature),
    gap qd (fun u hu=>(bound u hu).mixedOne),
    gap cd (fun u hu=>(bound u hu).fourth),
    gap dd (fun u hu=>(bound u hu).fifth),
    gap q3d (fun u hu=>(bound u hu).mixedFour)⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

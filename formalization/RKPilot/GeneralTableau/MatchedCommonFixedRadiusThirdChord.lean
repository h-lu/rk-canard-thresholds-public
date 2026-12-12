module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusFlowTaylor

/-! R34. A differentiated divided Taylor remainder on the actual
moving comparator segment. The shrinking length is cancelled
algebraically, not by differentiating a value estimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual
open scoped ContDiff Topology BigOperators
noncomputable section

def fixedRadiusTaylorError (j : InnerComparatorColumns) (x y : ℝ) : ℝ :=
  j.Y y-j.Y x-j.p x*(y-x)-j.b x*(y-x)^2/2-j.c x*(y-x)^3/6

/-- The third chord, written to display its regular zero-length
value. Away from zero length this is exactly the ordinary divided
third Taylor difference. -/
def fixedRadiusThirdChord (j : InnerComparatorColumns) (x y : ℝ) : ℝ :=
  j.c x/6+fixedRadiusTaylorError j x y/(y-x)^3

theorem fixed_radius_third_chord_identity (j : InnerComparatorColumns) {x y : ℝ} (ne : y-x≠0) :
    j.Y y=j.Y x+j.p x*(y-x)+j.b x*(y-x)^2/2+
      fixedRadiusThirdChord j x y*(y-x)^3 := by
  unfold fixedRadiusThirdChord fixedRadiusTaylorError
  field_simp
  ring

def fixedRadiusSlopeError (j : InnerComparatorColumns) (x y : ℝ) : ℝ :=
  j.p y-j.p x-j.b x*(y-x)-j.c x*(y-x)^2/2-j.d x*(y-x)^3/6

def fixedRadiusMixedError (j : InnerComparatorColumns) (x y : ℝ) : ℝ :=
  j.Q y-j.Q x-j.Q₁ x*(y-x)-j.Q₂ x*(y-x)^2/2-j.Q₃ x*(y-x)^3/6

def fixedRadiusTaylorErrorVelocity (j : InnerComparatorColumns) (x y vx vy : ℝ) : ℝ :=
  fixedRadiusSlopeError j x y*vy+fixedRadiusMixedError j x y+
    j.d x*(y-x)^3/6*(vy-vx)

theorem fixed_radius_moving_taylor_error_derivative {U : Uniform} {f : Selection} {w : Wing}
    {r L vx vy : ℝ} {x y : ℝ→ℝ}
    (dx : HasDerivWithinAt x vx (Icc U.Llo U.Lhi) L)
    (dy : HasDerivWithinAt y vy (Icc U.Llo U.Lhi) L)
    (cx : FixedRadiusMovingFlowColumns U f w r L x vx)
    (cy : FixedRadiusMovingFlowColumns U f w r L y vy) :
    HasDerivWithinAt
      (fun l=>fixedRadiusTaylorError (innerComparatorColumns U f w r l) (x l) (y l))
      (fixedRadiusTaylorErrorVelocity (innerComparatorColumns U f w r L) (x L) (y L) vx vy)
      (Icc U.Llo U.Lhi) L := by
  let j := innerComparatorColumns U f w r L
  have d := dy.sub dx
  have e := (((cy.height.sub cx.height).sub (cx.slope.mul d)).sub
    ((cx.curvature.mul (d.pow 2)).div_const 2)).sub ((cx.third.mul (d.pow 3)).div_const 6)
  convert e using 1
  · rfl
  change fixedRadiusTaylorErrorVelocity j (x L) (y L) vx vy=_
  unfold fixedRadiusTaylorErrorVelocity fixedRadiusSlopeError fixedRadiusMixedError
  simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply, Pi.sub_apply]
  simp only [j]
  ring

/-- Actual total derivative of the chord, including the moving
denominator. The two points need not have equal velocities. -/
theorem fixed_radius_moving_third_chord_derivative {U : Uniform} {f : Selection} {w : Wing}
    {r L vx vy : ℝ} {x y : ℝ→ℝ}
    (dx : HasDerivWithinAt x vx (Icc U.Llo U.Lhi) L)
    (dy : HasDerivWithinAt y vy (Icc U.Llo U.Lhi) L)
    (cx : FixedRadiusMovingFlowColumns U f w r L x vx)
    (cy : FixedRadiusMovingFlowColumns U f w r L y vy)
    (ne : y L-x L≠0) :
    let j := innerComparatorColumns U f w r L
    let Δ := y L-x L
    HasDerivWithinAt
      (fun l=>fixedRadiusThirdChord (innerComparatorColumns U f w r l) (x l) (y l))
      ((j.d (x L)*vx+j.Q₃ (x L))/6+
        fixedRadiusTaylorErrorVelocity j (x L) (y L) vx vy/Δ^3-
        3*fixedRadiusTaylorError j (x L) (y L)*(vy-vx)/Δ^4)
      (Icc U.Llo U.Lhi) L := by
  let j := innerComparatorColumns U f w r L
  let Δ := y L-x L
  have e := fixed_radius_moving_taylor_error_derivative dx dy cx cy
  have t := (cx.third.div_const 6).add (e.div ((dy.sub dx).pow 3) (pow_ne_zero 3 ne))
  convert t using 1
  · rfl
  change (j.d (x L)*vx+j.Q₃ (x L))/6+
    fixedRadiusTaylorErrorVelocity j (x L) (y L) vx vy/Δ^3-
      3*fixedRadiusTaylorError j (x L) (y L)*(vy-vx)/Δ^4=_
  simp only [Nat.cast_ofNat,Nat.reduceSub]
  change _=(j.d (x L)*vx+j.Q₃ (x L))/6+
    (fixedRadiusTaylorErrorVelocity j (x L) (y L) vx vy*Δ^3-
      fixedRadiusTaylorError j (x L) (y L)*(3*Δ^2*(vy-vx)))/(Δ^3)^2
  field_simp [show Δ≠0 from ne]
  ring

/-- Quantitative estimate of the divided third chord and its true
moving detuning derivative against the *target* cubic column.
K is a fixed-radius flow budget and A bounds the two velocities
and their step-scaled difference. -/
structure FixedRadiusChordComparison (j : InnerComparatorColumns) (x y vx vy K A H : ℝ) : Prop where
  value : |fixedRadiusThirdChord j x y-j.c y/6|≤10*K*H
  velocity : |(j.d x*vx+j.Q₃ x)/6+
      fixedRadiusTaylorErrorVelocity j x y vx vy/(y-x)^3-
      3*fixedRadiusTaylorError j x y*(vy-vx)/(y-x)^4-
      (j.d y*vy+j.Q₃ y)/6|≤20*K*(A+1)*H

set_option maxHeartbeats 1000000 in
theorem fixed_radius_third_chord_comparison {j : InnerComparatorColumns}
    {x y vx vy K A H : ℝ}
    (bx : FixedRadiusFlowBounds j x K)
    (seg : FixedRadiusFlowSegment j x y K) (A1 : 1≤A) (H0 : 0≤H)
    (ne : y-x≠0) (mesh : |y-x|≤5*H) (V : |vy|≤A) (dv : |vy-vx|≤A*H) :
    FixedRadiusChordComparison j x y vx vy K A H := by
  let Δ := y-x
  let E := fixedRadiusTaylorError j x y
  let Es := fixedRadiusSlopeError j x y
  let Eq := fixedRadiusMixedError j x y
  let Ed := fixedRadiusTaylorErrorVelocity j x y vx vy
  have K0 := zero_le_one.trans bx.one
  have A0 := zero_le_one.trans A1
  have dp : 0 < |Δ| := abs_pos.mpr ne
  have EB : |E|≤K*|Δ|^4 := seg.heightTaylor
  have EsB : |Es|≤K*|Δ|^4 := seg.slopeTaylor
  have EqB : |Eq|≤K*|Δ|^4 := seg.detuningTaylor
  have div3 : |E/Δ^3|≤K*|Δ| := by
    rw [abs_div,abs_pow,div_le_iff₀ (pow_pos dp 3)]
    convert EB using 1
    ring
  have cg : |j.c x/6-j.c y/6|≤K*|Δ|/6 := by
    rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6),abs_sub_comm]
    exact div_le_div_of_nonneg_right seg.thirdGap (by norm_num)
  have vb : |fixedRadiusThirdChord j x y-j.c y/6|≤10*K*H := by
    change |j.c x/6+E/Δ^3-j.c y/6|≤_
    rw [add_sub_right_comm]
    have e := (abs_add_le (j.c x/6-j.c y/6) (E/Δ^3)).trans (add_le_add cg div3)
    linarith only [e,mul_le_mul_of_nonneg_left mesh K0,mul_nonneg K0 H0]
  have EdB : |Ed|≤K*|Δ|^4*(A+1)+K*|Δ|^3/6*(A*H) := by
    have e := (abs_add_le (Es*vy+Eq) (j.d x*Δ^3/6*(vy-vx))).trans
      (add_le_add (abs_add_le (Es*vy) Eq) le_rfl)
    change |Ed|≤_ at e
    simp only [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)] at e
    refine e.trans ?_
    calc
      _≤(K*|Δ|^4)*A+K*|Δ|^4+K*|Δ|^3/6*(A*H) := by gcongr; exact bx.fourth
      _=_ := by ring
  have ddiv : |Ed/Δ^3|≤K*|Δ| *(A+1)+K*(A*H)/6 := by
    rw [abs_div,abs_pow,div_le_iff₀ (pow_pos dp 3)]
    convert EdB using 1
    ring
  have Ediv4 : |3*E*(vy-vx)/Δ^4|≤3*K*A*H := by
    rw [abs_div,abs_pow,div_le_iff₀ (pow_pos dp 4)]
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    calc
      _≤3*(K*|Δ|^4)*(A*H) := by gcongr
      _=_ := by ring
  have dg : |j.d x-j.d y|≤K*|Δ| := by rw [abs_sub_comm]; exact seg.fourthGap
  have qg : |j.Q₃ x-j.Q₃ y|≤K*|Δ| := by rw [abs_sub_comm]; exact seg.mixedThreeGap
  have td : |(j.d x*vx+j.Q₃ x)/6-(j.d y*vy+j.Q₃ y)/6|≤
      (K*A*H+K*|Δ| *(A+1))/6 := by
    rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [show j.d x*vx+j.Q₃ x-(j.d y*vy+j.Q₃ y)=
      j.d x*(vx-vy)+(j.d x-j.d y)*vy+(j.Q₃ x-j.Q₃ y) by ring]
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    simp only [abs_mul]
    rw [abs_sub_comm vx vy]
    calc
      _≤K*(A*H)+(K*|Δ|)*A+K*|Δ| := by gcongr; exact bx.fourth
      _=_ := by ring
  refine ⟨vb,?_⟩
  change |(j.d x*vx+j.Q₃ x)/6+Ed/Δ^3-3*E*(vy-vx)/Δ^4-(j.d y*vy+j.Q₃ y)/6|≤_
  rw [show (j.d x*vx+j.Q₃ x)/6+Ed/Δ^3-3*E*(vy-vx)/Δ^4-(j.d y*vy+j.Q₃ y)/6=
    ((j.d x*vx+j.Q₃ x)/6-(j.d y*vy+j.Q₃ y)/6)+Ed/Δ^3-3*E*(vy-vx)/Δ^4 by ring]
  have e := ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    (add_le_add (add_le_add td ddiv) Ediv4)
  refine e.trans ?_
  have b1 := mul_le_mul_of_nonneg_left mesh (show 0≤K*(A+1) by positivity)
  nlinarith only [b1,mul_nonneg (mul_nonneg K0 A0) H0,mul_nonneg K0 H0]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

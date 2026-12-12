module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusStageDivision
import all RKPilot.GeneralTableau.MatchedCommonHermiteMixedFlow
import all RKPilot.GeneralTableau.MatchedCommonActualHermiteMixedResidual

/-! R34. Full fixed-radius spatial and moving columns of the
literal comparator. These rational derivatives are obtained from
the true flow tangency, including the detuning column on the
closed original rectangle. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit A06 FoldResidual
open scoped ContDiff Topology BigOperators
noncomputable section

def fixedRadiusFlowInput (f : Selection) (w : Wing) (r t x L : ℝ) : FixedRadiusStageInput :=
  (outward w*r*L,t,x,actualFlowExcess f w r L x)

/-- The algebraic columns in the divided stage rate are precisely
the continuous comparator columns established by R31. -/
theorem fixed_radius_flow_input_columns (U : Uniform) (f : Selection) (w : Wing)
    (r t x L : ℝ) :
    let j := innerComparatorColumns U f w r L
    let p := fixedRadiusFlowInput f w r t x L
    fixedRadiusFast p=j.a x ∧ fixedRadiusSlope p=j.p x ∧
    fixedRadiusCurvature p=j.b x ∧ fixedRadiusThird p=j.c x ∧
    A05.graph 0 p.2.2.2 x=j.Y x := by
  let j := innerComparatorColumns U f w r L
  let p := fixedRadiusFlowInput f w r t x L
  have a : fixedRadiusFast p=j.a x := by
    unfold p fixedRadiusFlowInput fixedRadiusFast j innerComparatorColumns actualFlowExcess
    dsimp only
    ring
  have slope : fixedRadiusSlope p=j.p x := by
    unfold fixedRadiusSlope
    rw [a]
    rfl
  have curv : fixedRadiusCurvature p=j.b x := by
    unfold fixedRadiusCurvature
    rw [a,slope]
    rfl
  have third : fixedRadiusThird p=j.c x := by
    unfold fixedRadiusThird
    rw [a,slope,curv]
    rfl
  have y : A05.graph 0 p.2.2.2 x=j.Y x := by
    unfold p fixedRadiusFlowInput A05.graph actualFlowExcess j innerComparatorColumns
    dsimp only
    ring
  exact ⟨a,slope,curv,third,y⟩

/-- One true total derivative of every spatial column needed in
the cubic coefficient, at the same moving inner radius. -/
structure FixedRadiusMovingFlowColumns (U : Uniform) (f : Selection) (w : Wing)
    (r L : ℝ) (u : ℝ→ℝ) (du : ℝ) : Prop where
  height : let I := Icc U.Llo U.Lhi
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>(innerComparatorColumns U f w r l).Y (u l))
      (j.p (u L)*du+j.Q (u L)) I L
  slope : let I := Icc U.Llo U.Lhi
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>(innerComparatorColumns U f w r l).p (u l))
      (j.b (u L)*du+j.Q₁ (u L)) I L
  curvature : let I := Icc U.Llo U.Lhi
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>(innerComparatorColumns U f w r l).b (u l))
      (j.c (u L)*du+j.Q₂ (u L)) I L
  third : let I := Icc U.Llo U.Lhi
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>(innerComparatorColumns U f w r l).c (u l))
      (j.d (u L)*du+j.Q₃ (u L)) I L

set_option maxHeartbeats 2000000 in
theorem actual_fixed_radius_moving_flow_columns {U : Uniform} {f : Selection} {w : Wing}
    {r L du : ℝ} {u : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (geom : ActualFlowComparatorGeometry U f w r)
    (hl : L∈Icc U.Llo U.Lhi) (hu : u L∈Icc 0 (U.δ/r))
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,u l∈Icc 0 (U.δ/r))
    (ud : HasDerivWithinAt u du (Icc U.Llo U.Lhi) L) :
    FixedRadiusMovingFlowColumns U f w r L u du := by
  let I := Icc U.Llo U.Lhi
  let J := fun l=>innerComparatorColumns U f w r l
  let Y := fun l=>(J l).Y (u l)
  let a := fun l=>(J l).a (u l)
  let p := fun l=>(J l).p (u l)
  let b := fun l=>(J l).b (u l)
  let c := fun l=>(J l).c (u l)
  let j := J L
  let x := u L
  let ell := fun l=>outward w*r*l
  let s := outward w*r
  let m := fun l=>2*u l
  let ad := (m L-p L)*du-j.Q x
  let pd := b L*du+j.Q₁ x
  let bd := c L*du+j.Q₂ x
  let cd := j.d x*du+j.Q₃ x
  have mem (z : ℝ) (hz : z∈Icc 0 (U.δ/r)) : r*z∈Icc 0 U.δ := by
    exact ⟨mul_nonneg rp.le hz.1,by have e := (le_div_iff₀ rp).mp hz.2; linarith only [e]⟩
  have Pmem : (r*u L,L)∈comparatorRectangle U := ⟨mem _ hu,hl⟩
  have Pnear : ∀ᶠ l in 𝓝[I] L,(r*u l,l)∈comparatorRectangle U := by
    filter_upwards [near,self_mem_nhdsWithin (s:=I) (a:=L)] with l hl' hL
    exact ⟨mem _ hl',hL⟩
  have Yd0 := actual_inner_comparator_moving_height valid rp geom Pmem Pnear (ud.const_mul r)
  have Yd : HasDerivWithinAt Y (p L*du+j.Q x) I L := by
    dsimp only at Yd0
    rw [show r*u L/r=u L by field_simp [rp.ne'],show r*du/r=du by field_simp [rp.ne']] at Yd0
    exact Yd0
  have an : a L≠0 := ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le
    ((actual_inner_comparator_derivatives valid rp hl geom).physical x hu).2.2.1)
  have ad' : HasDerivWithinAt a ad I L := by
    convert (ud.pow 2).sub Yd using 1
    · rfl
    unfold ad m
    simp
    ring
  have elld : HasDerivWithinAt ell s I L := by
    simpa only [mul_one] using ((hasDerivAt_id' L).const_mul s).hasDerivWithinAt
  have md : HasDerivWithinAt m (2*du) I L := ud.const_mul 2
  obtain ⟨tan,balB,balC,balQ,balQ2⟩ := (actual_inner_comparator_derivatives valid rp hl geom).identities x hu
  change a L*p L=x-ell L at tan
  change a L*b L+(m L-p L)*p L=1 at balB
  change a L*c L+(2-b L)*p L+2*(m L-p L)*b L=0 at balC
  change a L*j.Q₁ x=p L*j.Q x-s at balQ
  change a L*j.Q₂ x=b L*j.Q x+(2*p L-m L)*j.Q₁ x at balQ2
  have balD : a L*j.d x=c L*p L-3*(2-b L)*b L-3*(m L-p L)*c L := by
    change a L*((c L*p L-3*(2-b L)*b L-3*(m L-p L)*c L)/a L)=_
    field_simp [an]
  have balQ3 : a L*j.Q₃ x=c L*j.Q x+(3*b L-2)*j.Q₁ x+(3*p L-2*m L)*j.Q₂ x := by
    change a L*((c L*j.Q x+(3*b L-2)*j.Q₁ x+(3*p L-4*x)*j.Q₂ x)/a L)=_
    field_simp [an]
    unfold m x
    ring
  have pd' : HasDerivWithinAt p pd I L := by
    convert (ud.sub elld).div ad' an using 1
    · rfl
    change pd=((du-s)*a L-(x-ell L)*ad)/(a L)^2
    rw [←tan]
    apply (eq_div_iff (pow_ne_zero 2 an)).mpr
    unfold pd ad
    linear_combination (a L*du)*balB+a L*balQ
  have bd' : HasDerivWithinAt b bd I L := by
    have e := ( ((md.sub pd').mul pd').const_sub 1 ).div ad' an
    convert e using 1
    · rfl
    change bd=((-((2*du-pd)*p L+(m L-p L)*pd))*a L-
      (1-(m L-p L)*p L)*ad)/(a L)^2
    have be : 1-(m L-p L)*p L=a L*b L := by linarith only [balB]
    rw [be]
    apply (eq_div_iff (pow_ne_zero 2 an)).mpr
    unfold bd pd ad
    linear_combination (a L*du)*balC+a L*balQ2
  have cd' : HasDerivWithinAt c cd I L := by
    have e1 := ((bd'.const_sub 2).neg.mul pd')
    have e2 := (((md.sub pd').mul bd').const_mul 2)
    have e := (e1.sub e2).div ad' an
    convert e using 1
    · funext l
      change (-(2-b l)*p l-2*(m l-p l)*b l)/a l=
        (-(2-b l)*p l-2*((m l-p l)*b l))/a l
      congr 1
      ring
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, neg_neg]
    change cd=((bd*p L+ -(2-b L)*pd-2*((2*du-pd)*b L+(m L-p L)*bd))*a L-
      (-(2-b L)*p L-2*((m L-p L)*b L))*ad)/(a L)^2
    have ce : -(2-b L)*p L-2*((m L-p L)*b L)=a L*c L := by linarith only [balC]
    rw [ce]
    apply (eq_div_iff (pow_ne_zero 2 an)).mpr
    unfold cd bd pd ad
    linear_combination (a L*du)*balD+a L*balQ3
  exact ⟨Yd,pd',bd',cd'⟩

/-- Next spatial column of the actual height, and next spatial
column of the true detuning derivative. These are needed only for
fixed-positive-radius fourth Taylor remainder bounds. -/
def fixedRadiusFifth (j : InnerComparatorColumns) (z : ℝ) : ℝ :=
  (j.d z*j.p z+4*j.b z*j.c z-6*(2-j.b z)*j.c z-4*(2*z-j.p z)*j.d z)/j.a z

def fixedRadiusDetuningFourth (j : InnerComparatorColumns) (z : ℝ) : ℝ :=
  (j.d z*j.Q z+4*j.c z*j.Q₁ z+(6*j.b z-6)*j.Q₂ z+(4*j.p z-6*z)*j.Q₃ z)/j.a z

theorem actual_fixed_radius_high_flow_columns {U : Uniform} {f : Selection} {w : Wing}
    {r L z : ℝ} (valid : U.valid) (rp : 0<r)
    (hl : L∈Icc U.Llo U.Lhi) (hz : z∈Icc 0 (U.δ/r))
    (geom : ActualFlowComparatorGeometry U f w r) :
    let j := innerComparatorColumns U f w r L
    let I := Icc 0 (U.δ/r)
    HasDerivWithinAt j.d (fixedRadiusFifth j z) I z ∧
    HasDerivWithinAt j.Q₃ (fixedRadiusDetuningFourth j z) I z := by
  let j := innerComparatorColumns U f w r L
  let I := Icc 0 (U.δ/r)
  let m := fun x : ℝ=>2*x
  let a := j.a z
  let p := j.p z
  let b := j.b z
  let c := j.c z
  let d := j.d z
  let Q := j.Q z
  let Q1 := j.Q₁ z
  let Q2 := j.Q₂ z
  let Q3 := j.Q₃ z
  have D := actual_inner_comparator_derivatives valid rp hl geom
  obtain ⟨yd,pd,bd,cd⟩ := D.spatial z hz
  obtain ⟨qd,q1d,q2d⟩ := D.mixed z hz
  have an : a≠0 := ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (D.physical z hz).2.2.1)
  have md : HasDerivWithinAt m 2 I z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul 2).hasDerivWithinAt
  have ad : HasDerivWithinAt j.a (m z-p) I z := by
    convert (((hasDerivAt_id' z).pow 2).hasDerivWithinAt.sub yd) using 1
    · rfl
    unfold m p j
    norm_num
  have lawD : c*p-3*(2-b)*b-3*(m z-p)*c=a*d := by
    change _=a*((c*p-3*(2-b)*b-3*(m z-p)*c)/a)
    field_simp [an]
  have lawQ : c*Q+(3*b-2)*Q1+(3*p-4*z)*Q2=a*Q3 := by
    change _=a*((c*Q+(3*b-2)*Q1+(3*p-4*z)*Q2)/a)
    field_simp [an]
  have d1 := cd.mul pd
  have d2 := ((bd.const_sub 2).mul bd).const_mul 3
  have d3 := ((md.sub pd).mul cd).const_mul 3
  have hd : HasDerivWithinAt j.d (fixedRadiusFifth j z) I z := by
    convert ((d1.sub d2).sub d3).div ad an using 1
    · funext u
      change (j.c u*j.p u-3*(2-j.b u)*j.b u-3*(m u-j.p u)*j.c u)/j.a u=
        (j.c u*j.p u-3*((2-j.b u)*j.b u)-3*((m u-j.p u)*j.c u))/j.a u
      congr 1
      ring
    simp only [Pi.mul_apply,Pi.sub_apply]
    change (d*p+4*b*c-6*(2-b)*c-4*(m z-p)*d)/a=
      ((d*p+c*b-3*(-c*b+(2-b)*c)-3*((2-b)*c+(m z-p)*d))*a-
        (c*p-3*((2-b)*b)-3*((m z-p)*c))*(m z-p))/a^2
    have law : c*p-3*((2-b)*b)-3*((m z-p)*c)=a*d := by
      linarith only [lawD]
    rw [law]
    apply (eq_div_iff (pow_ne_zero 2 an)).mpr
    field_simp [an]
    ring
  have four : HasDerivWithinAt (fun z : ℝ=>4*z) 4 I z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul 4).hasDerivWithinAt
  have e1 := cd.mul qd
  have e2 := (((bd.const_mul 3).sub_const 2).mul q1d)
  have e3 := (((pd.const_mul 3).sub four).mul q2d)
  have hq : HasDerivWithinAt j.Q₃ (fixedRadiusDetuningFourth j z) I z := by
    convert ((e1.add e2).add e3).div ad an using 1
    · funext u
      rfl
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    change (d*Q+4*c*Q1+(6*b-6)*Q2+(4*p-6*z)*Q3)/a=
      ((d*Q+c*Q1+ (3*c*Q1+(3*b-2)*Q2)+((3*b-4)*Q2+(3*p-4*z)*Q3))*a-
        (c*Q+(3*b-2)*Q1+(3*p-4*z)*Q2)*(m z-p))/a^2
    rw [lawQ]
    field_simp [an]
    unfold m
    ring
  exact ⟨hd,hq⟩

/-- Taylor to cubic order on a contained closed segment, using
one more actual derivative than the R31 quadratic Taylor bound. -/
theorem fixed_radius_closed_third_taylor {f f1 f2 f3 f4 : ℝ→ℝ} {x y B : ℝ}
    (hy : y≤x) (B0 : 0≤B)
    (d1 : ∀ u∈Icc y x, HasDerivWithinAt f (f1 u) (Icc y x) u)
    (d2 : ∀ u∈Icc y x, HasDerivWithinAt f1 (f2 u) (Icc y x) u)
    (d3 : ∀ u∈Icc y x, HasDerivWithinAt f2 (f3 u) (Icc y x) u)
    (d4 : ∀ u∈Icc y x, HasDerivWithinAt f3 (f4 u) (Icc y x) u)
    (bound : ∀ u∈Icc y x, |f4 u|≤B) :
    |f y-f x-f1 x*(y-x)-f2 x*(y-x)^2/2-f3 x*(y-x)^3/6|≤B*|y-x|^4 := by
  let I := Icc y x
  let R := fun u=>f u-f x-f1 x*(u-x)-f2 x*(u-x)^2/2-f3 x*(u-x)^3/6
  let g := fun u=>f1 u-f1 x-f2 x*(u-x)-f3 x*(u-x)^2/2
  have gB (u : ℝ) (hu : u∈I) : |g u|≤B*|y-x|^3 := by
    have sub : Icc u x⊆I := Icc_subset_Icc hu.1 le_rfl
    have e := closed_second_taylor hu.2 B0
      (fun z hz=>(d2 z (sub hz)).mono sub)
      (fun z hz=>(d3 z (sub hz)).mono sub)
      (fun z hz=>(d4 z (sub hz)).mono sub)
      (fun z hz=>bound z (sub hz))
    have d : |u-x|≤|y-x| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2),abs_of_nonpos (sub_nonpos.mpr hy)]
      linarith only [hu.1]
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) d 3) B0)
  have rD (u : ℝ) (hu : u∈I) : HasDerivWithinAt R (g u) I u := by
    let lin := ((hasDerivAt_id' u).sub_const x).hasDerivWithinAt (s:=I)
    have e1 := (d1 u hu).sub_const (f x) |>.sub (lin.const_mul (f1 x))
    have e2 := ((lin.pow 2).const_mul (f2 x)).div_const 2
    have e3 := ((lin.pow 3).const_mul (f3 x)).div_const 6
    convert ((e1.sub e2).sub e3) using 1
    unfold g
    norm_num
    ring
  have eq : R x=0 := by unfold R; ring
  have e := (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le rD
    (fun u hu=>by simpa only [Real.norm_eq_abs] using gB u hu) ⟨hy,le_rfl⟩ ⟨le_rfl,hy⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,eq,sub_zero] at e
  exact e.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

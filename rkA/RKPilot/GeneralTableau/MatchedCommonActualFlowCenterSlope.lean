module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusSplitResponse
import all RKPilot.GeneralTableau.FlowResponseLocalization

/-! R39. The continuous transverse slope on the actual selected
canonical comparator, not a separately selected root. Keep the
finite terminal column and use its Gaussian estimate only for
uniform small-radius transversality. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Exact finite continuous detuning-column response on the original
bridge, including the original far endpoint. -/
theorem actual_flow_parameter_response {U : Uniform} {f : Selection} {w : Wing} {r L Z : ℝ}
    (valid : U.valid) (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r) (hz : Z∈Icc 0 (U.δ/r)) :
    let j := innerComparatorColumns U f w r L
    j.Q 0=fixedRadiusNormalKernel U f w r (Z,L)*j.Q Z+
      outward w*r*(∫ z in (0:ℝ)..Z,fixedRadiusNormalKernel U f w r (z,L)/j.a z) := by
  let j := innerComparatorColumns U f w r L
  let I := Icc 0 (U.δ/r)
  let m := fun z=>fixedRadiusNormalRate U f w r (z,L)
  let b := fun z=> -(outward w*r)/j.a z
  let G := fun z=>fixedRadiusNormalKernel U f w r (z,L)
  have der := actual_inner_comparator_derivatives valid rp hl geom
  have ac : ContinuousOn j.a I := by
    change ContinuousOn (fun z=>z^2-j.Y z) I
    exact (continuousOn_id.pow 2).sub (fun z h=> (der.spatial z h).1.continuousWithinAt)
  have ap (z : ℝ) (h : z∈I) : 0<j.a z := (by norm_num : (0:ℝ)<1/16).trans_le (der.physical z h).2.2.1
  have pc : ContinuousOn j.p I := fun z h=>(der.spatial z h).2.1.continuousWithinAt
  have qc : ContinuousOn j.Q I := fun z h=>(der.mixed z h).1.continuousWithinAt
  have mc : ContinuousOn m I := pc.div ac (fun z h=>(ap z h).ne')
  have bc : ContinuousOn b I := continuousOn_const.div ac (fun z h=>(ap z h).ne')
  have qd (z : ℝ) (h : z∈I) : HasDerivWithinAt j.Q (m z*j.Q z+b z) I z := by
    apply ((der.mixed z h).1).congr_deriv
    change (j.p z*j.Q z-outward w*r)/j.a z=j.p z/j.a z*j.Q z+ (-(outward w*r))/j.a z
    field_simp [(ap z h).ne']
    ring
  have eq := inward_response (div_nonneg valid.1.le rp.le) mc bc qc qd hz
  change j.Q 0=G Z*j.Q Z-∫ z in (0:ℝ)..Z,G z*b z at eq
  have fx : (fun z=>G z*b z)=(fun z=> -(outward w*r)*(G z/j.a z)) := by
    funext z
    unfold b
    ring
  rw [fx,intervalIntegral.integral_const_mul] at eq
  change _=G Z*j.Q Z+_
  linarith only [eq]

/-- Pointwise upper and lower rates of the same physical kernel,
using the actual positive speed and full signed detuning. -/
theorem actual_flow_normal_rate_bounds {U : Uniform} {f : Selection} {w : Wing} {r L z : ℝ}
    (valid : U.valid) (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r) (hz : z∈Icc 0 (U.δ/r)) :
    z/72-256*detuningWidth U*r≤fixedRadiusNormalRate U f w r (z,L) ∧
    fixedRadiusNormalRate U f w r (z,L)≤256*(z+r*detuningWidth U) := by
  let j := innerComparatorColumns U f w r L
  let a := j.a z
  let e := outward w*r*L
  let W := detuningWidth U
  have bounds := (actual_inner_comparator_derivatives valid rp hl geom).physical z hz |>.2.2
  have alo : 1/16≤a := bounds.1
  have ahi : a≤3 := bounds.2
  have ap : 0<a := (by norm_num : (0:ℝ)<1/16).trans_le alo
  have a2lo : 1/256≤a^2 := by nlinarith only [sq_nonneg (a-1/16),mul_nonneg (sub_nonneg.mpr alo) (by norm_num : (0:ℝ)≤1/8)]
  have a2hi : a^2≤9 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ahi) (by positivity : 0≤3+a)]
  have w0 := detuningWidth_nonneg U
  have eb : |e|≤r*W := by
    unfold e W
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left (detuning_le_width hl) rp.le
  have zlo : z/9≤z/a^2 := div_le_div_of_nonneg_left hz.1 (sq_pos_of_pos ap) a2hi
  have zhi : z/a^2≤256*z := by
    apply (div_le_iff₀ (sq_pos_of_pos ap)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left a2lo (mul_nonneg (by norm_num : (0:ℝ)≤256) hz.1)]
  have elo : -(256*(r*W))≤e/a^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ap)).mpr
    nlinarith only [(abs_le.mp eb).1,mul_le_mul_of_nonneg_left a2lo (show 0≤256*(r*W) by positivity)]
  have ehi : e/a^2≤256*(r*W) := by
    apply (div_le_iff₀ (sq_pos_of_pos ap)).mpr
    nlinarith only [(abs_le.mp eb).2,mul_le_mul_of_nonneg_left a2lo (show 0≤256*(r*W) by positivity)]
  change z/72-256*W*r≤(z-e)/a/a ∧ (z-e)/a/a≤256*(z+r*W)
  rw [div_div,←pow_two,sub_div]
  exact ⟨by linarith only [zlo,ehi,hz.1],by linarith only [zhi,elo]⟩

def actualFlowCenterLower (U : Uniform) : ℝ :=
  Real.exp (-256*(1+detuningWidth U))/3

def actualFlowColumnTailBudget (U : Uniform) (Kflow : ℝ) : ℝ :=
  Kflow*Real.exp (256*detuningWidth U*U.δ)*144/U.δ^2

set_option maxHeartbeats 3500000 in
/-- The column of each actual signed continuous wing is positive
in its outward sign, uniformly over the detuning interval for
all sufficiently small positive r. No root hypothesis is used. -/
theorem actual_flow_center_signed_detuning_lower {U : Uniform} {Kflow : ℝ}
    (valid : U.valid) (Kf0 : 0≤Kflow) :
    ∃ R>0, R≤1 ∧ ∀ r∈Ioc 0 R, ∀ (f : Selection) (w : Wing),
      ActualFlowComparatorGeometry U f w r →
      (∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) →
      ∀ L∈Icc U.Llo U.Lhi,
        HasDerivWithinAt (f.u w 0) (comparatorFlowDetuning U f w (0,L)) (Icc U.Llo U.Lhi) L ∧
        (actualFlowCenterLower U/2)*r^3≤outward w*comparatorFlowDetuning U f w (0,L) := by
  let k := actualFlowCenterLower U
  let Ct := actualFlowColumnTailBudget U Kflow
  let R := min 1 (min U.δ (k/(2*(Ct+1))))
  have kp : 0<k := by unfold k actualFlowCenterLower; positivity
  have Ct0 : 0≤Ct := by unfold Ct actualFlowColumnTailBudget; positivity
  have Rp : 0<R := lt_min zero_lt_one (lt_min valid.1 (div_pos kp (by positivity)))
  refine ⟨R,Rp,min_le_left ..,?_⟩
  intro r hr f w geom param L hl
  let Z := U.δ/r
  let I := Icc 0 Z
  let j := innerComparatorColumns U f w r L
  let m := fun z=>fixedRadiusNormalRate U f w r (z,L)
  let G := fun z=>fixedRadiusNormalKernel U f w r (z,L)
  let W := detuningWidth U
  let s := outward w
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans (min_le_left ..)
  have rδ : r≤U.δ := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have Z1 : 1≤Z := by unfold Z; rw [le_div_iff₀ rp,one_mul]; exact rδ
  have Z0 : 0≤Z := by linarith only [Z1]
  have Zmem : Z∈I := ⟨Z0,le_rfl⟩
  have D := actual_inner_comparator_derivatives valid rp hl geom
  have ac : ContinuousOn j.a I := by
    change ContinuousOn (fun z=>z^2-j.Y z) I
    exact (continuousOn_id.pow 2).sub (fun z h=>(D.spatial z h).1.continuousWithinAt)
  have ap (z : ℝ) (hz : z∈I) : 0<j.a z := (by norm_num : (0:ℝ)<1/16).trans_le (D.physical z hz).2.2.1
  have mc : ContinuousOn m I :=
    (show ContinuousOn j.p I from fun z h=>(D.spatial z h).2.1.continuousWithinAt).div ac (fun z h=>(ap z h).ne')
  have Gc : ContinuousOn G I := by
    have ai : IntegrableOn m (uIcc 0 Z) := by rw [uIcc_of_le Z0]; exact mc.integrableOn_compact isCompact_Icc
    have e := intervalIntegral.continuousOn_primitive_interval ai
    rw [uIcc_of_le Z0] at e
    exact Real.continuous_exp.comp_continuousOn e.neg
  have Gp (z : ℝ) : 0<G z := by unfold G fixedRadiusNormalKernel; exact responseKernel_positive _ _
  have w0 := detuningWidth_nonneg U
  have Glower (z : ℝ) (hz : z∈Icc 0 1) : Real.exp (-256*(1+W))≤G z := by
    have sub : Icc 0 z⊆I := Icc_subset_Icc le_rfl (hz.2.trans Z1)
    have mi : IntervalIntegrable m volume 0 z := (mc.mono sub).intervalIntegrable_of_Icc hz.1
    have up (t : ℝ) (ht : t∈Icc 0 z) : m t≤256*(1+W) := by
      have a := (actual_flow_normal_rate_bounds valid rp hl geom (sub ht)).2
      exact a.trans (by nlinarith only [ht.2,hz.2,mul_le_mul_of_nonneg_right r1 w0])
    have b := intervalIntegral.integral_mono_on hz.1 mi (intervalIntegrable_const (c:=256*(1+W))) up
    rw [intervalIntegral.integral_const] at b
    simp only [sub_zero,smul_eq_mul] at b
    change Real.exp (-256*(1+W))≤Real.exp (-(∫ t in (0:ℝ)..z,m t))
    apply Real.exp_le_exp.mpr
    linarith only [b,mul_le_mul_of_nonneg_right hz.2 (show 0≤256*(1+W) by positivity)]
  have Gupper : G Z≤Real.exp (256*W*U.δ)*Real.exp (-Z^2/144) := by
    have c := gaussian_integrated_rate (δ:=2*U.δ) (C:=256*W) rp (by positivity) Z0
      (by unfold Z; rw [show 2*U.δ/(2*r)=U.δ/r by ring]) mc
      (fun z hz=>(actual_flow_normal_rate_bounds valid rp hl geom hz).1)
    exact c.trans_eq (by congr 1; congr 1; ring)
  let F := fun z=>G z/j.a z
  have Fc : ContinuousOn F I := Gc.div ac (fun z hz=>(ap z hz).ne')
  have Fpos (z : ℝ) (hz : z∈I) : 0≤F z := div_nonneg (Gp z).le (ap z hz).le
  have Flower (z : ℝ) (hz : z∈Icc 0 1) : k≤F z := by
    have h : z∈I := ⟨hz.1,hz.2.trans Z1⟩
    apply (le_div_iff₀ (ap z h)).mpr
    have a := mul_le_mul_of_nonneg_left (D.physical z h).2.2.2 kp.le
    change k*j.a z≤G z
    exact a.trans (by unfold k actualFlowCenterLower; linarith only [Glower z hz])
  have inn : IntervalIntegrable F volume 0 1 := (Fc.mono (Icc_subset_Icc le_rfl Z1)).intervalIntegrable_of_Icc (by norm_num)
  have int1 := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (intervalIntegrable_const (c:=k)) inn Flower
  rw [intervalIntegral.integral_const] at int1
  simp only [sub_zero,one_smul] at int1
  have out : IntervalIntegrable F volume 1 Z := (Fc.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc Z1
  have pos : 0≤∫ z in (1:ℝ)..Z,F z := intervalIntegral.integral_nonneg Z1 (fun z (hz : z∈Icc 1 Z)=>Fpos z ⟨(by norm_num : (0:ℝ)≤1).trans hz.1,hz.2⟩)
  have intB : k≤∫ z in (0:ℝ)..Z,F z := by
    rw [←intervalIntegral.integral_add_adjacent_intervals inn out]
    linarith only [int1,pos]
  have Qb : |j.Q Z|≤Kflow*r := by
    change |comparatorFlowDetuning U f w (r*Z,L)/r^2|≤Kflow*r
    have room : (r*Z,L)∈comparatorRectangle U := by
      rw [show r*Z=U.δ by unfold Z; field_simp [rp.ne']]
      exact ⟨⟨valid.1.le,le_rfl⟩,hl⟩
    rw [abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)]
    exact (param _ room).trans_eq (by ring)
  have tail : Real.exp (-Z^2/144)≤144/Z^2 := by
    rw [show -Z^2/144= -(Z^2/144) by ring,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith only [Real.add_one_le_exp (Z^2/144)]
  have shield : G Z*|j.Q Z|≤Ct*r^3 := by
    calc
      _≤(Real.exp (256*W*U.δ)*Real.exp (-Z^2/144))*(Kflow*r) :=
        mul_le_mul Gupper Qb (abs_nonneg _) (by positivity)
      _≤(Real.exp (256*W*U.δ)*(144/Z^2))*(Kflow*r) := by gcongr
      _=_ := by unfold Ct actualFlowColumnTailBudget Z W; field_simp [rp.ne',valid.1.ne']
  have small : Ct*r^2≤k/2 := by
    have e := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
    have a := (le_div_iff₀ (show 0<2*(Ct+1) by positivity)).mp e
    nlinarith only [a,mul_le_mul_of_nonneg_left r1 (mul_nonneg Ct0 rp.le),rp.le]
  have eq := actual_flow_parameter_response valid rp hl geom Zmem
  have ss : s*s=1 := by cases w <;> norm_num [s,outward]
  have sa : |s|=1 := outward_abs w
  have response : s*j.Q 0=s*(G Z*j.Q Z)+r*(∫ z in (0:ℝ)..Z,F z) := by
    change j.Q 0=G Z*j.Q Z+s*r*(∫ z in (0:ℝ)..Z,F z) at eq
    rw [eq]
    linear_combination (r*(∫ z in (0:ℝ)..Z,F z))*ss
  have low : -(Ct*r^3)≤s*(G Z*j.Q Z) := by
    have e := neg_abs_le (s*(G Z*j.Q Z))
    rw [abs_mul,sa,one_mul,abs_mul,abs_of_pos (Gp Z)] at e
    linarith only [shield,e]
  have signed : (k/2)*r≤s*j.Q 0 := by
    nlinarith only [response,low,mul_le_mul_of_nonneg_left intB rp.le,mul_le_mul_of_nonneg_right small rp.le]
  have qeq : j.Q 0=comparatorFlowDetuning U f w (0,L)/r^2 := by unfold j innerComparatorColumns; simp
  rw [qeq] at signed
  have p := mul_le_mul_of_nonneg_right signed (sq_nonneg r)
  rw [show s*(comparatorFlowDetuning U f w (0,L)/r^2)*r^2=s*comparatorFlowDetuning U f w (0,L) by field_simp [rp.ne']] at p
  refine ⟨?_,?_⟩
  · simpa only [orientedFlowHeight,mul_zero] using geom.detuning (0,L) ⟨⟨le_rfl,valid.1.le⟩,hl⟩
  · nlinarith only [p]


/-- The physical flow split at lambda=r²L has an order-r³
detuning slope on the actual pair, uniformly before either root
or numerical selection is chosen. -/
theorem actual_flow_split_detuning_lower {U : Uniform} {Kflow : ℝ}
    (valid : U.valid) (Kf0 : 0≤Kflow) :
    ∃ R>0,R≤1 ∧ ∀ r∈Ioc 0 R, ∀ f : Selection,
      (∀ w,ActualFlowComparatorGeometry U f w r) →
      (∀ w p,p∈comparatorRectangle U → |comparatorFlowDetuning U f w p|≤Kflow*r^3) →
      ∀ L∈Icc U.Llo U.Lhi,
        HasDerivWithinAt (detuningSplit f r) (derivWithin (detuningSplit f r) (Icc U.Llo U.Lhi) L)
          (Icc U.Llo U.Lhi) L ∧
        actualFlowCenterLower U*r^3≤derivWithin (detuningSplit f r) (Icc U.Llo U.Lhi) L := by
  obtain ⟨R,Rp,R1,slope⟩ := actual_flow_center_signed_detuning_lower valid Kf0
  refine ⟨R,Rp,R1,?_⟩
  intro r hr f geom param L hl
  have a := slope r hr f .attracting (geom _) (param _) L hl
  have b := slope r hr f .repelling (geom _) (param _) L hl
  let D := comparatorFlowDetuning U f .repelling (0,L)-comparatorFlowDetuning U f .attracting (0,L)
  have der : HasDerivWithinAt (detuningSplit f r) D (Icc U.Llo U.Lhi) L := by
    rw [show detuningSplit f r=(fun l=>f.u .repelling 0 l-f.u .attracting 0 l) from funext (detuningSplit_read hr.1 f)]
    exact b.1.sub a.1
  have eq := der.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
  refine ⟨eq.symm ▸ der,?_⟩
  rw [eq]
  dsimp [D]
  have lo := a.2
  have hi := b.2
  norm_num [outward] at lo hi
  linarith only [lo,hi]

/-- The actual canonical split at zero detuning, including its
finite exterior error. Only for choosing a root window do we
also give its uniform polynomial upper bound. -/
theorem actual_canonical_flow_split_zero {U : Uniform} {f : Selection} {r : ℝ}
    (valid : U.valid) (rp : 0<r) (zero : (0:ℝ)∈Icc U.Llo U.Lhi)
    (geom : ∀ w,ActualFlowComparatorGeometry U f w r) :
    |detuningSplit f r 0|≤5*r^2*Real.exp (-(U.δ/r)^2/3) ∧
    |detuningSplit f r 0|≤(15/U.δ^2)*r^4 := by
  let Z := U.δ/r
  let k := Real.exp (-Z^2/3)
  have Zp : 0<Z := div_pos valid.1 rp
  have v (w : Wing) : |f.u w 0 0+r^2/2|≤(5/2)*r^2*k := by
    have e : |f.u w 0 0/r^2+1/2|≤(5/2)*k := by
      simpa [actualFlowExcess,orientedFlowHeight,k,Z] using
        actual_excess_finite_envelope rp zero (geom w) (z:=0) ⟨le_rfl,Zp.le⟩
    have eq : (f.u w 0 0/r^2+1/2)*r^2=f.u w 0 0+r^2/2 := by field_simp [rp.ne']
    calc
      _=|(f.u w 0 0/r^2+1/2)*r^2| := by rw [eq]
      _=|f.u w 0 0/r^2+1/2| *r^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      _≤((5/2)*k)*r^2 := mul_le_mul_of_nonneg_right e (sq_nonneg r)
      _=_ := by ring
  have b : |detuningSplit f r 0|≤5*r^2*k := by
    rw [detuningSplit_read rp,show f.u .repelling 0 0-f.u .attracting 0 0=
      (f.u .repelling 0 0+r^2/2)-(f.u .attracting 0 0+r^2/2) by ring]
    exact (abs_sub ..).trans (by linarith only [v .repelling,v .attracting])
  have tail : k≤3/Z^2 := by
    unfold k
    rw [show -Z^2/3= -(Z^2/3) by ring,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos Zp)]
    nlinarith only [Real.add_one_le_exp (Z^2/3)]
  exact ⟨b,b.trans ((mul_le_mul_of_nonneg_left tail (by positivity : 0≤5*r^2)).trans_eq
    (by unfold Z; field_simp [rp.ne',valid.1.ne']; norm_num))⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

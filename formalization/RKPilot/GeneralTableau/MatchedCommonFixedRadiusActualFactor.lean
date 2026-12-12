module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusThirdChord
public import RKPilot.GeneralTableau.MatchedCommonActualHermiteStageReadback

/-! R34. Exact factored cubic on the literal continued RK
common-target cell, including its whole within-detuning germ.
The step-independent coefficient is evaluated on the same
unshifted continuous reference at the numerical target. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual NumericRoot.Sharp
open scoped ContDiff Topology BigOperators
noncomputable section

structure FixedRadiusActualRoom (U : Uniform) (f : Selection) (w : Wing) (r h L x y : ℝ) : Prop where
  source : x∈Icc 0 (U.δ/r)
  target : y∈Icc 0 x
  strict : y-x≠0
  mesh : |y-x|≤5*(h*r)
  sourceExcess : |actualFlowExcess f w r L x|≤1/8
  targetExcess : |actualFlowExcess f w r L y|≤1/8

theorem actual_fixed_radius_comparator_room {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B Cx Cl L u : ℝ}
    (valid : U.valid) (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (mem : (u,L)∈comparatorTargetRectangle U) :
    FixedRadiusActualRoom U f w r h L (shiftedFlowSource (ρ:=ρ) T U f w d r h (u,L)/r) (u/r) := by
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (u,L)
  let x := ξ/r
  let y := u/r
  have rp := faces.radius.1
  have spec := inverse.source (u,L) mem
  change ξ∈Ioo 0 U.δ ∧ shiftedFlowBase (ρ:=ρ) T f w d r h (ξ,L)=u ∧
    ξ-u∈Icc (h*r^2/64) (5*(h*r^2)) ∧ _ at spec
  have hx : x∈Icc 0 (U.δ/r) :=
    ⟨div_nonneg spec.1.1.le rp.le,div_le_div_of_nonneg_right spec.1.2.le rp.le⟩
  have ut : u<ξ := by linarith only [spec.2.2.1.1,mul_pos faces.step.1 (sq_pos_of_pos rp)]
  have yx : y<x := div_lt_div_of_pos_right ut rp
  have hy : y∈Icc 0 x := ⟨div_nonneg mem.1.1 rp.le,yx.le⟩
  have buf : x≤15*(U.δ/r)/16 := by
    unfold x
    apply (div_le_iff₀ rp).mpr
    rw [show 15*(U.δ/r)/16*r=15*U.δ/16 by field_simp [rp.ne']]
    linarith only [spec.2.2.1.2,mem.1.2,faces.launch]
  have gap : |y-x|≤5*(h*r) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
    change -(u/r-ξ/r)≤_
    rw [←sub_div,←neg_div,neg_sub,div_le_iff₀ rp]
    nlinarith only [spec.2.2.1.2]
  have bound (z : ℝ) (z0 : 0≤z) (zB : z≤15*(U.δ/r)/16) :
      |actualFlowExcess f w r L z|≤1/8 := by
    have e := actual_excess_buffer_bound valid rp mem.2 geom z0 zB
    have b := mul_le_mul_of_nonneg_left (show r^2+r*|L|≤r^2+r*detuningWidth U by
      linarith only [mul_le_mul_of_nonneg_left (detuning_le_width mem.2) rp.le])
      (actual_excess_budget_pos valid).le
    linarith only [e,b,faces.envelope,abs_nonneg (outward w*r*L)]
  exact ⟨hx,hy,ne_of_lt (sub_neg.mpr yx),gap,bound x hx.1 buf,bound y hy.1 (hy.2.trans buf)⟩

/-- Including zero step and either sign, this compact fixed-radius
box stays on the actual analytic selected-stage branch. Its last
coordinate is the third Taylor chord, not an ambient height. -/
def fixedRadiusRateBox (U : Uniform) (r h0 K : ℝ) : Set (FixedRadiusStageInput×ℝ) :=
  (Icc (-(r*detuningWidth U)) (r*detuningWidth U) ×ˢ
    (Icc (-(h0*r)) (h0*r) ×ˢ (Icc 0 (U.δ/r) ×ˢ Icc (-(1/8)) (1/8)))) ×ˢ Icc (-K) K

theorem fixed_radius_rate_box_regular {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {d r h0 B K : ℝ} (B1 : 1≤B) (ord : orderTwo T)
    (faces : HermiteMixedFaces T U d r h0 B) (q : FixedRadiusStageInput×ℝ)
    (mem : q∈fixedRadiusRateBox U r h0 K) :
    fixedRadiusStageDomain (oriented T w) B q.1 ∧ fixedRadiusFast q.1≠0 := by
  let p := q.1
  have rp := faces.radius.1
  have hp := faces.step.1
  have B0 := zero_le_one.trans B1
  have time : |p.2.1|≤h0*r := abs_le.mpr mem.1.2.1
  have z0 : 0≤p.2.2.1 := mem.1.2.2.1.1
  have zB : p.2.2.1≤U.δ/r := mem.1.2.2.1.2
  have vB : |p.2.2.2|≤1/8 := abs_le.mpr mem.1.2.2.2
  have ell : |p.1|<1 := (abs_le.mpr mem.1.1).trans_lt faces.parameter
  have shifted : |p.2.2.2+shift (oriented T w)*p.2.1^2|<1/4 := by
    rw [hermite_oriented_shift ord w]
    have t2 : p.2.1^2≤(h0*r)^2 := by
      rw [←sq_abs p.2.1]
      exact pow_le_pow_left₀ (abs_nonneg _) time 2
    have e := abs_add_le p.2.2.2 (heightShift T*p.2.1^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg p.2.1)] at e
    linarith only [e,vB,faces.shift,mul_le_mul_of_nonneg_left t2 (abs_nonneg (heightShift T))]
  have sm : size B p.2.1 (2*p.2.2.1+0)<1/16 := by
    unfold size
    rw [add_zero,abs_of_nonneg (by positivity : 0≤2*p.2.2.1)]
    have bq : B≤B^2 := by nlinarith only [mul_le_mul_of_nonneg_right B1 B0]
    have zp := (le_div_iff₀ rp).mp zB
    calc
      _≤(h0*r)*B^2*(1+2*(U.δ/r)) := by gcongr
      _=h0*B^2*(r+2*U.δ) := by field_simp [rp.ne']
      _≤1/32 := faces.stage
      _<_ := by norm_num
  have an : fixedRadiusFast p≠0 := by unfold fixedRadiusFast; linarith only [(abs_le.mp vB).2]
  exact ⟨⟨ell,sm,shifted⟩,an⟩

def fixedRadiusAlignedInput {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (target : ℝ→ℝ) (l : ℝ) : FixedRadiusStageInput×ℝ :=
  let x := shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)/r
  let y := target l/r
  (fixedRadiusFlowInput f w r (-(h*r)) x l,fixedRadiusThirdChord (innerComparatorColumns U f w r l) x y)

def fixedRadiusLimitInput (U : Uniform) (f : Selection) (w : Wing) (r z L : ℝ) : FixedRadiusStageInput×ℝ :=
  (fixedRadiusFlowInput f w r 0 z L,(innerComparatorColumns U f w r L).c z/6)

/-- Full signed zero-step coefficient, not the leading small-r
Hermite approximation. No h-dependent correction of the comparator. -/
def fixedRadiusActualCoefficient {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (r z L : ℝ) : ℝ :=
  outward w*fixedRadiusResidualRate (oriented T w) (fixedRadiusLimitInput U f w r z L)

theorem fixed_radius_actual_coefficient_formula {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (r z L : ℝ) :
    fixedRadiusActualCoefficient T U f w r z L=
      outward w*fixedRadiusCubic (oriented T w) (fixedRadiusFlowInput f w r 0 z L) := by
  unfold fixedRadiusActualCoefficient fixedRadiusLimitInput fixedRadiusCubic
  rw [(fixed_radius_flow_input_columns U f w r 0 z L).2.2.2.1]
  rfl

/-- The full actual cubic division, once the exact base output is
the given inward target. Both tangency cancellations here come from
the same real flow, not a graph equation imposed on the RK step. -/
theorem fixed_radius_real_flow_factor {n : ℕ} {T : Table n} {U : Uniform} {f : Selection} {w : Wing}
    {r L t x y B : ℝ} (valid : U.valid) (rp : 0<r)
    (ord : orderTwo (oriented T w)) (B0 : 0≤B) (rows : RowBound (oriented T w).1 B)
    (hl : L∈Icc U.Llo U.Lhi) (hx : x∈Icc 0 (U.δ/r)) (ne : y-x≠0)
    (geom : ActualFlowComparatorGeometry U f w r)
    (dom : fixedRadiusStageDomain (oriented T w) B (fixedRadiusFlowInput f w r t x L))
    (base : (fixedRadiusOutput (oriented T w) (fixedRadiusFlowInput f w r t x L)).1=y) :
    let p := fixedRadiusFlowInput f w r t x L
    let j := innerComparatorColumns U f w r L
    (fixedRadiusOutput (oriented T w) p).2-j.Y y-shift (oriented T w)*t^2=
      t^3*fixedRadiusResidualRate (oriented T w) (p,fixedRadiusThirdChord j x y) := by
  let p := fixedRadiusFlowInput f w r t x L
  let j := innerComparatorColumns U f w r L
  obtain ⟨a,ps,b,_,Y⟩ := fixed_radius_flow_input_columns U f w r t x L
  obtain ⟨tan,balB,_,_,_⟩ := (actual_inner_comparator_derivatives valid rp hl geom).identities x hx
  change j.a x*j.p x=x-p.1 at tan
  have d : fixedRadiusAccel p=j.a x*(2*x-j.p x) := by
    rw [←a,←ps]
    change p.1-2*x*p.2.2.2=(1/2-p.2.2.2)*(2*x-fixedRadiusSlope p)
    have e : (1/2-p.2.2.2)*fixedRadiusSlope p=x-p.1 := by rw [←show fixedRadiusFast p=1/2-p.2.2.2 from rfl,a,ps]; exact tan
    linear_combination e
  have curv : fixedRadiusFast p=fixedRadiusSlope p*fixedRadiusAccel p+
      fixedRadiusCurvature p*(fixedRadiusFast p)^2 := by
    rw [a,ps,b,d]
    linear_combination -(j.a x)*balB
  have chord := fixed_radius_third_chord_identity j ne
  exact fixed_radius_residual_factor ord B0 rows dom Y.symm base.symm
    (by rw [a,ps]; exact tan) curv (by rw [ps,b]; exact chord)

set_option maxHeartbeats 2000000 in
theorem actual_fixed_radius_residual_factor_germ {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound (oriented T w).1 B)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let R := actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target
    let F := fun l=>fixedRadiusResidualRate (oriented T w)
      (fixedRadiusAlignedInput (ρ:=ρ) T U f w d r h target l)
    R=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun l=>-(h*r)^3*F l := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let H := h*r
  let TT := oriented T w
  let I := Icc U.Llo U.Lhi
  let R := actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target
  have rp := faces.radius.1
  have Hp := mul_pos faces.step.1 rp
  have ord' : orderTwo TT := by cases w <;> first | exact ord | exact (Cubic.inverse_coordinates ord).1
  have g := actual_hermite_step_germ valid region B1 ord rows faces geom cells inverse edge
  filter_upwards [edge.targetGerm,g.baseGerm,g.residualGerm] with l hl b v
  let A := fixedRadiusAlignedInput (ρ:=ρ) T U f w d r h target l
  let x := m.x l
  let y := m.y l
  let j := innerComparatorColumns U f w r l
  have room : FixedRadiusActualRoom U f w r h l x y := actual_fixed_radius_comparator_room valid faces geom inverse hl
  have mem : A∈fixedRadiusRateBox U r h (|A.2|+1) := by
    refine ⟨⟨abs_le.mp ?_,⟨?_,room.source,abs_le.mp room.sourceExcess⟩⟩,abs_le.mp (by linarith only [abs_nonneg A.2])⟩
    · change |outward w*r*l|≤r*detuningWidth U
      rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
      exact mul_le_mul_of_nonneg_left (detuning_le_width hl.2) rp.le
    · change -H∈Icc (-H) H
      exact ⟨le_rfl,by linarith only [Hp]⟩
  have dom := (fixed_radius_rate_box_regular (w:=w) B1 ord faces A mem).1
  have base : (fixedRadiusOutput TT A.1).1=y := b
  have div := fixed_radius_real_flow_factor valid rp ord' (zero_le_one.trans B1) rows hl.2 room.source room.strict geom dom base
  have read : actualHermiteTargetHeight T f w r h target l=j.Y y+shift TT*(-H)^2 := by
    unfold actualHermiteTargetHeight j innerComparatorColumns
    dsimp only
    change orientedFlowHeight f w (target l,l)/r^2+heightShift T*H^2=
      orientedFlowHeight f w (r*(target l/r),l)/r^2+shift TT*(-H)^2
    rw [show r*(target l/r)=target l by field_simp [rp.ne'],hermite_oriented_shift ord w,neg_sq]
  change R l=-(H^3)*fixedRadiusResidualRate TT A
  change R l=(fixedRadiusOutput TT A.1).2-actualHermiteTargetHeight T f w r h target l at v
  rw [v,read]
  rw [←sub_sub]
  exact div.trans (by change (-H)^3*fixedRadiusResidualRate TT A=-(H^3)*fixedRadiusResidualRate TT A; ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.MatchedCommonRetainedHermiteMixedResidual
import all RKPilot.GeneralTableau.MatchedCommonComparatorSlopeDetuning
import all RKPilot.GeneralTableau.MatchedCommonActualHermiteMixedResidual

/-! R32. The actual moving inverse-source input to the R31
mixed stage theorem, in the original signed inner coordinates.
The velocity envelope is O(r(1+x)^2), with no h/r restriction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Named slots for the literal moving inner input. The actual
constructor below is definitional, not an independent selection. -/
structure HermiteInputMotion where
  x : ℝ→ℝ
  y : ℝ→ℝ
  g : ℝ→ℝ
  ell : ℝ→ℝ
  vx : ℝ
  vy : ℝ
  vg : ℝ
  vl : ℝ

/-- The numerator and denominator are exactly those in the R27
inverse-source derivative formula. -/
def alignedPhysicalSourceVelocity {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h L : ℝ) (target : ℝ→ℝ) : ℝ :=
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h)
    (comparatorRectangle U) (ξ,L)
  (deriv target L-A (0,1))/A (1,0)

def actualHermiteInputMotion {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h L : ℝ) (target : ℝ→ℝ) : HermiteInputMotion :=
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let x := fun l=>ξ l/r
  let y := fun l=>target l/r
  let g := fun l=>actualFlowExcess f w r l (x l)
  let ell := fun l=>outward w*r*l
  let vx := alignedPhysicalSourceVelocity (ρ:=ρ) T U f w d r h L target/r
  let vy := deriv target L/r
  let j := innerComparatorColumns U f w r L
  ⟨x,y,g,ell,vx,vy,(j.p (x L)-2*x L)*vx+j.Q (x L),outward w*r⟩

def hermiteMotionConstant (U : Uniform) (B Kflow Cl Kmesh : ℝ) : ℝ :=
  B+mixedFlowColumnBudget U Kflow+(1+2*Kmesh+2*Cl)

def hermiteRadiusWeight (m : HermiteInputMotion) (L : ℝ) : ℝ := 1+2*m.x L

def hermiteMotionWeight (U : Uniform) (B Kflow Cl Kmesh : ℝ)
    (m : HermiteInputMotion) (L : ℝ) : ℝ :=
  hermiteMotionConstant U B Kflow Cl Kmesh*hermiteRadiusWeight m L

def hermiteInputVelocityBudget (U : Uniform) (B Kflow Cl Kmesh r : ℝ)
    (m : HermiteInputMotion) (L : ℝ) : ℝ :=
  4*(hermiteMotionWeight U B Kflow Cl Kmesh m L)^2*r

/-- Room and exact scale of the two distinct actual source/target
coordinates, on the original retained edge. -/
structure HermiteInputRoom (U : Uniform) (r h L : ℝ) (m : HermiteInputMotion) : Prop where
  source : m.x L∈Icc 0 (U.δ/r)
  target : m.y L∈Icc 0 (m.x L)
  buffer : m.x L≤15*(U.δ/r)/16
  mesh : |m.y L-m.x L|≤5*(h*r)

theorem actual_hermite_input_room {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B Cx Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (faces : HermiteMixedFaces T U d r h B)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    HermiteInputRoom U r h L (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target) := by
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let x := ξ/r
  let y := target L/r
  have rp := faces.radius.1
  have hp := faces.step.1
  have atTarget : (target L,L)∈comparatorTargetRectangle U := by rw [edge.targetAt]; exact edge.targetRoom
  have spec := inverse.source (target L,L) atTarget
  change ξ∈Ioo 0 U.δ ∧ shiftedFlowBase (ρ:=ρ) T f w d r h (ξ,L)=target L ∧
    ξ-target L∈Icc (h*r^2/64) (5*(h*r^2)) ∧ _ at spec
  have hx : x∈Icc 0 (U.δ/r) := ⟨div_nonneg spec.1.1.le rp.le,div_le_div_of_nonneg_right spec.1.2.le rp.le⟩
  have yx : target L≤ξ := by linarith only [spec.2.2.1.1,mul_pos hp (sq_pos_of_pos rp)]
  have hy : y∈Icc 0 x := ⟨div_nonneg atTarget.1.1 rp.le,div_le_div_of_nonneg_right yx rp.le⟩
  have bu : x≤15*(U.δ/r)/16 := by
    unfold x
    apply (div_le_iff₀ rp).mpr
    have e : 15*(U.δ/r)/16*r=15*U.δ/16 := by field_simp [rp.ne']
    rw [e]
    linarith only [spec.2.2.1.2,atTarget.1.2,faces.launch]
  have gap : |y-x|≤5*(h*r) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
    change -(target L/r-ξ/r)≤5*(h*r)
    rw [←sub_div,←neg_div,neg_sub,div_le_iff₀ rp]
    nlinarith only [spec.2.2.1.2]
  exact ⟨hx,hy,bu,gap⟩

/-- The four genuine within-L input derivatives for the R31
coupled shifted-stage theorem, including the moving excess. -/
structure HermiteInputDerivatives (U : Uniform) (L : ℝ) (m : HermiteInputMotion) : Prop where
  source : HasDerivWithinAt m.x m.vx (Icc U.Llo U.Lhi) L
  target : HasDerivWithinAt m.y m.vy (Icc U.Llo U.Lhi) L
  excess : HasDerivWithinAt m.g m.vg (Icc U.Llo U.Lhi) L
  affine : HasDerivWithinAt m.ell m.vl (Icc U.Llo U.Lhi) L

theorem actual_hermite_input_derivatives {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cx Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r)
    (geom : ActualFlowComparatorGeometry U f w r)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    HermiteInputDerivatives U L (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target) := by
  let I := Icc U.Llo U.Lhi
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let v := alignedPhysicalSourceVelocity (ρ:=ρ) T U f w d r h L target
  let j := innerComparatorColumns U f w r L
  have hl := edge.targetRoom.2
  have atTarget : (target L,L)∈comparatorTargetRectangle U := by rw [edge.targetAt]; exact edge.targetRoom
  have sourceRect : (ξ L,L)∈comparatorRectangle U :=
    ⟨Ioo_subset_Icc_self (inverse.source (target L,L) atTarget).1,hl⟩
  have nearξ : ∀ᶠ l in 𝓝[I] L,(ξ l,l)∈comparatorRectangle U := by
    filter_upwards [edge.targetGerm] with l hl
    exact ⟨Ioo_subset_Icc_self (inverse.source (target l,l) hl).1,hl.2⟩
  have dv : HasDerivWithinAt ξ v I L := edge.derivative.1
  have dx : HasDerivWithinAt m.x m.vx I L := dv.div_const r
  have dy : HasDerivWithinAt m.y m.vy I L := edge.targetDerivative.1.hasDerivWithinAt.div_const r
  have e := actual_inner_comparator_moving_height (U:=U) (f:=f) (w:=w) (r:=r)
    (L:=L) (du:=v) (u:=ξ) valid rp geom sourceRect nearξ dv
  have srcD : HasDerivWithinAt (fun l=>orientedFlowHeight f w (ξ l,l)/r^2)
      (j.p (m.x L)*m.vx+j.Q (m.x L)) I L := e
  have ge : m.g=fun l=>orientedFlowHeight f w (ξ l,l)/r^2-(m.x l)^2+1/2 := by
    funext l
    change actualFlowExcess f w r l (ξ l/r)=_
    unfold actualFlowExcess
    rw [show r*(ξ l/r)=ξ l by field_simp [rp.ne']]
    rfl
  have dg : HasDerivWithinAt m.g m.vg I L := by
    rw [ge]
    convert (srcD.sub (dx.pow 2)).add_const (1/2) using 1
    change (j.p (m.x L)-2*m.x L)*m.vx+j.Q (m.x L)=_
    norm_num
    ring
  have dl : HasDerivWithinAt m.ell m.vl I L := by
    change HasDerivWithinAt (fun l=>outward w*r*l) (outward w*r) I L
    simpa only [mul_one] using ((hasDerivAt_id' L).const_mul (outward w*r)).hasDerivWithinAt
  exact ⟨dx,dy,dg,dl⟩

/-- The actual radius, tableau, and four input velocities in the
polynomial weight used by R31's joint cancellation. -/
structure HermiteInputMotionBounds (r L B Bf W R : ℝ) (m : HermiteInputMotion) : Prop where
  weight_one : 1≤W
  radius_one : 1≤R
  budget_one : 1≤Bf
  table_le : B≤W
  budget_le : Bf≤W
  radius_le : R≤W
  flow_le : Bf*(1+m.x L)≤W
  source_velocity : |m.vx|≤W*r
  target_velocity : |m.vy|≤W*r
  excess_velocity : |m.vg|≤4*W^2*r
  affine_velocity : |m.vl|≤4*W^2*r

set_option maxHeartbeats 2000000 in
/-- This closes the first missing actual input estimate of R31:
the true excess velocity and the two inverse radii have an
O(r(1+x)^2) common budget. All constants depend only on the
accepted column and tableau budgets. -/
theorem actual_hermite_input_motion_bounds {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (B1 : 1≤B) (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target)
    (room : HermiteInputRoom U r h L (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target)) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    HermiteInputMotionBounds r L B (mixedFlowColumnBudget U Kflow)
      (hermiteMotionWeight U B Kflow Cl Kmesh m L) (hermiteRadiusWeight m L) m := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let x := m.x L
  let v := alignedPhysicalSourceVelocity (ρ:=ρ) T U f w d r h L target
  let j := innerComparatorColumns U f w r L
  let Bf := mixedFlowColumnBudget U Kflow
  let Kv := 1+2*Kmesh+2*Cl
  let R := hermiteRadiusWeight m L
  let K := hermiteMotionConstant U B Kflow Cl Kmesh
  let W := hermiteMotionWeight U B Kflow Cl Kmesh m L
  have rp := faces.radius.1
  have hp := faces.step.1
  have B0 := zero_le_one.trans B1
  have x0 : 0≤x := room.source.1
  have R1 : 1≤R := by change 1≤1+2*x; linarith only [x0]
  have R0 := zero_le_one.trans R1
  have hl := edge.targetRoom.2
  have cols := actual_inner_comparator_column_bounds (U:=U) (f:=f) (w:=w)
    (r:=r) (L:=L) (Kflow:=Kflow) (z:=x) valid rp faces.radius.2 Kf0 hl room.source geom param
  have Bf1 : 1≤Bf := cols.1
  have pB : |j.p x|≤Bf*(1+x) := cols.2.1
  have QB : |j.Q x|≤Bf*r := cols.2.2.2.2.2.1
  have Bf0 := zero_le_one.trans Bf1
  have Kv1 : 1≤Kv := by unfold Kv; linarith only [Km0,Cl0]
  have Kv0 := zero_le_one.trans Kv1
  have K1 : 1≤K := by change 1≤B+Bf+Kv; linarith only [B1,Bf1,Kv1]
  have K0 := zero_le_one.trans K1
  have W1 : 1≤W := by change 1≤K*R; nlinarith only [mul_le_mul K1 R1 zero_le_one K0]
  have W0 := zero_le_one.trans W1
  have KW : K≤W := by change K≤K*R; simpa only [mul_one] using mul_le_mul_of_nonneg_left R1 K0
  have RW : R≤W := by change R≤K*R; simpa only [one_mul] using mul_le_mul_of_nonneg_right K1 R0
  have BW : B≤W := (show B≤K by change B≤B+Bf+Kv; linarith only [Bf0,Kv0]).trans KW
  have BfW : Bf≤W := (show Bf≤K by change Bf≤B+Bf+Kv; linarith only [B0,Kv0]).trans KW
  have KvK : Kv≤K := by change Kv≤B+Bf+Kv; linarith only [B0,Bf0]
  have ff : Bf*(1+x)≤W := by
    change Bf*(1+x)≤K*R
    apply mul_le_mul
    · change Bf≤B+Bf+Kv
      linarith only [B0,Kv0]
    · change 1+x≤1+2*x
      linarith only [x0]
    · positivity
    · exact K0
  have vxB : |m.vx|≤W*r := by
    have b := aligned_comparator_source_motion valid rp faces.radius.2 hp faces.step.2 Cl0 Km0 edge
    change |v|≤(2*Kmesh+2*Cl)*r^2*(1+x) at b
    change |v/r|≤W*r
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    have e : 2*Kmesh+2*Cl≤K := by change 2*Kmesh+2*Cl≤B+Bf+Kv; unfold Kv; linarith only [B0,Bf0]
    have q := mul_le_mul e (show 1+x≤R by change 1+x≤1+2*x; linarith only [x0]) (by positivity) K0
    exact b.trans (by change _≤K*R*r*r; nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg r)])
  have vyB : |m.vy|≤W*r := by
    change |deriv target L/r|≤W*r
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    have e := edge.targetDerivative.2
    rw [←edge.targetAt] at e
    have yx : target L≤ξ := by
      have h := room.target.2
      change target L/r≤ξ/r at h
      exact (div_le_div_iff_of_pos_right rp).mp h
    have e' := mul_le_mul_of_nonneg_left yx (show 0≤Kmesh*r by positivity)
    have rx : r*x=ξ := by change r*(ξ/r)=ξ; field_simp [rp.ne']
    rw [←rx] at e'
    have KmK : Kmesh≤K := by change Kmesh≤B+Bf+Kv; unfold Kv; linarith only [B0,Bf0,Km0,Cl0]
    have xR : x≤R := by change x≤1+2*x; linarith only [x0]
    have q := mul_le_mul KmK xR x0 K0
    change _≤K*R*r*r
    nlinarith only [e,e',mul_le_mul_of_nonneg_right q (sq_nonneg r)]
  have pW := pB.trans ff
  have qW := QB.trans (mul_le_mul_of_nonneg_right BfW rp.le)
  have W2 : W≤W^2 := by nlinarith only [mul_le_mul_of_nonneg_right W1 W0]
  have vgB : |m.vg|≤4*W^2*r := by
    have e : |j.p x-2*x|≤2*W := by
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (by positivity : 0≤2*x)]
      have R' : 1+2*x≤W := RW
      linarith only [pW,R']
    change |(j.p x-2*x)*m.vx+j.Q x|≤4*W^2*r
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have q := mul_le_mul e vxB (abs_nonneg _) (by positivity)
    nlinarith only [q,qW,mul_le_mul_of_nonneg_right W2 rp.le,show 0≤W^2*r by positivity]
  have vlB : |m.vl|≤4*W^2*r := by
    change |outward w*r|≤4*W^2*r
    rw [abs_mul,outward_abs,one_mul,abs_of_pos rp]
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ W1 (n:=2)) rp.le,rp.le]
  exact ⟨W1,R1,Bf1,BW,BfW,RW,ff,vxB,vyB,vgB,vlB⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

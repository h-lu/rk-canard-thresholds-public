module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMesh

/-! R35. The mesh version needed for the continuous stopped
quadrature: divide the true moving numerical length by the
actual speed at its numerical target. Both the ratio error
and its total L derivative have order H² at fixed radius. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def fixedRadiusMeshLength (r : ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  (p l).1/r-(q l).1/r

def fixedRadiusTargetMeshResidual (U : Uniform) (f : Selection) (w : Wing)
    (r h : ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  fixedRadiusMeshLength r p q l-(h*r)*fixedRadiusFlowSpeed U f w r ((q l).1/r) l

def fixedRadiusMeshTimeResidual (U : Uniform) (f : Selection) (w : Wing)
    (r h : ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  fixedRadiusMeshLength r p q l/fixedRadiusFlowSpeed U f w r ((q l).1/r) l-h*r

def fixedRadiusMeshLengthBudget (U : Uniform) (r Kflow Kmesh M : ℝ) : ℝ :=
  M+fixedRadiusFlowBudget U Kflow r*(3*(Kmesh*U.δ)+1)

def fixedRadiusTargetMeshBudget (U : Uniform) (r Kflow Kmesh M : ℝ) : ℝ :=
  let K := fixedRadiusFlowBudget U Kflow r
  let V := Kmesh*U.δ
  M+9*K+3*K*fixedRadiusMeshLengthBudget U r Kflow Kmesh M+3*K*(3*V+1)+1

def fixedRadiusMeshTimeBudget (U : Uniform) (r Kflow Kmesh M : ℝ) : ℝ :=
  let T := fixedRadiusTargetMeshBudget U r Kflow Kmesh M
  16*T+256*T*fixedRadiusFlowBudget U Kflow r*(3*(Kmesh*U.δ)+1)

structure FixedRadiusMeshTimeExpansion (U : Uniform) (f : Selection) (w : Wing)
    (r h L D B C : ℝ) (p q : ℝ→Plane) : Prop where
  lengthColumn : HasDerivWithinAt (fixedRadiusMeshLength r p q)
    (deriv (fun l=>(p l).1) L/r-deriv (fun l=>(q l).1) L/r) (Icc U.Llo U.Lhi) L
  lengthRate : |derivWithin (fixedRadiusMeshLength r p q) (Icc U.Llo U.Lhi) L|≤D*(h*r)
  targetSpeed : fixedRadiusFlowSpeed U f w r ((q L).1/r) L∈Icc (1/16:ℝ) 3
  targetColumn : let y := (q L).1/r
    let vy := deriv (fun l=>(q l).1) L/r
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>fixedRadiusFlowSpeed U f w r ((q l).1/r) l)
      ((2*y-j.p y)*vy-j.Q y) (Icc U.Llo U.Lhi) L
  targetResidualColumn : HasDerivWithinAt (fixedRadiusTargetMeshResidual U f w r h p q)
    (derivWithin (fixedRadiusTargetMeshResidual U f w r h p q) (Icc U.Llo U.Lhi) L) (Icc U.Llo U.Lhi) L
  targetValue : |fixedRadiusTargetMeshResidual U f w r h p q L|≤B*(h*r)^2
  targetRate : |derivWithin (fixedRadiusTargetMeshResidual U f w r h p q) (Icc U.Llo U.Lhi) L|≤B*(h*r)^2
  timeColumn : let I := Icc U.Llo U.Lhi
    let a := fun l=>fixedRadiusFlowSpeed U f w r ((q l).1/r) l
    let e := fixedRadiusTargetMeshResidual U f w r h p q
    HasDerivWithinAt (fixedRadiusMeshTimeResidual U f w r h p q)
      ((derivWithin e I L*a L-e L*derivWithin a I L)/(a L)^2) I L
  timeValue : |fixedRadiusMeshTimeResidual U f w r h p q L|≤C*(h*r)^2
  timeRate : |derivWithin (fixedRadiusMeshTimeResidual U f w r h p q) (Icc U.Llo U.Lhi) L|≤C*(h*r)^2

set_option maxHeartbeats 2500000 in
/-- At the actual numerical target, the mesh-time residual is
   (z_{k+1}-z_k)/a(z_k,L)-H,
with its actual moving derivative. This is not a time-of-flight
replacement of the numerical orbit. The positive speed is the
old actual comparator speed on the same closed rectangle. -/
theorem actual_fixed_radius_mesh_time_expansion {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh Cmult Kflow M L : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1) (hl : L∈Icc U.Llo U.Lhi)
    (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (M0 : 0≤M)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ z∈comparatorRectangle U, |comparatorFlowDetuning U f w z|≤Kflow*r^3)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    {k : ℕ} (hk : k<N)
    (mesh : FixedRadiusMeshExpansion U f w r h L M (p (k+1)) (p k)) :
    FixedRadiusMeshTimeExpansion U f w r h L
      (fixedRadiusMeshLengthBudget U r Kflow Kmesh M)
      (fixedRadiusTargetMeshBudget U r Kflow Kmesh M)
      (fixedRadiusMeshTimeBudget U r Kflow Kmesh M) (p (k+1)) (p k) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let x := fun l=>(p (k+1) l).1/r
  let y := fun l=>(p k l).1/r
  let vx := deriv (fun l=>(p (k+1) l).1) L/r
  let vy := deriv (fun l=>(p k l).1) L/r
  let j := innerComparatorColumns U f w r L
  let K := fixedRadiusFlowBudget U Kflow r
  let V := Kmesh*U.δ
  let D := fixedRadiusMeshLengthBudget U r Kflow Kmesh M
  let B := fixedRadiusTargetMeshBudget U r Kflow Kmesh M
  let C := fixedRadiusMeshTimeBudget U r Kflow Kmesh M
  let ax := fun l=>fixedRadiusFlowSpeed U f w r (x l) l
  let ay := fun l=>fixedRadiusFlowSpeed U f w r (y l) l
  let dax := (2*x L-j.p (x L))*vx-j.Q (x L)
  let day := (2*y L-j.p (y L))*vy-j.Q (y L)
  let Δ := fixedRadiusMeshLength r (p (k+1)) (p k)
  let ex := actualFixedRadiusMeshResidual U f w r h (p (k+1)) (p k)
  let ey := fixedRadiusTargetMeshResidual U f w r h (p (k+1)) (p k)
  let time := fixedRadiusMeshTimeResidual U f w r h (p (k+1)) (p k)
  have Hp : 0<H := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have H2 : H^2≤H := by rw [pow_succ,pow_one]; exact mul_le_of_le_one_right Hp.le H1
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have hx : x L∈Icc 0 (U.δ/r) := fixed_radius_retained_node_room valid rp chart (k+1) (by omega)
  have hy : y L∈Icc 0 (U.δ/r) := fixed_radius_retained_node_room valid rp chart k hk.le
  have yn : ∀ᶠ l in 𝓝[I] L,y l∈Icc 0 (U.δ/r) := by
    filter_upwards [motion.germ k hk.le] with l h
    exact ⟨div_nonneg h.1.1 rp.le,div_le_div_of_nonneg_right h.1.2 rp.le⟩
  have xd : HasDerivWithinAt x vx I L := ((motion.base (k+1) (by omega)).1.div_const r).hasDerivWithinAt
  have yd : HasDerivWithinAt y vy I L := ((motion.base k hk.le).1.div_const r).hasDerivWithinAt
  have axd : HasDerivWithinAt ax dax I L := mesh.speedColumn
  have ayd : HasDerivWithinAt ay day I L := actual_fixed_radius_moving_speed_column valid rp geom hl hy yn yd
  have bx := actual_fixed_radius_flow_bounds valid rp r1 Kf0 hl hx geom param
  have by' := actual_fixed_radius_flow_bounds valid rp r1 Kf0 hl hy geom param
  have K0 : 0≤K := zero_le_one.trans bx.one
  have V0 : 0≤V := mul_nonneg Km0 valid.1.le
  have vb (i : ℕ) (hi : i≤N) : |deriv (fun l=>(p i l).1) L/r|≤V := by
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    have b := (motion.room i hi).1.2
    exact ((motion.base i hi).2.trans (mul_le_mul_of_nonneg_left b (by positivity))).trans_eq (by unfold V; ring)
  have daxB : |dax|≤K*(3*V+1) := by
    unfold dax
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have a : |2*x L-j.p (x L)|≤3*K := by
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (show 0≤2*x L by linarith only [hx.1])]
      linarith only [bx.radius.2,bx.slope]
    have c := mul_le_mul a (vb (k+1) (by omega)) (abs_nonneg _) (show 0≤3*K by positivity)
    nlinarith only [c,bx.detuning]
  have dayB : |day|≤K*(3*V+1) := by
    unfold day
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have a : |2*y L-j.p (y L)|≤3*K := by
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (show 0≤2*y L by linarith only [hy.1])]
      linarith only [by'.radius.2,by'.slope]
    have c := mul_le_mul a (vb k hk.le) (abs_nonneg _) (show 0≤3*K by positivity)
    nlinarith only [c,by'.detuning]
  have Δd : HasDerivWithinAt Δ (vx-vy) I L := xd.sub yd
  have exd : HasDerivWithinAt ex (vx-vy-H*dax) I L := mesh.meshColumn
  have ΔB : |vx-vy|≤D*H := by
    have e : |vx-vy-H*dax|≤M*H^2 := by
      rw [←exd.derivWithin uid]; exact mesh.derivative
    rw [show vx-vy=(vx-vy-H*dax)+H*dax by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos Hp]
    have a := mul_le_mul_of_nonneg_left daxB Hp.le
    unfold D fixedRadiusMeshLengthBudget
    nlinarith only [e,a,mul_le_mul_of_nonneg_left H2 M0]
  have Δroom : Δ L∈Icc (H/8) (3*H) := chart.2.2.1 k hk
  have Δval : |x L-y L|≤3*H := by
    change |Δ L|≤_
    rw [abs_of_nonneg ((show 0≤H/8 by positivity).trans Δroom.1)]
    exact Δroom.2
  have flow := actual_fixed_radius_speed_columns_lipschitz valid rp r1 Kf0 hl hx hy geom param
  have pair := fixed_radius_speed_pair_bounds (vx:=vx) (vz:=vy) bx by' rfl rfl flow.1 flow.2.1 flow.2.2
  have ab : |ax L-ay L|≤9*K*H := by
    have e := pair.1.trans (mul_le_mul_of_nonneg_left Δval (show 0≤3*K by positivity))
    exact e.trans_eq (by ring)
  have D0 : 0≤D := by unfold D fixedRadiusMeshLengthBudget; positivity
  have B0 : 0≤B := by unfold B fixedRadiusTargetMeshBudget; dsimp only; positivity
  have adb : |dax-day|≤(3*K*D+3*K*(3*V+1))*H := by
    refine pair.2.trans ?_
    calc
      _≤3*K*(D*H)+K*(3*V+1)*(3*H) := by gcongr; exact vb k hk.le
      _=_ := by ring
  have eyEq : ey=fun l=>ex l+H*(ax l-ay l) := by
    funext l
    unfold ey ex fixedRadiusTargetMeshResidual actualFixedRadiusMeshResidual fixedRadiusMeshLength H ax ay x y
    ring
  have eyd : HasDerivWithinAt ey (vx-vy-H*day) I L := Δd.sub (ayd.const_mul H)
  have ev : |ey L|≤B*H^2 := by
    rw [eyEq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos Hp]
    have e : |ex L|≤M*H^2 := mesh.value
    have b := mul_le_mul_of_nonneg_left ab Hp.le
    unfold B fixedRadiusTargetMeshBudget
    nlinarith only [e,b,show 0≤(3*K*D+3*K*(3*V+1)+1)*H^2 by positivity]
  have ed : |vx-vy-H*day|≤B*H^2 := by
    rw [show vx-vy-H*day=(vx-vy-H*dax)+H*(dax-day) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos Hp]
    have e : |vx-vy-H*dax|≤M*H^2 := by rw [←exd.derivWithin uid]; exact mesh.derivative
    have b := mul_le_mul_of_nonneg_left adb Hp.le
    unfold B fixedRadiusTargetMeshBudget
    nlinarith only [e,b,show 0≤(9*K+1)*H^2 by positivity]
  have aRoom : ay L∈Icc (1/16:ℝ) 3 := ((actual_inner_comparator_derivatives valid rp hl geom).physical (y L) hy).2.2
  have ap : 0<ay L := (by norm_num : (0:ℝ)<1/16).trans_le aRoom.1
  have germ : time=ᶠ[𝓝[I] L] fun l=>ey l/ay l := by
    filter_upwards [motion.germ k hk.le] with l h
    have a : ay l=comparatorFast f w r ((p k l).1,l) := fixed_radius_flow_speed_readback U f w rp
    have ap : ay l≠0 := by rw [a]; exact ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (geom.fast _ h).1)
    change Δ l/ay l-H=(Δ l-H*ay l)/ay l
    field_simp [ap]
  have eq := germ.eq_of_nhdsWithin hl
  have td : HasDerivWithinAt time ((derivWithin ey I L*ay L-ey L*derivWithin ay I L)/(ay L)^2) I L :=
    (eyd.differentiableWithinAt.hasDerivWithinAt.div ayd.differentiableWithinAt.hasDerivWithinAt ap.ne').congr_of_eventuallyEq germ eq
  have val : |time L|≤16*B*H^2 := by
    rw [eq,abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have b := mul_le_mul_of_nonneg_right aRoom.1 (show 0≤16*B*H^2 by positivity)
    nlinarith only [ev,b]
  have tdb : |derivWithin time I L|≤C*H^2 := by
    rw [td.derivWithin uid,eyd.derivWithin uid,ayd.derivWithin uid]
    have e : ( (vx-vy-H*day)*ay L-ey L*day)/(ay L)^2=
        (vx-vy-H*day)/ay L-ey L*day/(ay L)^2 := by field_simp [ap.ne']
    rw [e]
    refine (abs_sub ..).trans ?_
    rw [abs_div,abs_of_pos ap,abs_div,abs_mul,abs_of_pos (sq_pos_of_pos ap)]
    have b1 : |vx-vy-H*day|/ay L≤16*B*H^2 := by
      rw [div_le_iff₀ ap]
      have b := mul_le_mul_of_nonneg_right aRoom.1 (show 0≤16*B*H^2 by positivity)
      nlinarith only [ed,b]
    have b2 : |ey L| *|day|/(ay L)^2≤256*B*K*(3*V+1)*H^2 := by
      rw [div_le_iff₀ (sq_pos_of_pos ap)]
      have b := mul_le_mul ev dayB (abs_nonneg _) (show 0≤B*H^2 by positivity)
      have c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/16) aRoom.1 2)
        (show 0≤256*B*K*(3*V+1)*H^2 by positivity)
      nlinarith only [b,c]
    unfold C fixedRadiusMeshTimeBudget
    change _≤(16*B+256*B*K*(3*V+1))*H^2
    nlinarith only [b1,b2]
  refine ⟨Δd,?_ ,aRoom,ayd,eyd.differentiableWithinAt.hasDerivWithinAt,ev,?_,td,?_,tdb⟩
  · rw [Δd.derivWithin uid]
    exact ΔB
  · rw [eyd.derivWithin uid]
    exact ed
  · refine val.trans ?_
    change 16*B*H^2≤C*H^2
    unfold C fixedRadiusMeshTimeBudget
    change 16*B*H^2≤(16*B+256*B*K*(3*V+1))*H^2
    nlinarith only [show 0≤256*B*K*(3*V+1)*H^2 by positivity]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

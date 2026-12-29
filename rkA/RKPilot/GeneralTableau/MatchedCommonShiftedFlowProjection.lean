module
public import RKPilot.GeneralTableau.MatchedCommonShiftedFlowReference
public import RKPilot.GeneralTableau.SharpSignedDefect
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns
import all RKPilot.GeneralTableau.MatchedCommonBridgeJointJet
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! R27: physical projection of the actual shifted real-flow graph.
The shift is the frozen qθ H² in inner height, hence qθ h²r⁴
in physical height. All stage bounds concern the literal original
RK selector on the original physical stage ball. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open NumericRoot.Sharp
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- Uniform actual physical branch data on the closed inner half
of the original stage ball. The coordinates are outward physical
distance and *physical* ordinate, not divided height. -/
structure ComparatorPhysicalCells {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (d r h C : ℝ) : Prop where
  branchLaw : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 → ∀ y,
    branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h (frame w p) y ↔
      y=frame w (cell T (canonicalDatum ρ) w d (r^2) h (p,L))
  regular : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
    ContDiffAt ℝ 2 (cell T (canonicalDatum ρ) w d (r^2) h) (p,L)
  increment : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p q : Plane, ‖p‖≤d/2 → ‖q‖≤d/2 →
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    ‖(F (p,L)-p)-(F (q,L)-q)‖≤C*h*‖p-q‖
  detuning : ∀ w l k, l∈Icc U.Llo U.Lhi → k∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    ‖F (p,l)-F (p,k)‖≤C*h*r^4*|l-k|
  radialEuler : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    |p.1-(F (p,L)).1-h*(p.1^2-p.2)|≤
      C*h^2*‖vector (canonicalDatum ρ) (r^2) (r^2*L) (frame w p)‖

set_option maxHeartbeats 4500000 in
theorem uniform_comparator_physical_cells {ρ : Radii} (F : Family) (U : Uniform)
    {d : ℝ} (dp : 0<d) (region : U.stageRegion=ball 0 d) :
    ∃ H>0, ∃ C>0, ∃ Q>0, H≤1 ∧
      (∀ θ : F.Param, |heightShift (F.atParam θ)|≤Q) ∧
      ∀ r∈Ioc 0 (1:ℝ), ∀ h∈Ioc 0 H, ∀ θ : F.Param,
        ComparatorPhysicalCells (ρ:=ρ) (F.atParam θ) U d r h C := by
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  obtain ⟨K,K1,phys⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W Wp.le
  obtain ⟨B,B1,tables⟩ := family_cubic_bounds F
  let H := min 1 (min (1/(2*B*K)) (d/(4*B*K)))
  let C := 2*B^2*K
  let Q := B^3+1
  have Hp : 0<H := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have B0 := zero_le_one.trans B1
  have K0 := zero_le_one.trans K1
  have C0 : 0≤C := by unfold C; positivity
  refine ⟨H,Hp,C,by unfold C; positivity,Q,by unfold Q; positivity,min_le_left ..,?_,?_⟩
  · intro θ
    obtain ⟨_,_,_,_,_,_,_,_,a,b⟩ := tables θ
    unfold heightShift Q
    rw [abs_div,show |(2:ℝ)|=2 by norm_num,div_le_iff₀ (by norm_num : 0<(2:ℝ))]
    linarith only [abs_sub (Cubic.alpha (F.atParam θ)) (Cubic.beta (F.atParam θ)),a,b]
  intro r hr h hh θ
  have hp := hh.1
  have small : h*B*K≤1/2 := by
    have b := (le_div_iff₀ (show 0<2*B*K by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_left ..) : H≤1/(2*B*K)))
    linarith only [b]
  have stay : h*B*K≤d/4 := by
    have b := (le_div_iff₀ (show 0<4*B*K by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_right ..) : H≤d/(4*B*K)))
    linarith only [b]
  let T := F.atParam θ
  obtain ⟨o₀,row₀,wt₀,o₁,row₁,_,_,_,_,_⟩ := tables θ
  have row (w : Wing) : A06.RowBound (oriented T w).1 B := by cases w <;> first | exact row₀ | exact row₁
  have wt (w : Wing) : ∑ i, |(oriented T w).2.1 i|≤B := by cases w <;> exact wt₀
  have ord (w : Wing) : orderTwo (oriented T w) := by cases w <;> first | exact o₀ | exact o₁
  have ν1 : r^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ hr.1.le hr.2⟩
  have width (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) : |L|<W := by
    apply abs_lt.mpr; constructor <;> dsimp [W] <;>
      linarith only [hl.1,hl.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  let V := fun L=>vector (canonicalDatum ρ) (r^2) (r^2*L)
  have bd (l : ℝ) (hl : |l|≤W) (p : Plane) (hp : ‖p‖≤d) : ‖V l p‖≤K :=
    (phys (r^2) ν1 l hl p hp).value
  have lip (l : ℝ) (hl : |l|≤W) (p q : Plane) (hp : ‖p‖≤d) (hq : ‖q‖≤d) : ‖V l p-V l q‖≤K*‖p-q‖ :=
    (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(phys (r^2) ν1 l hl x (by simpa using hx)).regular.differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (phys (r^2) ν1 l hl x (by simpa using hx)).bound 1 (by decide))
      (show q∈closedBall 0 d by simpa using hq) (show p∈closedBall 0 d by simpa using hp)
  have sg (w : Wing) : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have time (w : Wing) : |w.sign*h|=h := by rw [abs_mul,sg,one_mul,abs_of_pos hp]
  have frame_flip (w : Wing) (p : Plane) : frame w (frame w p)=p := by cases w <;> simp [frame,OverlapOrbit.radius,outward]
  have frame_sub (w : Wing) (p q : Plane) : frame w (p-q)=frame w p-frame w q := by
    cases w <;> ext <;> simp [frame,OverlapOrbit.radius,outward,sub_eq_add_neg,add_comm]
  have path (w : Wing) (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) (p : Plane) (p0 : ‖p‖≤d/2) :
      Nonempty (StagePath (oriented T w) (V l) d h B (frame w p)) :=
    stage_path _ _ dp hp.le B1 K1 (row w) small stay (bd l (width l hl).le) (lip l (width l hl).le)
      _ ((frame_norm_single w p).trans_le p0)
  have path_read (w : Wing) (l : ℝ) (p : Plane) (s : StagePath (oriented T w) (V l) d h B (frame w p)) :
      advance T (canonicalDatum ρ) d (r^2) h l w (frame w p)=s.out (w.sign*h) := by
    unfold advance StagePath.out
    rw [boxStages_path s (time w).le]
  have branchLaw (w : Wing) (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) (p : Plane) (p0 : ‖p‖≤d/2) (y : Plane) :
      branch (oriented T w) (V l) U.stageRegion w.sign h (frame w p) y ↔
        y=frame w (cell T (canonicalDatum ρ) w d (r^2) h (p,l)) := by
    obtain ⟨s⟩ := path w l hl p p0
    have e := s.branch_iff (sg w) hp.le le_rfl y
    rw [region]
    refine e.trans ?_
    have iden : frame w (cell T (canonicalDatum ρ) w d (r^2) h (p,l))=s.out (w.sign*h) := by
      unfold cell physicalStep
      rw [frame_flip,path_read w l p s]
    rw [iden]
  refine ⟨branchLaw,?_,?_,?_,?_⟩
  · intro w L hl p p0
    have reg := canonical_branch_joint_regular (ρ:=ρ) (T:=T) (w:=w) (ν:=r^2)
      region dp K1 (width L hl) hp.le (row w) (by rw [time]; exact small) lip
    have br := (branchLaw w L hl p p0 _).mpr rfl
    have actual := (reg _ _ br).2.of_le (show (2:ℕ∞ω)≤ω by simp)
    have fc : ContDiff ℝ 2 (frame w) := by unfold frame OverlapOrbit.radius; fun_prop
    exact fc.contDiffAt.comp _ (actual.comp (f:=fun z : Plane×ℝ=>(frame w z.1,z.2)) (p,L)
      ((fc.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
  · intro w L hl p q p0 q0
    obtain ⟨s⟩ := path w L hl p p0
    obtain ⟨t⟩ := path w L hl q q0
    have e := increment_secant (s.inside _ (time w).le).le (t.inside _ (time w).le).le
      (s.rows _ (time w).le) (t.rows _ (time w).le) K0 (row w) (wt w) (lip L (width L hl).le)
      (by rw [time]; exact small)
    change ‖(s.out (w.sign*h)-frame w p)-(t.out (w.sign*h)-frame w q)‖≤_ at e
    rw [time,frame_norm] at e
    change ‖(frame w (advance T (canonicalDatum ρ) d (r^2) h L w (frame w p))-p)-
      (frame w (advance T (canonicalDatum ρ) d (r^2) h L w (frame w q))-q)‖≤_
    rw [path_read w L p s,path_read w L q t]
    have eq : frame w (s.out (w.sign*h))-p-(frame w (t.out (w.sign*h))-q)=
        frame w ((s.out (w.sign*h)-frame w p)-(t.out (w.sign*h)-frame w q)) := by
      rw [frame_sub,frame_sub,frame_sub,frame_flip,frame_flip]
    rw [eq,frame_norm_single]
    refine e.trans ?_
    unfold C
    nlinarith only [mul_le_mul_of_nonneg_right B1 (show 0≤2*h*B*K*‖p-q‖ by positivity)]
  · intro w l k hl hk p p0
    have e := canonical_physical_detuning_secant (ρ:=ρ) (T:=T) (w:=w)
      dp hp.le B1 K1 small stay (row w) (wt w) bd lip (width l hl).le (width k hk).le
      ((frame_norm_single w p).trans_le p0)
    change ‖frame w (advance T (canonicalDatum ρ) d (r^2) h l w (frame w p))-
      frame w (advance T (canonicalDatum ρ) d (r^2) h k w (frame w p))‖≤_
    rw [frame_norm]
    apply e.trans
    unfold C
    have bb : 1≤B*K := (by simpa using mul_le_mul B1 K1 zero_le_one B0)
    nlinarith only [mul_le_mul_of_nonneg_right bb (show 0≤2*B*h*(r^2)^2*|l-k| by positivity)]
  · intro w L hl p p0
    obtain ⟨s⟩ := path w L hl p p0
    have e := s.output_error (time w).le (((frame_norm_single w p).trans_le p0).trans (by linarith))
      K0 B0 (wt w) (ord w).2.1 (lip L (width L hl).le)
    have x := (norm_fst_le (s.out (w.sign*h)-frame w p-(w.sign*h) • V L (frame w p))).trans e
    have eq : (w.sign*h)^2=h^2 := by cases w <;> simp [Wing.sign]
    rw [eq] at x
    change |p.1-(frame w (advance T (canonicalDatum ρ) d (r^2) h L w (frame w p))).1-h*(p.1^2-p.2)|≤_
    rw [path_read w L p s]
    let y := s.out (w.sign*h)
    have eqAbs : |p.1-(frame w y).1-h*(p.1^2-p.2)|=|(y-frame w p-(w.sign*h) • V L (frame w p)).1| := by
      cases w with
      | attracting =>
        simp only [frame,OverlapOrbit.radius,outward,neg_one_mul,V,canonical_vector,
          Wing.sign,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,neg_sq,one_mul]
        congr 1
        ring
      | repelling =>
        simp only [frame,OverlapOrbit.radius,outward,one_mul,V,canonical_vector,
          Wing.sign,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,neg_one_mul]
        rw [show p.1-y.1-h*(p.1^2-p.2)= -(y.1-p.1-(-h)*(p.1^2-p.2)) by ring,abs_neg]
    exact eqAbs.trans_le x

/-- Literal common qθ shift of the flow, in physical height. -/
def shiftedFlowHeight {n : ℕ} (T : Table n) (f : Selection) (w : Wing) (r h : ℝ) (p : Plane) : ℝ :=
  orientedFlowHeight f w p+heightShift T*h^2*r^4

def shiftedFlowInput {n : ℕ} (T : Table n) (f : Selection) (w : Wing) (r h : ℝ) (p : Plane) : Plane :=
  (p.1,shiftedFlowHeight T f w r h p)

def shiftedFlowBase {ρ : Radii} {n : ℕ} (T : Table n) (f : Selection) (w : Wing) (d r h : ℝ)
    (p : Plane) : ℝ :=
  (cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h p,p.2)).1

/-- Projected comparator graph data on its original admitted
bridge rectangle. Both endpoints are retained; sources to a
center target will in fact be strictly inside the bridge. -/
structure ActualShiftedFlowProjection {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h Cx Cl : ℝ) : Prop where
  room : ∀ p∈comparatorRectangle U, ‖shiftedFlowInput T f w r h p‖<d/2
  continuous : ContinuousOn (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U)
  drift : ∀ p∈comparatorRectangle U, p.1-shiftedFlowBase (ρ:=ρ) T f w d r h p∈Icc (h*r^2/64) (5*(h*r^2))
  joint : ∀ p∈comparatorRectangle U,
    HasFDerivWithinAt (shiftedFlowBase (ρ:=ρ) T f w d r h)
      (fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) p) (comparatorRectangle U) p
  spatialSecant : ∀ L∈Icc U.Llo U.Lhi, ∀ u∈Icc 0 U.δ, ∀ v∈Icc 0 U.δ,
    let F := shiftedFlowBase (ρ:=ρ) T f w d r h
    |(F (u,L)-u)-(F (v,L)-v)|≤Cx*h*|u-v|
  parameterSecant : ∀ u∈Icc 0 U.δ, ∀ l∈Icc U.Llo U.Lhi, ∀ k∈Icc U.Llo U.Lhi,
    let F := shiftedFlowBase (ρ:=ρ) T f w d r h
    |F (u,l)-F (u,k)|≤Cl*h*r^3*|l-k|
  columns : ∀ p∈comparatorRectangle U,
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) p
    |A (1,0)-1|≤Cx*h ∧ |A (0,1)|≤Cl*h*r^3

def comparatorStageSpeed (U : Uniform) : ℝ := 4+U.δ+detuningWidth U

theorem comparatorCriticalMargin {ρ : Radii} {U : Uniform} {φ : ℝ→ℝ} {d : ℝ}
    (valid : U.valid) (crit : critical (canonicalDatum ρ) U φ)
    (graph : U.graphRegion=ball 0 (d/2)) (curve : ∀ x, |x|≤3*U.δ→φ x=x^2) :
    0<d/2-‖((2*U.δ,(2*U.δ)^2):Plane)‖ := by
  have e := crit.2.2 (2*U.δ) ⟨by linarith only [valid.1],le_rfl⟩
  rw [curve _ (by rw [abs_of_nonneg (by linarith only [valid.1] : 0≤2*U.δ)]; linarith only [valid.1]),graph,mem_ball_zero_iff] at e
  exact sub_pos.mpr e.2

set_option maxHeartbeats 2500000 in
theorem actual_shifted_flow_projection {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C Q K : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hpos : 0<h) (_h1 : h≤1)
    (C0 : 0≤C) (_Q0 : 0≤Q) (K0 : 0≤K)
    (margin : 4*r^2<d/2-‖((2*U.δ,(2*U.δ)^2):Plane)‖)
    (shift : |heightShift T|≤Q) (shiftSmall : Q*h^2*r^2≤1/32)
    (eulerSmall : C*h*comparatorStageSpeed U≤1/64)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ u∈Icc 0 U.δ, ∀ l∈Icc U.Llo U.Lhi, ∀ k∈Icc U.Llo U.Lhi,
      |orientedFlowHeight f w (u,l)-orientedFlowHeight f w (u,k)|≤K*r^3*|l-k|)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C) :
    ActualShiftedFlowProjection (ρ:=ρ) T U f w d r h
      (C*(1+comparatorSpatialBudget U)) (C*(1+K)) := by
  let I := Icc 0 U.δ
  let J := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let Y := orientedFlowHeight f w
  let E := shiftedFlowHeight T f w r h
  let input := shiftedFlowInput T f w r h
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let base := shiftedFlowBase (ρ:=ρ) T f w d r h
  let Cx := C*(1+comparatorSpatialBudget U)
  let Cl := C*(1+K)
  have δp := valid.1
  have W0 := detuningWidth_nonneg U
  have νp := sq_pos_of_pos rp
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have S0 : 0≤comparatorSpatialBudget U := by unfold comparatorSpatialBudget; positivity
  have shiftBd : |heightShift T*h^2*r^2|≤1/32 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg h),abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right shift (sq_nonneg h)) (sq_nonneg r)).trans shiftSmall
  have fast (p : Plane) (hp : p∈D) : (p.1^2-E p)/r^2∈Icc (1/32:ℝ) 4 := by
    have eq : (p.1^2-E p)/r^2=comparatorFast f w r p-heightShift T*h^2*r^2 := by
      unfold E shiftedFlowHeight comparatorFast; rw [sub_add_eq_sub_sub,sub_div]
      field_simp [rp.ne']
    rw [eq]
    obtain ⟨a,b⟩ := geom.fast p hp
    exact ⟨by linarith only [a,(abs_le.mp shiftBd).2],by linarith only [b,(abs_le.mp shiftBd).1]⟩
  have room (p : Plane) (hp : p∈D) : ‖input p‖<d/2 := by
    have ff := fast p hp
    have size : |E p-p.1^2|≤4*r^2 := by
      have a := (le_div_iff₀ νp).mp ff.1
      have b := (div_le_iff₀ νp).mp ff.2
      exact abs_le.mpr ⟨by linarith only [b],by nlinarith only [a,νp]⟩
    have baseBd : ‖((p.1,p.1^2):Plane)‖≤‖((2*U.δ,(2*U.δ)^2):Plane)‖ := by
      rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg hp.1.1,abs_of_nonneg (sq_nonneg p.1),abs_of_nonneg (show 0≤2*U.δ by positivity),abs_of_nonneg (sq_nonneg (2*U.δ))]
      exact max_le_max (hp.1.2.trans (by linarith)) (by nlinarith only [mul_le_mul (hp.1.2.trans (by linarith : U.δ≤2*U.δ)) (hp.1.2.trans (by linarith : U.δ≤2*U.δ)) hp.1.1 (show 0≤2*U.δ by positivity)])
    have repr : input p=(p.1,p.1^2)+(0,E p-p.1^2) := by ext <;> simp [input,shiftedFlowInput,E]
    rw [repr]
    have tri := norm_add_le ((p.1,p.1^2):Plane) ((0,E p-p.1^2):Plane)
    rw [show ‖((0,E p-p.1^2):Plane)‖=|E p-p.1^2| by simp [Prod.norm_def,Real.norm_eq_abs]] at tri
    linarith only [tri,baseBd,margin,size]
  have speed (p : Plane) (hp : p∈D) :
      ‖vector (canonicalDatum ρ) (r^2) (r^2*p.2) (frame w (input p))‖≤r^2*comparatorStageSpeed U := by
    obtain ⟨a,b⟩ := fast p hp
    have ff : |p.1^2-E p|≤4*r^2 := by
      have aa := (le_div_iff₀ νp).mp a
      have bb := (div_le_iff₀ νp).mp b
      exact abs_le.mpr ⟨by nlinarith only [aa,νp],bb⟩
    have y := abs_sub (outward w*p.1) (r^2*p.2)
    rw [abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,
      abs_mul,abs_of_nonneg (sq_nonneg r),abs_of_nonneg hp.1.1] at y
    have yy : |outward w*p.1-r^2*p.2|≤U.δ+detuningWidth U := by
      linarith only [y,hp.1.2,mul_le_mul ν1 (detuning_le_width hp.2) (abs_nonneg _) zero_le_one]
    have x : (frame w (input p)).1=outward w*p.1 := rfl
    rw [canonical_vector,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,x]
    have eq : (outward w*p.1)^2=p.1^2 := by cases w <;> simp [outward]
    rw [eq,show (frame w (input p)).2=E p from rfl,abs_mul,abs_of_nonneg (sq_nonneg r)]
    unfold comparatorStageSpeed
    exact max_le (ff.trans (by nlinarith only [mul_nonneg (sq_nonneg r) (show 0≤U.δ+detuningWidth U by positivity)]))
      (mul_le_mul_of_nonneg_left (yy.trans (by linarith)) (sq_nonneg r))
  have drift (p : Plane) (hp : p∈D) : p.1-base p∈Icc (h*r^2/64) (5*(h*r^2)) := by
    have e := cells.radialEuler w p.2 hp.2 (input p) (room p hp).le
    change |p.1-base p-h*(p.1^2-E p)|≤_ at e
    have ee := e.trans (mul_le_mul_of_nonneg_left (speed p hp) (show 0≤C*h^2 by positivity))
    have cap : C*h^2*(r^2*comparatorStageSpeed U)≤h*r^2/64 := by
      nlinarith only [mul_le_mul_of_nonneg_right eulerSmall (mul_nonneg hpos.le (sq_nonneg r))]
    have er := ee.trans cap
    obtain ⟨a,b⟩ := fast p hp
    have ar := mul_le_mul_of_nonneg_left ((le_div_iff₀ νp).mp a) hpos.le
    have br := mul_le_mul_of_nonneg_left ((div_le_iff₀ νp).mp b) hpos.le
    exact ⟨by linarith only [(abs_le.mp er).1,ar],by nlinarith only [(abs_le.mp er).2,br,mul_pos hpos νp]⟩
  have jreg (p : Plane) (hp : p∈D) : DifferentiableWithinAt ℝ base D p := by
    have dy := actual_flow_comparator_joint geom hp
    have de := dy.add_const (heightShift T*h^2*r^4)
    have inp := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt.prodMk de).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    have reg := cells.regular w p.2 hp.2 (input p) (room p hp).le
    exact (((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasFDerivWithinAt p inp).fst).differentiableWithinAt
  have spatial (L : ℝ) (hl : L∈J) (u : ℝ) (hu : u∈I) (v : ℝ) (hv : v∈I) :
      |(base (u,L)-u)-(base (v,L)-v)|≤Cx*h*|u-v| := by
    let p := input (u,L)
    let q := input (v,L)
    have est := cells.increment w L hl p q (room (u,L) ⟨hu,hl⟩).le (room (v,L) ⟨hv,hl⟩).le
    have eq : ‖p-q‖=max |u-v| |Y (u,L)-Y (v,L)| := by
      unfold p q input shiftedFlowInput shiftedFlowHeight Y
      simp [Prod.norm_def,Real.norm_eq_abs,add_sub_add_right_eq_sub]
    have bb : ‖p-q‖≤(1+comparatorSpatialBudget U)*|u-v| := by
      rw [eq]
      exact max_le (by nlinarith only [mul_nonneg S0 (abs_nonneg (u-v))])
        ((comparator_flow_spatial_secant valid rp r1 geom hu hv hl).trans (by nlinarith only [abs_nonneg (u-v)]))
    have x := (norm_fst_le ((F (p,L)-p)-(F (q,L)-q))).trans est
    change |(base (u,L)-u)-(base (v,L)-v)|≤_ at x
    exact x.trans ((mul_le_mul_of_nonneg_left bb (mul_nonneg C0 hpos.le)).trans_eq (by unfold Cx; ring))
  have detuning (u : ℝ) (hu : u∈I) (l : ℝ) (hl : l∈J) (k : ℝ) (hk : k∈J) :
      |base (u,l)-base (u,k)|≤Cl*h*r^3*|l-k| := by
    let p := input (u,l)
    let q := input (u,k)
    have est := cells.increment w l hl p q (room (u,l) ⟨hu,hl⟩).le (room (u,k) ⟨hu,hk⟩).le
    have e := cells.detuning w l k hl hk q (room (u,k) ⟨hu,hk⟩).le
    have x := (norm_fst_le ((F (p,l)-p)-(F (q,l)-q))).trans est
    change |(F (p,l)).1-u-((F (q,l)).1-u)|≤_ at x
    rw [sub_sub_sub_cancel_right] at x
    have y := (norm_fst_le (F (q,l)-F (q,k))).trans e
    change |(F (q,l)).1-(F (q,k)).1|≤_ at y
    have pq : ‖p-q‖=|Y (u,l)-Y (u,k)| := by
      unfold p q input shiftedFlowInput shiftedFlowHeight Y
      simp [Prod.norm_def,Real.norm_eq_abs,add_sub_add_right_eq_sub]
    rw [pq] at x
    have tri := abs_sub_le (F (p,l)).1 (F (q,l)).1 (F (q,k)).1
    have v := mul_le_mul_of_nonneg_left (param u hu l hl k hk) (mul_nonneg C0 hpos.le)
    have r4 : r^4≤r^3 := by nlinarith only [mul_le_mul_of_nonneg_right r1 (pow_nonneg rp.le 3)]
    have z := mul_le_mul_of_nonneg_left r4 (show 0≤C*h*|l-k| by positivity)
    change |(F (p,l)).1-(F (q,k)).1|≤_
    unfold Cl
    nlinarith only [tri,x,y,v,z]
  refine ⟨room,fun p hp=>(jreg p hp).continuousWithinAt,drift,fun p hp=>(jreg p hp).hasFDerivWithinAt,spatial,detuning,?_⟩
  intro p hp
  let A := fderivWithin ℝ base D p
  have dl : HasDerivWithinAt (fun l=>base (p.1,l)) (A (0,1)) J p.2 :=
    (jreg p hp).hasFDerivWithinAt.comp_hasDerivWithinAt (l:=base) (f:=fun l : ℝ=>(p.1,l)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt
      (fun l hl=>⟨hp.1,hl⟩)
  have dx : HasDerivWithinAt (fun u=>base (u,p.2)) (A (1,0)) I p.1 :=
    (jreg p hp).hasFDerivWithinAt.comp_hasDerivWithinAt (l:=base) (f:=fun u : ℝ=>(u,p.2)) p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
      (fun u hu=>⟨hu,hp.2⟩)
  exact ⟨EnhancedFlow.derivWithin_le_of_lipschitz_Icc δp (by positivity)
      (spatial p.2 hp.2) hp.1 (dx.sub (hasDerivAt_id' p.1).hasDerivWithinAt),
    EnhancedFlow.derivWithin_le_of_lipschitz_Icc valid.2.1 (by positivity)
      (detuning p.1 hp.1) hp.2 dl⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.DotMatchedPowerBounds
import all RKPilot.GeneralTableau.CriticalCurvature
import all RKPilot.GeneralTableau.Field

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

theorem cubic_remainder_segment {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {S : Set E} {P : ℝ}
    (cv : Convex ℝ S) (P0 : 0 ≤ P) (reg : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (lip : ∀ z ∈ S, ∀ u ∈ S, ‖fderiv ℝ (fderiv ℝ f) u-fderiv ℝ (fderiv ℝ f) z‖ ≤ P*‖u-z‖)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖f q-f p-fderiv ℝ f p (q-p)-(1/2:ℝ) • fderiv ℝ (fderiv ℝ f) p (q-p) (q-p)‖ ≤
      P*‖q-p‖^3 := by
  let d := q-p
  let x := fun t : ℝ => p+t • d
  let A := fderiv ℝ f
  let B := fderiv ℝ A p
  let R := fun t : ℝ => f (x t)-t • A p d-(t^2/2) • B d d
  let D := fun t : ℝ => (A (x t)-A p-B (x t-p)) d
  have xi (t) (ht : t ∈ Icc 0 1) : x t ∈ S := cv.add_smul_sub_mem hp hq ht
  have deriv (t) (ht : t ∈ Icc 0 1) : HasDerivWithinAt R (D t) (Icc 0 1) t := by
    have dx : HasDerivAt x d t := by
      simpa [x] using (((hasDerivAt_id' t).smul_const d).const_add p)
    have dt : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1; ring
    have e := ((((reg _ (xi t ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dx).sub
      ((hasDerivAt_id' t).smul_const (A p d))).sub (dt.smul_const (B d d))
    have form : D t = A (x t) d-(1:ℝ) • A p d-t • B d d := by
      simp [D,x,map_smul]
    rw [form]
    exact e.hasDerivWithinAt
  have bound (t) (ht : t ∈ Icc 0 1) : ‖D t‖ ≤ P*‖d‖^3 := by
    have e := vector_quadratic_remainder (V := A) (D := fderiv ℝ A) cv P0
      (fun z hz => (((reg z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt) lip hp (xi t ht)
    have bd : ‖x t-p‖ ≤ ‖d‖ := by
      unfold x
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact ((A (x t)-A p-B (x t-p)).le_of_opNorm_le (e.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bd 2) P0)) d).trans_eq (by ring)
  have e := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have eq : R 1-R 0 = f q-f p-A p d-(1/2:ℝ) • B d d := by
    have xt : x 1 = q := by simp [x,d]
    have xt' : x 0 = p := by simp [x]
    unfold R; rw [xt,xt']; simp; abel
  rw [eq,sub_zero,norm_one,mul_one] at e
  exact e

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

abbrev AmbientJac := (Plane × Plane) →L[ℝ] Plane
abbrev AmbientSecond := (Plane × Plane) →L[ℝ] AmbientJac

def readJac (w : Wing) (r : ℝ) : AmbientJac →L[ℝ] (Plane →L[ℝ] Plane) :=
  ((physicalOutput w r).postcomp Plane).comp ((ContinuousLinearMap.inl ℝ Plane Plane).precomp Plane)

def readSecond (w : Wing) (r : ℝ) : AmbientSecond →L[ℝ] PlaneBilinear :=
  (1/2:ℝ) • (((readJac w r).postcomp Plane).comp ((ContinuousLinearMap.inl ℝ Plane Plane).precomp AmbientJac))

def physicalQuadratic (J : Data ρ) (w : Wing) (r L : ℝ) (p : Plane) :=
  readSecond w r (fderiv ℝ (fderiv ℝ (physicalRates J)) (p,r^2,r^2*L))

theorem readJac_bound (w : Wing) (r2 : r^2 ≤ 1) (A : AmbientJac) :
    ‖readJac w r A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  exact (physicalOutput_bound w r2 (A (x,0))).trans ((A.le_opNorm (x,0)).trans_eq
    (by simp [Prod.norm_def]))

theorem readSecond_bound (w : Wing) (r2 : r^2 ≤ 1) (A : AmbientSecond) :
    ‖readSecond w r A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  change ‖(1/2:ℝ) • readJac w r (A (x,0))‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : |(1/2:ℝ)| ≤ 1)).trans
    ((readJac_bound w r2 (A (x,0))).trans ((A.le_opNorm (x,0)).trans_eq (by simp [Prod.norm_def])))


structure PhysicalJets (J : Data ρ) (U : Uniform) (w : Wing) (r L K D P : ℝ)
    : Prop extends StageTaylor J U w r L K D where
  lip : ∀ p ∈ U.stageRegion, ∀ q ∈ U.stageRegion,
    ‖physicalField J w r L p-physicalField J w r L q‖ ≤ K*‖p-q‖
  jaclip : ∀ p ∈ U.stageRegion, ∀ q ∈ U.stageRegion,
    ‖physicalJac J w r L p-physicalJac J w r L q‖ ≤ D*‖p-q‖
  quad : ∀ p ∈ U.stageRegion, ‖physicalQuadratic J w r L p‖ ≤ D
  quadlip : ∀ p ∈ U.stageRegion, ∀ q ∈ U.stageRegion,
    ‖physicalQuadratic J w r L p-physicalQuadratic J w r L q‖ ≤ P*‖p-q‖
  cubic : ∀ p ∈ U.stageRegion, ∀ q ∈ U.stageRegion,
    ‖physicalField J w r L q-physicalField J w r L p-physicalJac J w r L p (q-p)-
      physicalQuadratic J w r L p (q-p) (q-p)‖ ≤ P*‖q-p‖^3

set_option maxHeartbeats 1000000 in
theorem PhysicalBox.jets (box : PhysicalBox Ω G U φ R b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ D ≥ (1:ℝ), ∃ P ≥ (0:ℝ), ∀ J ∈ G, ∀ w, ∀ r ∈ Ioc 0 R, r ≤ 1 → ∀ L ∈ Icc U.Llo U.Lhi,
      PhysicalJets J U w r L K D P := by
  obtain ⟨D₀,d₀,tay⟩ := box.stage_taylor hΩ hn
  obtain ⟨D,d1,rates⟩ := uniform_rate_derivative hΩ hn box.field
  obtain ⟨P,P0,hess⟩ := uniform_rate_hessian_lipschitz hΩ hn box.field
  refine ⟨max D₀ D,d₀.trans (le_max_left ..),P,P0,?_⟩
  intro J hj w r hr r1 L hl
  let taylor := tay J hj w r hr r1 L hl
  obtain ⟨reg,_,lip⟩ := rates J hj
  have bp := box.field.radius_pos
  have kp := zero_le_one.trans box.field.bound_one
  have r2 : r^2 ≤ 1 := pow_le_one₀ hr.1.le r1
  let x := fun p : Plane => (p,r^2,r^2*L)
  let S := closedBall (0:Plane × Plane) (3*b/4)
  let V := physicalRates J
  let A := fderiv ℝ V
  let H := fderiv ℝ A
  have room (p : Plane) (hp : p ∈ U.stageRegion) : ‖x p‖ < 3*b/4 := by
    have par := box.params r hr L hl _ hp
    refine lt_of_le_of_lt (norm_prod_le_iff.mpr ⟨box.stage p hp,norm_prod_le_iff.mpr
      ⟨?_,par.2⟩⟩) (by linarith only [bp])
    change |r^2| ≤ _; rw [abs_of_nonneg (sq_nonneg r)]; exact par.1
  have near (p : Plane) (hp : p ∈ U.stageRegion) : x p ∈ S :=
    mem_closedBall_zero_iff.mpr (room p hp).le
  have diff (p q : Plane) : x q-x p = (q-p,(0:Plane)) := by simp [x,Prod.mk_sub_mk]
  have dist (p q : Plane) : ‖x q-x p‖ = ‖q-p‖ := by rw [diff]; simp [Prod.norm_def]
  have hlip (z) (hz : z ∈ S) (u) (hu : u ∈ S) : ‖H u-H z‖ ≤ P*‖u-z‖ := by
    have pos := mul_nonneg P0 (norm_nonneg (u-z))
    apply ContinuousLinearMap.opNorm_le_bound _ pos
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg pos (norm_nonneg a))
    intro c
    have e := hess J hj u z (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hz) a c
    rw [SecondVariation.apply_eq,SecondVariation.apply_eq] at e
    exact e
  have DL : D ≤ max D₀ D := le_max_right ..
  refine ⟨⟨taylor.value,taylor.jac,fun p hp q hq => (taylor.rem p hp q hq).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))⟩,?_,?_,?_,?_,?_⟩
  · intro p hp q hq
    have room' (u) (hu : u ∈ U.stageRegion) : ‖coords u (r^2) (r^2*L)‖ ≤ b := by
      have par := box.params r hr L hl u hu
      have hb : b/2 ≤ b := by linarith only [bp]
      exact coords_le ((box.stage _ hu).trans hb)
        (by rw [abs_of_nonneg (sq_nonneg r)]; exact par.1.trans hb) (par.2.trans hb)
    have dl := box.field.lipschitz J hj p q _ _ _ _ (room' p hp) (room' q hq)
    rw [coords_sub,sub_self,sub_self] at dl
    have e := (physicalOutput_bound w r2 _).trans (dl.trans
      (mul_le_mul_of_nonneg_left (coords_le le_rfl (by simp) (by simp)) kp))
    rw [map_sub] at e
    exact e
  · intro p hp q hq
    have e := (readJac_bound w r2 _).trans (lip _ _ (room p hp).le (room q hq).le)
    rw [map_sub,dist] at e
    exact e.trans (mul_le_mul_of_nonneg_right DL (norm_nonneg _))
  · intro p hp
    refine (readSecond_bound w r2 _).trans (le_trans ?_ DL)
    apply norm_fderiv_le_of_lip' ℝ (zero_le_one.trans d1)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (room p hp)] with y hy
    exact lip y _ hy.le (room p hp).le
  · intro p hp q hq
    have e := (readSecond_bound w r2 _).trans (hlip _ (near q hq) _ (near p hp))
    rw [map_sub (readSecond w r) (H (x p)) (H (x q)),dist] at e
    exact e
  intro p hp q hq
  have err := cubic_remainder_segment (f := V) (convex_closedBall (0:Plane × Plane) (3*b/4)) P0
    (fun z hz => (reg z ((mem_closedBall_zero_iff.mp hz).trans (by linarith only [bp]))).of_le
      (by decide)) hlip (near p hp) (near q hq)
  rw [dist,diff] at err
  have e := (physicalOutput_bound w r2 _).trans err
  rw [map_sub,map_sub,map_sub,map_smul] at e
  exact e


end
end RKPilot.SmallStep.CompactFold.CommonGeometry

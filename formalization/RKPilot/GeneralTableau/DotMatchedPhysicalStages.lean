module
public import RKPilot.GeneralTableau.DotMatchedNormal
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.StageMap

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

def physicalOutput (w : Wing) (r : ℝ) : Plane →L[ℝ] Plane :=
  outward w • ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((r^2) • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem physicalOutput_bound (w : Wing) (r2 : r^2 ≤ 1) (v : Plane) :
    ‖physicalOutput w r v‖ ≤ ‖v‖ := by
  change ‖outward w • ((v.1,r^2*v.2):Plane)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,outward_abs,one_mul]
  refine norm_prod_le_iff.mpr ⟨norm_fst_le v,?_⟩
  change |r^2*v.2| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
  exact (mul_le_of_le_one_left (abs_nonneg _) r2).trans (norm_snd_le v)

def physicalField (J : Data ρ) (w : Wing) (r L : ℝ) (p : Plane) : Plane :=
  outward w • vector J (r^2) (r^2*L) p

def physicalJac (J : Data ρ) (w : Wing) (r L : ℝ) (p : Plane) : Plane →L[ℝ] Plane :=
  (physicalOutput w r).comp
    ((fderiv ℝ (physicalRates J) (p,r^2,r^2*L)).comp (ContinuousLinearMap.inl ℝ Plane Plane))

structure StageTaylor (J : Data ρ) (U : Uniform) (w : Wing) (r L K D : ℝ) : Prop where
  value : ∀ p ∈ U.stageRegion, ‖physicalField J w r L p‖ ≤ K
  jac : ∀ p ∈ U.stageRegion, ‖physicalJac J w r L p‖ ≤ K
  rem : ∀ p ∈ U.stageRegion, ∀ q ∈ U.stageRegion,
    ‖physicalField J w r L q-physicalField J w r L p-physicalJac J w r L p (q-p)‖ ≤ D*‖q-p‖^2

theorem PhysicalBox.stage_taylor (box : PhysicalBox Ω G U φ R b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ D ≥ (1:ℝ), ∀ J ∈ G, ∀ w, ∀ r ∈ Ioc 0 R, r ≤ 1 → ∀ L ∈ Icc U.Llo U.Lhi,
      StageTaylor J U w r L K D := by
  obtain ⟨D,D1,rates⟩ := uniform_rate_derivative hΩ hn box.field
  refine ⟨D,D1,?_⟩
  intro J hj w r hr r1 L hl
  obtain ⟨reg,bound,lip⟩ := rates J hj
  have bp := box.field.radius_pos
  have kp := zero_le_one.trans box.field.bound_one
  have r2 : r^2 ≤ 1 := pow_le_one₀ hr.1.le r1
  let x := fun p : Plane => (p,r^2,r^2*L)
  have room (p : Plane) (hp : p ∈ U.stageRegion) : ‖x p‖ ≤ b/2 := by
    have par := box.params r hr L hl p hp
    exact norm_prod_le_iff.mpr ⟨box.stage p hp,norm_prod_le_iff.mpr
      ⟨by change |r^2| ≤ _; rw [abs_of_nonneg (sq_nonneg r)]; exact par.1,par.2⟩⟩
  have tr := physicalOutput_bound w r2
  have half : b/2 ≤ b := by linarith only [bp]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have par := box.params r hr L hl p hp
    exact (tr _).trans (box.field.bounded J hj p (r^2) (r^2*L)
      (coords_le ((box.stage p hp).trans half) (by rw [abs_of_nonneg (sq_nonneg r)]; exact par.1.trans half)
        (par.2.trans half)))
  · intro p hp
    apply ContinuousLinearMap.opNorm_le_bound _ kp
    intro v
    have bd := bound (x p) ((room p hp).trans_lt (by linarith only [bp]))
    exact (tr _).trans (((fderiv ℝ (physicalRates J) (x p)).le_of_opNorm_le bd (v,0)).trans_eq
      (by simp [Prod.norm_def]))
  intro p hp q hq
  let S := closedBall (0:Plane × Plane) (3*b/4)
  have onS (p) (hp : p ∈ U.stageRegion) : x p ∈ S :=
    mem_closedBall_zero_iff.mpr ((room p hp).trans (by linarith only [bp]))
  have err := vector_quadratic_remainder (V := physicalRates J) (D := fderiv ℝ (physicalRates J))
    (convex_closedBall (0:Plane × Plane) (3*b/4)) (zero_le_one.trans D1)
    (fun z hz => ((reg z ((mem_closedBall_zero_iff.mp hz).trans
      (by linarith only [bp]))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz y hy => lip y z (mem_closedBall_zero_iff.mp hy) (mem_closedBall_zero_iff.mp hz))
    (onS p hp) (onS q hq)
  have sub : x q-x p = (q-p,(0:Plane)) := by simp [x,Prod.mk_sub_mk]
  rw [sub,show ‖(q-p,(0:Plane))‖ = ‖q-p‖ by simp [Prod.norm_def]] at err
  have res := (tr _).trans err
  rw [map_sub,map_sub] at res
  exact res

theorem physical_stage_read {n : ℕ} {T : Table n} {p q : Plane} {h : ℝ}
    (hp : 0 < h)
    (br : branch T (vector J (r^2) (r^2*L)) U.stageRegion (outward w) h p q) :
    ∃ Z, (∀ i, Z i ∈ U.stageRegion) ∧ Stages T.1 (physicalField J w r L) h p Z ∧
      q = stepOutput T.2.1 (physicalField J w r L) h p Z := by
  obtain ⟨S,_,_,st,out⟩ := br
  obtain ⟨eq,room,_⟩ := st h ⟨hp.le,le_rfl⟩
  have read (a : Fin n → ℝ) :
      h • (∑ j, a j • physicalField J w r L (S h j)) =
      (outward w*h) • (∑ j, a j • vector J (r^2) (r^2*L) (S h j)) := by
    simp only [physicalField,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show h*(a i*outward w)=outward w*h*a i by ring]
  refine ⟨S h,room,?_,?_⟩
  · intro i
    rw [read]; exact eq i
  · rw [stepOutput,read]; exact out


def physicalTrapBudget (B K D : ℝ) := trapezoidBudget B (B*K) D

def physicalSpeedBudget (B K D : ℝ) := K*(B*K)+D*(B*K)^2

/-- The actual continued RK stages, with either sign and signed weights.
The last estimate controls the physical fast divisor in the cross term. -/
theorem StageTaylor.trap {n : ℕ} {T : Table n} {p q : Plane} {h B D : ℝ}
    (tay : StageTaylor J U w r L K D) (K0 : 0 ≤ K) (B1 : 1 ≤ B) (D0 : 0 ≤ D)
    (ord : orderTwo T) (row : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (hp : 0 < h) (h1 : h ≤ 1) (ps : p ∈ U.stageRegion) (qs : q ∈ U.stageRegion)
    (br : branch T (vector J (r^2) (r^2*L)) U.stageRegion (outward w) h p q) :
    let V := physicalField J w r L
    ‖q-p-(h/2) • (V p+V q)‖ ≤ physicalTrapBudget B K D*h^3 ∧
    ‖V q-V p‖ ≤ physicalSpeedBudget B K D*h := by
  obtain ⟨Z,room,eq,out⟩ := physical_stage_read hp br
  let V := physicalField J w r L
  have B0 := zero_le_one.trans B1
  have u0 := mul_nonneg B0 K0
  have move (a : Fin n → ℝ) (ha : ∑ i, |a i| ≤ B) :
      ‖p+h • (∑ i, a i • V (Z i))-p‖ ≤ B*K*h := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm _ h]
    exact mul_le_mul_of_nonneg_left (weighted_sum _ _ ha K0 (fun i => tay.value _ (room i))) hp.le
  have mq : ‖q-p‖ ≤ B*K*h := by rw [out]; exact move _ wt
  have bound := tay.jac p ps
  have rem := tay.rem p ps q qs
  refine ⟨rk_trapezoid_defect (T := T) ord hp.le h1 B0 u0 D0 row wt eq out
    (bound.trans (le_mul_of_one_le_left K0 B1)) (fun i => by rw [eq i]; exact move _ (row i))
    mq (fun i => tay.rem p ps _ (room i)) rem,?_⟩
  let A := physicalJac J w r L p
  calc ‖V q-V p‖
    _ ≤ ‖A (q-p)‖+‖V q-V p-A (q-p)‖ := by
      rw [norm_sub_rev (V q-V p)]
      exact norm_le_norm_add_norm_sub _ _
    _ ≤ K*(B*K*h)+D*(B*K*h)^2 := add_le_add
      ((A.le_of_opNorm_le bound _).trans (mul_le_mul_of_nonneg_left mq K0))
      (rem.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) mq 2) D0))
    _ ≤ physicalSpeedBudget B K D*h := by
      unfold physicalSpeedBudget
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le h1)
        (show 0 ≤ D*(B*K)^2 by positivity)]

theorem StageTaylor.endpoint {n : ℕ} {T : Table n} {h B D : ℝ}
    (tay : StageTaylor J U w r L K D) (K0 : 0 ≤ K) (B1 : 1 ≤ B) (D0 : 0 ≤ D)
    (ord : orderTwo T) (row : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (hp : 0 < h) (h1 : h ≤ 1) (ps : tracePoint m w L t ∈ U.stageRegion)
    (qs : tracePoint m w L s ∈ U.stageRegion)
    (br : branch T (vector J (r^2) (r^2*L)) U.stageRegion (outward w) h
      (tracePoint m w L t) (tracePoint m w L s)) :
    let V := traceRate J w r L m
    |s-t-h/2*((V t).1+(V s).1)| ≤ physicalTrapBudget B K D*h^3 ∧
    |traceY m w L s-traceY m w L t-h/2*(outward w*(V t).2+outward w*(V s).2)| ≤
      physicalTrapBudget B K D*h^3 ∧
    |(V s).1-(V t).1| ≤ physicalSpeedBudget B K D*h := by
  obtain ⟨e,g⟩ := tay.trap K0 B1 D0 ord row wt hp h1 ps qs br
  let V := traceRate J w r L m
  have ex := (norm_fst_le _).trans e
  have ax := (norm_fst_le _).trans g
  change |outward w*s-outward w*t-h/2*(outward w*(V t).1+outward w*(V s).1)| ≤ _ at ex
  change |outward w*(V s).1-outward w*(V t).1| ≤ _ at ax
  rw [show outward w*s-outward w*t-h/2*(outward w*(V t).1+outward w*(V s).1) =
    outward w*(s-t-h/2*((V t).1+(V s).1)) by ring,abs_mul,outward_abs,one_mul] at ex
  rw [← mul_sub,abs_mul,outward_abs,one_mul] at ax
  exact ⟨ex,(norm_snd_le _).trans e,ax⟩


end
end RKPilot.SmallStep.CompactFold.CommonGeometry

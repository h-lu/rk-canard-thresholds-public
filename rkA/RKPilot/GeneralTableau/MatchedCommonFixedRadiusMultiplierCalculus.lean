module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusFibreColumn

/-! R37. The scalar estimates below are used on the actual moving
detuning germs. They keep a derivative witness with each estimate:
in particular a value inequality alone never supplies a column. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

structure DetuningJetBound (I : Set ℝ) (L C : ℝ) (f : ℝ→ℝ) : Prop where
  column : HasDerivWithinAt f (derivWithin f I L) I L
  value : |f L|≤C
  rate : |derivWithin f I L|≤C

theorem DetuningJetBound.nonneg {I : Set ℝ} {L C : ℝ} {f : ℝ→ℝ}
    (b : DetuningJetBound I L C f) : 0≤C :=
  (abs_nonneg _).trans b.value

theorem DetuningJetBound.mono {I : Set ℝ} {L C D : ℝ} {f : ℝ→ℝ}
    (b : DetuningJetBound I L C f) (le : C≤D) : DetuningJetBound I L D f :=
  ⟨b.column,b.value.trans le,b.rate.trans le⟩

theorem DetuningJetBound.congr {I : Set ℝ} {L C : ℝ} {f g : ℝ→ℝ}
    (b : DetuningJetBound I L C f) (hl : L∈I) (same : g=ᶠ[𝓝[I] L] f) :
    DetuningJetBound I L C g := by
  have eq := same.eq_of_nhdsWithin hl
  have d := same.derivWithin_eq eq
  refine ⟨?_,by rw [eq]; exact b.value,by rw [d]; exact b.rate⟩
  rw [d]
  exact b.column.congr_of_eventuallyEq same eq

theorem DetuningJetBound.const {I : Set ℝ} {L : ℝ} (uid : UniqueDiffWithinAt ℝ I L) (a : ℝ) :
    DetuningJetBound I L |a| (fun _=>a) := by
  have d := hasDerivWithinAt_const L I a
  refine ⟨?_,le_rfl,?_⟩
  · rw [d.derivWithin uid]; exact d
  · rw [d.derivWithin uid,abs_zero]; exact abs_nonneg _

theorem DetuningJetBound.add {I : Set ℝ} {L A B : ℝ} {f g : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (a : DetuningJetBound I L A f) (b : DetuningJetBound I L B g) :
    DetuningJetBound I L (A+B) (fun l=>f l+g l) := by
  have d : HasDerivWithinAt (fun l=>f l+g l) (derivWithin f I L+derivWithin g I L) I L := a.column.add b.column
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,(abs_add_le ..).trans (add_le_add a.value b.value),?_⟩
  rw [d.derivWithin uid]
  exact (abs_add_le ..).trans (add_le_add a.rate b.rate)

theorem DetuningJetBound.sub {I : Set ℝ} {L A B : ℝ} {f g : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (a : DetuningJetBound I L A f) (b : DetuningJetBound I L B g) :
    DetuningJetBound I L (A+B) (fun l=>f l-g l) := by
  have d : HasDerivWithinAt (fun l=>f l-g l) (derivWithin f I L-derivWithin g I L) I L := a.column.sub b.column
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,(abs_sub ..).trans (add_le_add a.value b.value),?_⟩
  rw [d.derivWithin uid]
  exact (abs_sub ..).trans (add_le_add a.rate b.rate)

theorem DetuningJetBound.const_mul {I : Set ℝ} {L A : ℝ} {f : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (a : DetuningJetBound I L A f) (c : ℝ) :
    DetuningJetBound I L (|c| * A) (fun l=>c*f l) := by
  have d := a.column.const_mul c
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left a.value (abs_nonneg _)
  · rw [d.derivWithin uid,abs_mul]; exact mul_le_mul_of_nonneg_left a.rate (abs_nonneg _)

theorem DetuningJetBound.mul {I : Set ℝ} {L A B : ℝ} {f g : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (a : DetuningJetBound I L A f) (b : DetuningJetBound I L B g) :
    DetuningJetBound I L (2*A*B) (fun l=>f l*g l) := by
  have d : HasDerivWithinAt (fun l=>f l*g l) (derivWithin f I L*g L+f L*derivWithin g I L) I L := a.column.mul b.column
  have A0 := a.nonneg
  have B0 := b.nonneg
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul a.value b.value (abs_nonneg _) A0).trans (by nlinarith only [mul_nonneg A0 B0])
  · rw [d.derivWithin uid]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    have e := mul_le_mul a.rate b.value (abs_nonneg _) A0
    have e' := mul_le_mul a.value b.rate (abs_nonneg _) A0
    linarith only [e,e']

/-- The denominator bound is at the actual parameter. The quotient
derivative is justified by the two genuine within-interval columns. -/
theorem DetuningJetBound.div {I : Set ℝ} {L A B m : ℝ} {f g : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (a : DetuningJetBound I L A f) (b : DetuningJetBound I L B g)
    (mp : 0<m) (lower : m≤|g L|) :
    DetuningJetBound I L ((1/m+2*B/m^2)*A) (fun l=>f l/g l) := by
  have gp := mp.trans_le lower
  have ne : g L≠0 := abs_pos.mp gp
  have d : HasDerivWithinAt (fun l=>f l/g l) ((derivWithin f I L*g L-f L*derivWithin g I L)/(g L)^2) I L := a.column.div b.column ne
  have A0 := a.nonneg
  have B0 := b.nonneg
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · rw [abs_div]
    have e := div_le_div_of_nonneg_right a.value gp.le
    have e' := div_le_div_of_nonneg_left A0 mp lower
    refine (e.trans e').trans ?_
    rw [add_mul,one_div_mul_eq_div]
    exact le_add_of_nonneg_right (by positivity)
  · rw [d.derivWithin uid,abs_div,abs_of_nonneg (sq_nonneg (g L))]
    have n : |derivWithin f I L*g L-f L*derivWithin g I L|≤2*A*B := by
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_mul]
      have e := mul_le_mul a.rate b.value (abs_nonneg _) A0
      have e' := mul_le_mul a.value b.rate (abs_nonneg _) A0
      linarith only [e,e']
    have den : m^2≤(g L)^2 := by rw [←sq_abs (g L)]; exact pow_le_pow_left₀ mp.le lower 2
    have n0 : 0≤2*A*B := by positivity
    have e := (div_le_div_of_nonneg_right n (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left n0 (sq_pos_of_pos mp) den)
    refine e.trans ?_
    rw [add_mul]
    have eq : 2*A*B/m^2=(2*B/m^2)*A := by ring
    rw [eq]
    exact le_add_of_nonneg_left (by positivity)

theorem DetuningJetBound.exp_linear_error {I : Set ℝ} {L H B : ℝ} {t : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (_H0 : 0≤H) (H1 : H≤1)
    (b : DetuningJetBound I L (B*H) t) (B0 : 0≤B) :
    DetuningJetBound I L (Real.exp B*B^2*H^2) (fun l=>Real.exp (-t l)-(1-t l)) := by
  let R := fun u : ℝ=>Real.exp (-u)-(1-u)
  have db (u : ℝ) : HasDerivAt R (1-Real.exp (-u)) u := by
    have d := ((hasDerivAt_id' u).neg.exp).sub ((hasDerivAt_id' u).const_sub 1)
    convert d using 1; simp; ring
  have bound (u : ℝ) (hu : u∈uIcc 0 (t L)) : |1-Real.exp (-u)|≤Real.exp B*(B*H) := by
    have uB : |u|≤|t L| := by simpa using abs_sub_left_of_mem_uIcc hu
    have uLe : -u≤B := (neg_le_abs u).trans (uB.trans (b.value.trans (mul_le_of_le_one_right B0 H1)))
    have e := exp_endpoint_difference (Real.exp_le_exp.mpr (show (0:ℝ)≤B from B0))
      (Real.exp_le_exp.mpr uLe)
    rw [Real.exp_zero,zero_sub,abs_neg,abs_neg] at e
    exact e.trans (mul_le_mul_of_nonneg_left (uB.trans b.value) (Real.exp_pos _).le)
  have d0 : R 0=0 := by simp [R]
  have dR := (convex_uIcc (0:ℝ) (t L)).norm_image_sub_le_of_norm_deriv_le
    (fun u _=>(db u).differentiableAt)
    (fun u hu=>by rw [(db u).deriv,Real.norm_eq_abs]; exact bound u hu) left_mem_uIcc right_mem_uIcc
  have vR : |R (t L)|≤Real.exp B*B^2*H^2 := by
    rw [d0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at dR
    exact dR.trans ((mul_le_mul_of_nonneg_left b.value (by positivity)).trans_eq (by ring))
  have d : HasDerivWithinAt (fun l=>Real.exp (-t l)-(1-t l)) ((1-Real.exp (-t L))*derivWithin t I L) I L :=
    (db (t L)).comp_hasDerivWithinAt L b.column
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,vR,?_⟩
  rw [d.derivWithin uid,abs_mul]
  exact (mul_le_mul (bound (t L) right_mem_uIcc) b.rate (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.JointCutoff

/-! Scalar inversion after prescribing the target of the fixed-height base map. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Filter Physical
open scoped Topology ContDiff
noncomputable section

def reducedNormal (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (y : Plane) (v : ℝ) :=
  P ((E v).symm y) v

/-- The same normal lower bound controls every target, including targets in the taper. -/
structure reducedFiber (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ)
    (A m k b d : ℝ) : Prop where
  base_motion : ∀ y u v, ‖(E v).symm y-(E u).symm y‖ ≤ 2*k*|v-u|
  lower : ∀ y u v, u ≤ v → (1-d-2*b*k)*(v-u) ≤ reducedNormal E P y v-reducedNormal E P y u
  margin : 1/2 ≤ 1-d-2*b*k
  strictMono : ∀ y, StrictMono (reducedNormal E P y)
  affine : ∀ y u v, (∀ t ∈ uIcc u v, A+1/2 ≤ |t|) →
    reducedNormal E P y v-reducedNormal E P y u = m*(v-u)
  onto : ∀ y, Function.Surjective (reducedNormal E P y)

theorem normal_increment_secant {P : ℝ → ℝ} {h κ : ℝ}
    (reg : Differentiable ℝ P) (bounds : ∀ t, deriv P t ∈ Icc (1-3*h) (1-κ*h))
    (hp : 0 ≤ h) (kp : 0 ≤ κ) (v u : ℝ) :
    |(P v-v)-(P u-u)| ≤ 3*h*|v-u| := by
  apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (f := fun t => P t-t) (fun t _ => (reg t).sub differentiableAt_id) _ (mem_univ u) (mem_univ v)
  intro t _
  rw [((reg t).hasDerivAt.fun_sub (hasDerivAt_id' t)).deriv,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(bounds t).1],by linarith [(bounds t).2,mul_nonneg kp hp]⟩

private theorem onto_of_affine_tails {f : ℝ → ℝ} {a m : ℝ} (cont : Continuous f)
    (ap : 0 ≤ a) (mp : 0 < m)
    (tail : ∀ u v, (∀ t ∈ uIcc u v, a ≤ |t|) → f v-f u = m*(v-u)) :
    Function.Surjective f := by
  intro b
  let l := |b-f (-a)|/m
  let r := |b-f a|/m
  have lp : 0 ≤ l := by dsimp [l]; positivity
  have rp : 0 ≤ r := by dsimp [r]; positivity
  have lmul : m*l = |b-f (-a)| := by dsimp [l]; field_simp
  have rmul : m*r = |b-f a| := by dsimp [r]; field_simp
  have left := tail (-a-l) (-a) (by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    rw [abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2])
  have right := tail a (a+r) (by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact ht.1)
  obtain ⟨t,_,hit⟩ := intermediate_value_Icc (show -a-l ≤ a+r by linarith) cont.continuousOn
    (show b ∈ Icc (f (-a-l)) (f (a+r)) from
      ⟨by linarith only [left,lmul,neg_abs_le (b-f (-a))],
       by linarith only [right,rmul,le_abs_self (b-f a)]⟩)
  exact ⟨t,hit⟩

/-- First pull the base back at the unknown height, then solve one scalar
equation. The loss in its lower slope is at most twice the product of the
two off-diagonal bounds. The exact affine tails give surjectivity. -/
theorem invert_reduced_normal {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {A k b d m : ℝ}
    (kp : 0 ≤ k) (kh : k ≤ 1/2) (bp : 0 ≤ b)
    (margin : 1/2 ≤ 1-d-2*b*k) (a1 : 1 ≤ A) (mp : 0 < m)
    (inv : ∀ t y z, (1-k)*‖(E t).symm y-(E t).symm z‖ ≤ ‖y-z‖)
    (height : ∀ z v u, ‖E v z-E u z‖ ≤ k*|v-u|)
    (base : ∀ v z y, |P z v-P y v| ≤ b*‖z-y‖)
    (normal : ∀ z v u, |(P z v-v)-(P z u-u)| ≤ d*|v-u|)
    (cont : Continuous (fun s : Plane × ℝ => P s.1 s.2))
    (tail : ∀ t, A+1/2 ≤ |t| → (∀ z, E t z = z) ∧ ∀ z, HasDerivAt (P z) m t) :
    reducedFiber E P A m k b d := by
  have motion (y : Plane) (u v : ℝ) : ‖(E v).symm y-(E u).symm y‖ ≤ 2*k*|v-u| := by
    have i := inv u (E u ((E v).symm y)) y
    rw [(E u).symm_apply_apply] at i
    have j := height ((E v).symm y) u v
    rw [(E v).apply_symm_apply,abs_sub_comm u v] at j
    linarith only [i,j,mul_nonneg (sub_nonneg.mpr kh) (norm_nonneg ((E v).symm y-(E u).symm y))]
  have lower (y : Plane) (u v : ℝ) (huv : u ≤ v) :
      (1-d-2*b*k)*(v-u) ≤ reducedNormal E P y v-reducedNormal E P y u := by
    have h₁ := (abs_le.mp (normal ((E u).symm y) v u)).1
    have h₂ := (abs_le.mp ((base v ((E v).symm y) ((E u).symm y)).trans
      (mul_le_mul_of_nonneg_left (motion y u v) bp))).1
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h₁ h₂
    unfold reducedNormal
    linarith only [h₁,h₂]
  have affine (y : Plane) (u v : ℝ) (ht : ∀ t ∈ uIcc u v, A+1/2 ≤ |t|) :
      reducedNormal E P y v-reducedNormal E P y u = m*(v-u) := by
    have eq (t : ℝ) (ht' : t ∈ uIcc u v) : (E t).symm y = y :=
      ((tail t (ht t ht')).1 ((E t).symm y)).symm.trans ((E t).apply_symm_apply y)
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht' => (tail t (ht t ht')).2 y) (intervalIntegrable_const (c := m))
    simpa [reducedNormal,eq v right_mem_uIcc,eq u left_mem_uIcc,mul_comm] using ft.symm
  refine ⟨motion,lower,margin,?_,affine,?_⟩
  · intro y u v huv
    have pos := mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) margin) (sub_pos.mpr huv)
    linarith only [pos,lower y u v huv.le]
  · intro y
    have lip : LipschitzWith ⟨2*k,by positivity⟩ (fun v => (E v).symm y) :=
      LipschitzWith.of_dist_le_mul fun v u => by
        change dist _ _ ≤ (2*k)*dist v u
        simpa only [dist_eq_norm,Real.norm_eq_abs] using motion y u v
    exact onto_of_affine_tails (cont.comp (lip.continuous.prodMk continuous_id)) (by linarith)
      mp (affine y)

/-- Both inverse equations follow from the target-base scalar solve. -/
theorem reducedFiber.bijective {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {A m k b d : ℝ}
    (r : reducedFiber E P A m k b d) :
    Function.Bijective (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)) := by
  constructor
  · rintro ⟨z,v⟩ ⟨x,u⟩ eq
    obtain ⟨ex,ep⟩ := Prod.mk.inj eq
    have red : reducedNormal E P (E v z) v = reducedNormal E P (E v z) u := by
      unfold reducedNormal
      rw [(E v).symm_apply_apply,ex,(E u).symm_apply_apply]
      exact ep
    have vu := (r.strictMono (E v z)).injective red
    subst u
    exact Prod.ext ((E v).injective ex) rfl
  · rintro ⟨y,s⟩
    obtain ⟨v,hv⟩ := r.onto y s
    exact ⟨((E v).symm y,v),Prod.ext ((E v).apply_symm_apply y) hv⟩

end
end RKPilot.SmallStep.CompactFold

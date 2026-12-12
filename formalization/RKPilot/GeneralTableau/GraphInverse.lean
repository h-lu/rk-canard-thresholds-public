module
public import RKPilot.GeneralTableau.CoupledInverse

/-! The graph-dependent base and the one-step estimates in the proof of Lemma S2.2. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Filter Physical
open scoped ContDiff
noncomputable section

/-- Joint slope in the physical base variables (abscissa and detuning). -/
def graphSlope (ℓ : ℝ) (S : Plane → ℝ) : Prop :=
  ∀ z x, |S z-S x| ≤ ℓ*‖z-x‖

/-- The two columns of the base increment and of the full normal output. -/
structure GraphBlocks (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (k b m : ℝ) : Prop where
  base : ∀ v z x, ‖(E v z-z)-(E v x-x)‖ ≤ k*‖z-x‖
  height : ∀ z v u, ‖E v z-E u z‖ ≤ k*|v-u|
  normalBase : ∀ v z x, |P z v-P x v| ≤ b*‖z-x‖
  normalHeight : ∀ z v u, |P z v-P z u| ≤ m*|v-u|

variable {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {k b m ℓ : ℝ}
variable {S Q : Plane → ℝ} {e f : Plane ≃ₜ Plane}

def baseOnGraph (E : ℝ → Plane ≃ₜ Plane) (S : Plane → ℝ) (z : Plane) := E (S z) z

/-- Both inverse identities are supplied by the homeomorphism. The lower
secant keeps the loss from the graph's slope, also for nonsmooth graphs. -/
structure GraphInverse (E : ℝ → Plane ≃ₜ Plane) (S : Plane → ℝ) (loss : ℝ)
    (e : Plane ≃ₜ Plane) : Prop where
  forward : ∀ z, e z = baseOnGraph E S z
  increment : ∀ z x, ‖(e z-z)-(e x-x)‖ ≤ loss*‖z-x‖
  lower : ∀ y t, (1-loss)*‖e.symm y-e.symm t‖ ≤ ‖y-t‖

theorem GraphBlocks.invert (B : GraphBlocks E P k b m) (kp : 0 ≤ k) (lp : 0 ≤ ℓ)
    (small : k*(1+ℓ) < 1) (slope : graphSlope ℓ S) :
    ∃ e, GraphInverse E S (k*(1+ℓ)) e := by
  let T := baseOnGraph E S
  have inc (z x : Plane) : ‖(T z-z)-(T x-x)‖ ≤ k*(1+ℓ)*‖z-x‖ := by
    have tri := norm_sub_le_norm_sub_add_norm_sub (T z-z) (E (S z) x-x) (T x-x)
    rw [sub_sub_sub_cancel_right] at tri
    have move := (B.height x (S z) (S x)).trans (mul_le_mul_of_nonneg_left (slope z x) kp)
    exact tri.trans ((add_le_add (B.base (S z) z x) move).trans_eq (by ring))
  let idL := ContinuousLinearEquiv.refl ℝ Plane
  have approx : ApproximatesLinearOn T (idL : Plane →L[ℝ] Plane) univ ⟨k*(1+ℓ),by positivity⟩ := by
    intro z _ x _
    change ‖T z-T x-(z-x)‖ ≤ k*(1+ℓ)*‖z-x‖
    simpa only [show T z-T x-(z-x) = (T z-z)-(T x-x) by abel] using inc z x
  let e := approx.toHomeomorph T (f' := idL) (Or.inr (by
    simp only [idL,ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id,inv_one]
    exact_mod_cast small))
  refine ⟨e,fun _ => rfl,inc,?_⟩
  intro y t
  let z := e.symm y
  let x := e.symm t
  have eq : z-x = (e z-e x)-((e z-z)-(e x-x)) := by abel
  have tri := norm_sub_le (e z-e x) ((e z-z)-(e x-x))
  rw [← eq,show e z = y from e.apply_symm_apply y,show e x = t from e.apply_symm_apply t] at tri
  have bd : ‖(y-z)-(t-x)‖ ≤ k*(1+ℓ)*‖z-x‖ := by
    have bound : ‖(e z-z)-(e x-x)‖ ≤ k*(1+ℓ)*‖z-x‖ := inc z x
    rwa [show e z = y from e.apply_symm_apply y,show e x = t from e.apply_symm_apply t] at bound
  linarith only [tri,bd]

/-- Variation of the predecessor at a common target, allowing different graphs. -/
theorem GraphInverse.compare {loss loss' : ℝ} (s : GraphInverse E S loss e)
    (t : GraphInverse E Q loss' f) (B : GraphBlocks E P k b m) (y : Plane) :
    (1-loss)*‖e.symm y-f.symm y‖ ≤ k*|Q (f.symm y)-S (f.symm y)| := by
  have lo := s.lower y (e (f.symm y))
  rw [e.symm_apply_apply] at lo
  have h := B.height (f.symm y) (Q (f.symm y)) (S (f.symm y))
  change ‖baseOnGraph E Q _-baseOnGraph E S _‖ ≤ _ at h
  rw [← t.forward,← s.forward,f.apply_symm_apply] at h
  exact lo.trans h

/-- The inverse increment is Lipschitz of order hν, even for a test graph
without derivatives. For a differentiable inverse this controls DD_S − I. -/
theorem GraphInverse.inverse_increment {u : ℝ} (s : GraphInverse E S u e) (up : 0 ≤ u)
    (small : u ≤ 1/2) (y t : Plane) :
    ‖(e.symm y-y)-(e.symm t-t)‖ ≤ 2*u*‖y-t‖ := by
  have inv := s.lower y t
  have two : ‖e.symm y-e.symm t‖ ≤ 2*‖y-t‖ := by
    linarith only [inv,mul_nonneg (sub_nonneg.mpr small) (norm_nonneg (e.symm y-e.symm t))]
  have inc := s.increment (e.symm y) (e.symm t)
  rw [e.apply_symm_apply,e.apply_symm_apply] at inc
  rw [show (e.symm y-y)-(e.symm t-t) = -((y-e.symm y)-(t-e.symm t)) by abel,norm_neg]
  exact inc.trans ((mul_le_mul_of_nonneg_left two up).trans_eq (by ring))

theorem GraphInverse.inverse_derivative {u : ℝ} (s : GraphInverse E S u e) (up : 0 ≤ u)
    (small : u ≤ 1/2) (y : Plane) (diff : DifferentiableAt ℝ (e.symm : Plane → Plane) y) :
    ‖fderiv ℝ (e.symm : Plane → Plane) y-ContinuousLinearMap.id ℝ Plane‖ ≤ 2*u := by
  have bd := norm_fderiv_le_of_lip' ℝ (by positivity : 0 ≤ 2*u) (f := fun z : Plane => e.symm z-z)
    (Filter.Eventually.of_forall fun t => s.inverse_increment up small t y)
  change ‖fderiv ℝ (fun t : Plane => e.symm t-id t) y‖ ≤ 2*u at bd
  rwa [fderiv_fun_sub diff differentiableAt_id,fderiv_id] at bd

/-- A base translation respected by the completed map and the test graph
passes to both graph base maps, as required on a periodic lift. -/
theorem GraphInverse.translate {u : ℝ} (s : GraphInverse E S u e) (a : Plane)
    (base : ∀ v z, E v (z+a) = E v z+a) (period : ∀ z, S (z+a) = S z) :
    (∀ z, e (z+a) = e z+a) ∧ ∀ y, e.symm (y+a) = e.symm y+a := by
  have fw (z : Plane) : e (z+a) = e z+a := by simp only [s.forward,baseOnGraph,period,base]
  exact ⟨fw,fun y => e.injective (by rw [e.apply_symm_apply,fw,e.apply_symm_apply])⟩

/-- Finite or infinite smoothness of a test graph passes to its inverse base
at the same order. Only the inverse construction itself needs the slope bound. -/
theorem GraphInverse.contDiff_symm {u : ℝ} {j : ℕ∞ω} (s : GraphInverse E S u e)
    (up : 0 ≤ u) (small : u ≤ 1/2) (hj : j ≠ 0) (reg : ContDiff ℝ j (e : Plane → Plane)) :
    ContDiff ℝ j (e.symm : Plane → Plane) := by
  let inc := fun z : Plane => e z-z
  have diff : Differentiable ℝ inc := (reg.differentiable hj).sub differentiable_id
  have jac (z : Plane) : ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt e (L : Plane →L[ℝ] Plane) z := by
    have bd := norm_fderiv_le_of_lip' ℝ up (f := inc) (Filter.Eventually.of_forall fun t => s.increment t z)
    obtain ⟨L,hL,_⟩ := A06.inverse_of_half (-fderiv ℝ inc z) (by simpa using bd.trans small)
    refine ⟨L,?_⟩
    rw [hL,sub_neg_eq_add]
    exact ((hasFDerivAt_id z).add (diff z).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by change e t = t+(e t-t); abel)
  choose L hL using jac
  exact e.contDiff_symm hL reg

/-- Normal output reparametrized by the actual inverse of the base on S. -/
def imageGraph (P : Plane → ℝ → ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) (y : Plane) :=
  P (e.symm y) (S (e.symm y))

theorem imageGraph_at (z : Plane) : imageGraph P S e (e z) = P z (S z) := by
  simp only [imageGraph,e.symm_apply_apply]

theorem GraphInverse.periodic_image {u : ℝ} (s : GraphInverse E S u e) (a : Plane)
    (base : ∀ v z, E v (z+a) = E v z+a) (normal : ∀ z v, P (z+a) v = P z v)
    (period : ∀ z, S (z+a) = S z) (y : Plane) :
    imageGraph P S e (y+a) = imageGraph P S e y := by
  simp only [imageGraph,(s.translate a base period).2,period,normal]

structure GraphStep (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (k m ℓ : ℝ)
    (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  inverse : GraphInverse E S (k*(1+ℓ)) e
  slope : graphSlope ℓ (imageGraph P S e)
  vertical : ∀ z v, |P z v-imageGraph P S e (E v z)| ≤ (m+ℓ*k)*|v-S z|

/-- A sharper input slope M may be used in the normal numerator while the
inverse base still uses the common cone. This is the first-order estimate. -/
theorem GraphBlocks.image_secant (B : GraphBlocks E P k b m) (mp : 0 ≤ m)
    {M : ℝ} (slope : graphSlope M S) (e : Plane ≃ₜ Plane) (y t : Plane) :
    |imageGraph P S e y-imageGraph P S e t| ≤ (b+m*M)*‖e.symm y-e.symm t‖ := by
  let z := e.symm y
  let x := e.symm t
  calc
    |P z (S z)-P x (S x)| ≤ |P z (S z)-P x (S z)|+|P x (S z)-P x (S x)| := abs_sub_le ..
    _ ≤ b*‖z-x‖ + m*(M*‖z-x‖) := add_le_add (B.normalBase _ _ _)
      ((B.normalHeight _ _ _).trans (mul_le_mul_of_nonneg_left (slope z x) mp))
    _ = (b+m*M)*‖z-x‖ := by ring

/-- Invariance of the Lipschitz cone uses the lower base secant. Comparing
normal heights at their final bases costs ℓ times the normal-to-base block. -/
theorem GraphBlocks.regraph (B : GraphBlocks E P k b m) (kp : 0 ≤ k) (mp : 0 ≤ m)
    (lp : 0 ≤ ℓ) (small : k*(1+ℓ) < 1)
    (cone : b+m*ℓ ≤ ℓ*(1-k*(1+ℓ))) (slope : graphSlope ℓ S) :
    ∃ e, GraphStep E P k m ℓ S e := by
  obtain ⟨e,inv⟩ := B.invert kp lp small slope
  have out : graphSlope ℓ (imageGraph P S e) := by
    intro y t
    calc
      _ ≤ (b+m*ℓ)*‖e.symm y-e.symm t‖ := B.image_secant mp slope e y t
      _ ≤ (ℓ*(1-k*(1+ℓ)))*‖e.symm y-e.symm t‖ := mul_le_mul_of_nonneg_right cone (norm_nonneg _)
      _ ≤ ℓ*‖y-t‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (inv.lower y t) lp
  refine ⟨e,inv,out,?_⟩
  intro z v
  have slide := (out (e z) (E v z)).trans (mul_le_mul_of_nonneg_left
    (show ‖e z-E v z‖ ≤ k*|v-S z| by rw [inv.forward,norm_sub_rev]; exact B.height z v (S z)) lp)
  rw [imageGraph_at] at slide
  exact (abs_sub_le (P z v) (P z (S z)) _).trans
    ((add_le_add (B.normalHeight z v (S z)) slide).trans_eq (by ring))

/-- Supremum contraction follows by bounding the right hand side uniformly in
the source. The vertical estimate uses the output slope at the displaced base. -/
theorem GraphStep.compare (s : GraphStep E P k m ℓ S e) (t : GraphStep E P k m ℓ Q f) (y : Plane) :
    |imageGraph P S e y-imageGraph P Q f y| ≤ (m+ℓ*k)*|S (e.symm y)-Q (e.symm y)| := by
  have comp := t.vertical (e.symm y) (S (e.symm y))
  change |P _ _-imageGraph P Q f (baseOnGraph E S (e.symm y))| ≤ _ at comp
  rwa [← s.inverse.forward,e.apply_symm_apply] at comp

end
end RKPilot.SmallStep.CompactFold

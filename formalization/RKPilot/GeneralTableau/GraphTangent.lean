module
public import RKPilot.GeneralTableau.GraphTransform

/-! Tangent planes over the fixed Lipschitz graph of the divided collar map. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Physical BoundedContinuousFunction
open scoped BoundedContinuousFunction ContDiff
noncomputable section

/-- Lifting a base displacement to the plane with slope σ. -/
def graphPlane (σ : Plane →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ Plane).prod σ

/-- The derivative of the full map takes the source plane to the plane over
the actual graph target. This equation makes sense before S is differentiable. -/
def invariantTangent (T : Plane × ℝ → Plane) (V : Plane × ℝ → ℝ)
    (S : Plane → ℝ) (e : Plane ≃ₜ Plane) (H : Plane → Plane →L[ℝ] ℝ) : Prop :=
  ∀ z, (fderiv ℝ V (z,S z)).comp (graphPlane (H z)) =
    (H (e z)).comp ((fderiv ℝ T (z,S z)).comp (graphPlane (H z)))

namespace GraphTangent
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Apply a derivative row to a candidate tangent plane, split by input column. -/
private def row (A : Plane × ℝ →L[ℝ] Y) (σ : Plane →L[ℝ] ℝ) :=
  A.comp (ContinuousLinearMap.inl ℝ Plane ℝ) + (A.comp (ContinuousLinearMap.inr ℝ Plane ℝ)).comp σ

private theorem row_eq (A : Plane × ℝ →L[ℝ] Y) (σ : Plane →L[ℝ] ℝ) :
    row A σ = A.comp (graphPlane σ) := by
  apply ContinuousLinearMap.ext
  intro v
  change A (v,0) + A (0,σ v) = A (v,σ v)
  rw [← map_add]
  simp

private structure Columns (A : Plane × ℝ →L[ℝ] Y) (a b : ℝ) : Prop where
  base : ‖A.comp (ContinuousLinearMap.inl ℝ Plane ℝ)‖ ≤ a
  height : ‖A.comp (ContinuousLinearMap.inr ℝ Plane ℝ)‖ ≤ b

private theorem columns_of_secants {f : Plane × ℝ → Y} {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (df : Differentiable ℝ f) (base : ∀ v z x, ‖f (z,v)-f (x,v)‖ ≤ a*‖z-x‖)
    (height : ∀ z v u, ‖f (z,v)-f (z,u)‖ ≤ b*|v-u|) (z : Plane) (v : ℝ) :
    Columns (fderiv ℝ f (z,v)) a b := by
  have d := (df (z,v)).hasFDerivAt
  constructor
  · have bound := norm_fderiv_le_of_lip' ℝ ap (f := fun x => f (x,v))
      (Filter.Eventually.of_forall fun x => base v x z)
    rw [← (d.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z v)).fderiv]
    exact bound
  · have bound := norm_fderiv_le_of_lip' ℝ bp (f := fun u => f (z,u))
      (Filter.Eventually.of_forall fun u => height z u v)
    rw [← (d.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) z v)).fderiv]
    exact bound

private theorem Columns.bound {A : Plane × ℝ →L[ℝ] Y} {a b ℓ : ℝ} (c : Columns A a b)
    {σ : Plane →L[ℝ] ℝ} (s : ‖σ‖ ≤ ℓ) : ‖row A σ‖ ≤ a+b*ℓ :=
  (norm_add_le ..).trans (add_le_add c.base ((ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul c.height s (norm_nonneg _) ((norm_nonneg _).trans c.height))))

private theorem Columns.change {A : Plane × ℝ →L[ℝ] Y} {a b d : ℝ} (c : Columns A a b)
    {σ τ : Plane →L[ℝ] ℝ} (s : ‖σ-τ‖ ≤ d) : ‖row A σ-row A τ‖ ≤ b*d := by
  simp only [row,add_sub_add_left_eq_sub,← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul c.height s (norm_nonneg _) ((norm_nonneg _).trans c.height))

private theorem continuous_row {A : Plane → Plane × ℝ →L[ℝ] Y} (cA : Continuous A)
    {σ : Plane → Plane →L[ℝ] ℝ} (cσ : Continuous σ) : Continuous fun y => row (A y) (σ y) :=
  (cA.clm_comp continuous_const).add ((cA.clm_comp continuous_const).clm_comp cσ)

/-- At a given source use the source slope s in the two rows and the target
slope t to subtract the tangential base increment. -/
private def update (U : Plane × ℝ →L[ℝ] Plane) (V : Plane × ℝ →L[ℝ] ℝ)
    (s t : Plane →L[ℝ] ℝ) := row V s - t.comp (row U s)

private theorem update_bound {U : Plane × ℝ →L[ℝ] Plane} {V : Plane × ℝ →L[ℝ] ℝ}
    {k b m ℓ : ℝ} (u : Columns U k k) (v : Columns V b m)
    (cone : b+m*ℓ ≤ ℓ*(1-k*(1+ℓ))) {s t : Plane →L[ℝ] ℝ}
    (hs : ‖s‖ ≤ ℓ) (ht : ‖t‖ ≤ ℓ) : ‖update U V s t‖ ≤ ℓ := by
  have comp := (ContinuousLinearMap.opNorm_comp_le t (row U s)).trans
    (mul_le_mul ht (u.bound hs) (norm_nonneg _) ((norm_nonneg _).trans ht))
  exact (norm_sub_le ..).trans ((add_le_add (v.bound hs) comp).trans (by linarith only [cone]))

private theorem update_change {U : Plane × ℝ →L[ℝ] Plane} {V : Plane × ℝ →L[ℝ] ℝ}
    {k b m ℓ d : ℝ} (u : Columns U k k) (v : Columns V b m)
    {s t s' t' : Plane →L[ℝ] ℝ} (hs : ‖s‖ ≤ ℓ) (ht' : ‖t'‖ ≤ ℓ)
    (ds : ‖s-s'‖ ≤ d) (dt : ‖t-t'‖ ≤ d) :
    ‖update U V s t-update U V s' t'‖ ≤ (m+k*(1+ℓ)+ℓ*k)*d := by
  have changeTarget := (ContinuousLinearMap.opNorm_comp_le (t-t') (row U s)).trans
    (mul_le_mul dt (u.bound hs) (norm_nonneg _) ((norm_nonneg _).trans dt))
  have changeSource := (ContinuousLinearMap.opNorm_comp_le t' (row U s-row U s')).trans
    (mul_le_mul ht' (u.change ds) (norm_nonneg _) ((norm_nonneg _).trans ht'))
  have eq : update U V s t-update U V s' t' =
      (row V s-row V s')-((t-t').comp (row U s)+t'.comp (row U s-row U s')) := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
    unfold update
    abel
  rw [eq]
  exact (norm_sub_le ..).trans ((add_le_add (v.change ds)
    ((norm_add_le ..).trans (add_le_add changeTarget changeSource))).trans_eq (by ring))

private def sections (ℓ : ℝ) := {H : Plane →ᵇ (Plane →L[ℝ] ℝ) | ∀ z, ‖H z‖ ≤ ℓ}

private instance {ℓ : ℝ} : CompleteSpace ↥(sections ℓ) := by
  have closed : IsClosed (sections ℓ) := by
    unfold sections
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_le
      (BoundedContinuousFunction.lipschitz_eval_const z).continuous.norm continuous_const
  exact closed.isComplete.completeSpace_coe

/-- Solve the tangent equation by contraction on bounded continuous sections.
Only the two coordinate functions are differentiated. The predecessor is fixed
throughout this construction. -/
theorem exists_section {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {S : Plane → ℝ}
    {k b m ℓ : ℝ} (B : GraphBlocks E P k b m)
    (baseReg : ContDiff ℝ 1 (fun p : Plane × ℝ => E p.2 p.1))
    (normalReg : ContDiff ℝ 1 (fun p : Plane × ℝ => P p.1 p.2))
    (cont : Continuous S) (e : Plane ≃ₜ Plane) (kp : 0 ≤ k) (bp : 0 ≤ b)
    (mp : 0 ≤ m) (lp : 0 ≤ ℓ) (cone : b+m*ℓ ≤ ℓ*(1-k*(1+ℓ)))
    (gap : m+k*(1+ℓ)+ℓ*k < 1) :
    ∃ H : Plane → Plane →L[ℝ] ℝ, Continuous H ∧ (∀ z, ‖H z‖ ≤ ℓ) ∧
      invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e H := by
  let T := fun p : Plane × ℝ => E p.2 p.1
  let V := fun p : Plane × ℝ => P p.1 p.2
  let inc := fun p : Plane × ℝ => T p-p.1
  have reg : ContDiff ℝ 1 inc := baseReg.sub contDiff_fst
  let source := fun y => (e.symm y,S (e.symm y))
  have cs : Continuous source := e.symm.continuous.prodMk (cont.comp e.symm.continuous)
  let U' := fun y => fderiv ℝ inc (source y)
  let V' := fun y => fderiv ℝ V (source y)
  have cu : Continuous U' := (reg.continuous_fderiv one_ne_zero).comp cs
  have cv : Continuous V' := (normalReg.continuous_fderiv one_ne_zero).comp cs
  have bu (y) : Columns (U' y) k k := columns_of_secants kp kp (reg.differentiable one_ne_zero)
    B.base (fun z v u => by simpa only [inc,T,sub_sub_sub_cancel_right] using B.height z v u) _ _
  have bv (y) : Columns (V' y) b m := columns_of_secants bp mp (normalReg.differentiable one_ne_zero)
    B.normalBase B.normalHeight _ _
  let space := ↥(sections ℓ)
  let next (H : space) (y : Plane) := update (U' y) (V' y) (H.val (e.symm y)) (H.val y)
  have bound (H : space) (y : Plane) : ‖next H y‖ ≤ ℓ :=
    update_bound (bu y) (bv y) cone (H.property _) (H.property y)
  let transform (H : space) : space := by
    have c := H.val.continuous.comp e.symm.continuous
    have cn : Continuous (next H) :=
      (continuous_row cv c).sub (H.val.continuous.clm_comp (continuous_row cu c))
    have diameter (x y : Plane) : dist (next H x) (next H y) ≤ ℓ+ℓ := by
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (bound H x) (bound H y))
    exact ⟨BoundedContinuousFunction.mkOfBound ⟨next H,cn⟩ (ℓ+ℓ) diameter,bound H⟩
  let q := m+k*(1+ℓ)+ℓ*k
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have contract : ContractingWith ⟨q,q0⟩ transform := by
    refine ⟨gap,LipschitzWith.of_dist_le_mul fun H K => ?_⟩
    change dist (transform H).val (transform K).val ≤ q * dist H.val K.val
    apply (BoundedContinuousFunction.dist_le (mul_nonneg q0 dist_nonneg)).mpr
    intro y
    have point (z) : ‖H.val z-K.val z‖ ≤ dist H.val K.val := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := H.val) (g := K.val) z
    change dist (next H y) (next K y) ≤ _
    rw [dist_eq_norm]
    exact update_change (bu y) (bv y) (H.property _) (K.property _) (point _) (point y)
  let _ : Nonempty space := ⟨⟨BoundedContinuousFunction.const Plane 0,fun _ => by simpa using lp⟩⟩
  let H := contract.fixedPoint transform
  refine ⟨H.val,H.val.continuous,H.property,?_⟩
  intro z
  have fix := congrArg (fun K : space => K.val (e z)) contract.fixedPoint_isFixedPt
  change update (U' (e z)) (V' (e z)) (H.val (e.symm (e z))) (H.val (e z)) = H.val (e z) at fix
  simp only [update,U',V',source,e.symm_apply_apply,row_eq] at fix
  have di := (baseReg.differentiable one_ne_zero (z,S z)).hasFDerivAt.sub hasFDerivAt_fst
  have dinc : fderiv ℝ inc (z,S z) = fderiv ℝ T (z,S z)-ContinuousLinearMap.fst ℝ Plane ℝ := di.fderiv
  rw [dinc,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub] at fix
  have proj : (ContinuousLinearMap.fst ℝ Plane ℝ).comp (graphPlane (H.val z)) =
      ContinuousLinearMap.id ℝ Plane := by apply ContinuousLinearMap.ext; intro v; rfl
  rw [proj,ContinuousLinearMap.comp_id] at fix
  change (fderiv ℝ V _).comp _ = (H.val _).comp ((fderiv ℝ T _).comp _)
  linear_combination (norm := abel) fix

end GraphTangent
end
end RKPilot.SmallStep.CompactFold

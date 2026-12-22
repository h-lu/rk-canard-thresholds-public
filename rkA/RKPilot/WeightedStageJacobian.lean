module
public import RKPilot.DividedFoldBranch

/-! The coupled Jacobian in the diagonal weights of Lemma S3.1.
Coordinates of an affine stage increment are divided by R and R².
The norm on the resulting two stage vectors is the maximum norm. -/
@[expose] public section
namespace RKPilot.SmallStep.A06
open Set Metric Filter
open scoped Topology
noncomputable section
variable {n : ℕ}

def weightedPoint (q : Plane) (R : ℝ) (u : Plane) : Plane :=
  (q.1+R*u.1, q.2+R^2*u.2)

def weightedField (F : Plane → Plane) (q : Plane) (R : ℝ) (u : Plane) : Plane :=
  let v := F (weightedPoint q R u)
  (v.1/R,v.2/R^2)

def entry (X : Blocks n) (i : Fin n) : Plane := (X.1 i,X.2 i)

theorem entry_bound (X : Blocks n) (i : Fin n) : ‖entry X i‖ ≤ ‖X‖ :=
  norm_prod_le_iff.mpr (components_le X i)

def liftRows (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (G : Plane → Plane) (X : Blocks n) :=
  coupling A t 0 (fun i => (G (entry X i)).1) (fun i => (G (entry X i)).2) 0

/-- Lift a two-dimensional field estimate to every simultaneous tableau row. -/
theorem liftRows_sub_bound {A : Matrix (Fin n) (Fin n) ℝ} {G : Plane → Plane} {B K : ℝ}
    (hB : 0 ≤ B) (hA : RowBound A B) (hK : 0 ≤ K)
    (hG : ∀ u v : Plane, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖G u-G v‖ ≤ K*‖u-v‖)
    (t : ℝ) {X Y : Blocks n} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖liftRows A t G X-liftRows A t G Y‖ ≤ |t| * B*K*‖X-Y‖ := by
  have comp (i) : ‖G (entry X i)-G (entry Y i)‖ ≤ K*‖X-Y‖ :=
    (hG _ _ ((entry_bound X i).trans hx) ((entry_bound Y i).trans hy)).trans
      (mul_le_mul_of_nonneg_left (entry_bound (X-Y) i) hK)
  have hM : 0 ≤ K*‖X-Y‖ := mul_nonneg hK (norm_nonneg _)
  unfold liftRows
  rw [coupling_sub]
  have bound := coupling_bound hB hA t 0
    ((pi_norm_le_iff_of_nonneg hM).2 (fun i => (norm_fst_le _).trans (comp i)))
    ((pi_norm_le_iff_of_nonneg hM).2 (fun i => (norm_snd_le _).trans (comp i)))
    (show ‖(0 : Vec n)-0‖ ≤ K*‖X-Y‖ by simpa using hM)
  simpa [size,mul_assoc,Pi.sub_def] using bound

/-- Both blocks are the original affine stage residuals, divided by their
respective radii. The definition evaluates F at each actual affine stage. -/
def weightedResidual (A : Matrix (Fin n) (Fin n) ℝ) (F : Plane → Plane) (q : Plane)
    (t R : ℝ) (X : Blocks n) : Blocks n :=
  let S := fun i => weightedPoint q R (entry X i)
  let err := fun i => S i - (q+t • ∑ j, A i j • F (S j))
  (fun i => (err i).1/R, fun i => (err i).2/R^2)

theorem weighted_residual_eq (A : Matrix (Fin n) (Fin n) ℝ) (F : Plane → Plane) (q : Plane)
    (t : ℝ) {R : ℝ} (hR : R ≠ 0) (X : Blocks n) :
    weightedResidual A F q t R X = X-liftRows A t (weightedField F q R) X := by
  ext i <;> simp [weightedResidual, liftRows, coupling, weightedField, weightedPoint, entry,
    row_apply, Prod.fst_sum, Prod.snd_sum, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul] <;>
    field_simp

/-- A local criterion for any field in the scaled chart. Its hypotheses concern
one field value at a time. The conclusion is the inverse for all coupled rows. -/
theorem weighted_inverse_of_field {A : Matrix (Fin n) (Fin n) ℝ} {F : Plane → Plane}
    {q : Plane} {B K t R : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hA : RowBound A B) (hK : 0 ≤ K)
    (small : |t| * B*K ≤ 1/2)
    (lip : ∀ u v : Plane, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖weightedField F q R u-weightedField F q R v‖ ≤ K*‖u-v‖)
    {X : Blocks n} (hx : ‖X‖ < 1)
    (diff : ∀ i, DifferentiableAt ℝ F (weightedPoint q R (entry X i))) :
    ∃ J : Blocks n ≃L[ℝ] Blocks n,
      HasFDerivAt (weightedResidual A F q t R) J.toContinuousLinearMap X ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ 2 := by
  let G := weightedField F q R
  let U := liftRows A t G
  have hU : LipschitzOnWith (1/2) U (stageBall n) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro V hV W hW
    rw [dist_eq_norm,dist_eq_norm]
    exact (liftRows_sub_bound hB hA hK lip t (mem_stageBall.mp hV) (mem_stageBall.mp hW)).trans
      (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have nh : stageBall n ∈ 𝓝 X := mem_of_superset
    (isOpen_lt continuous_norm continuous_const |>.mem_nhds hx) (fun _ h => mem_stageBall.mpr h.le)
  have dG (i : Fin n) : DifferentiableAt ℝ (fun V => G (entry V i)) X := by
    have d : DifferentiableAt ℝ (fun V : Blocks n => F (weightedPoint q R (entry V i))) X :=
      (diff i).comp X (by unfold weightedPoint entry; fun_prop)
    simpa only [G,weightedField,div_eq_mul_inv] using
      (d.fst.mul_const R⁻¹).prodMk (d.snd.mul_const (R^2)⁻¹)
  have dU : DifferentiableAt ℝ U X := by
    have a := (row A).differentiableAt.comp X (differentiableAt_pi.mpr (fun i => (dG i).fst))
    have b := (row A).differentiableAt.comp X (differentiableAt_pi.mpr (fun i => (dG i).snd))
    unfold U liftRows coupling
    simp only [mul_zero,zero_smul,add_zero]
    exact (a.const_smul t).prodMk (b.const_smul t)
  obtain ⟨J,hJ,b⟩ := inverse_of_half _ (show ‖fderiv ℝ U X‖ ≤ 1/2 from norm_fderiv_le_of_lipschitzOn ℝ nh hU)
  have eq : weightedResidual A F q t R = fun V => V-U V := funext (weighted_residual_eq A F q t hR.ne')
  exact ⟨J,eq ▸ hJ ▸ (hasFDerivAt_id X).sub dU.hasFDerivAt,b⟩

/-- The single-stage Lipschitz constant 5R is derived from the two affine
polynomial field components on the whole weighted unit cube. -/
theorem fold_field_sub (q : Plane) {k : ℝ} (hk : |k| ≤ 1) (l : ℝ) (u v : Plane)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    let R := 1+|q.1|
    let G := weightedField (A05.field k l) q R
    ‖G u-G v‖ ≤ 5*R*‖u-v‖ := by
  let R := 1+|q.1|
  let G := weightedField (A05.field k l) q R
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg q.1]
  have hr : 0 < R := by linarith
  have fx : (G u).1-(G v).1 =
      ((2*q.1+k)+R*(u.1+v.1))*(u.1-v.1)-R*(u.2-v.2) := by
    dsimp [G,weightedField,weightedPoint,A05.field]
    field_simp
    ring
  have fy : (G u).2-(G v).2 = (u.1-v.1)/R := by
    dsimp [G,weightedField,weightedPoint,A05.field]
    field_simp
    ring
  have hm : |2*q.1+k| ≤ 2*R := (abs_add_le ..).trans (by dsimp [R]; rw [abs_mul]; norm_num; linarith)
  have hs : |u.1+v.1| ≤ 2 := (abs_add_le ..).trans
    (by linarith [(norm_fst_le u).trans hu,(norm_fst_le v).trans hv,Real.norm_eq_abs u.1,Real.norm_eq_abs v.1])
  have hc : |(2*q.1+k)+R*(u.1+v.1)| ≤ 4*R := by
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left hs hr.le]
  have dx : |u.1-v.1| ≤ ‖u-v‖ := norm_fst_le (u-v)
  have dy : |u.2-v.2| ≤ ‖u-v‖ := norm_snd_le (u-v)
  apply norm_prod_le_iff.mpr
  constructor
  · change |(G u).1-(G v).1| ≤ _
    rw [fx]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_pos hr]
    linarith [mul_le_mul hc dx (abs_nonneg _) (by positivity : 0 ≤ 4*R),mul_le_mul_of_nonneg_left dy hr.le]
  · change |(G u).2-(G v).2| ≤ _
    rw [fy,abs_div,abs_of_pos hr]
    have h := (div_le_iff₀ hr).mpr (dx.trans (by nlinarith [mul_le_mul_of_nonneg_left hR (norm_nonneg (u-v))]) : |u.1-v.1| ≤ ‖u-v‖*R)
    exact h.trans (show ‖u-v‖ ≤ 5*R*‖u-v‖ by nlinarith [mul_le_mul_of_nonneg_right hR (norm_nonneg (u-v)),norm_nonneg (u-v)])

theorem fold_weighted_inverse {A : Matrix (Fin n) (Fin n) ℝ} {q : Plane} {B k l t : ℝ}
    (hB : 0 ≤ B) (hA : RowBound A B) (hk : |k| ≤ 1)
    (small : |t| * B*(1+|q.1|) ≤ 1/10) {X : Blocks n} (hx : ‖X‖ < 1) :
    ∃ J : Blocks n ≃L[ℝ] Blocks n,
      HasFDerivAt (weightedResidual A (A05.field k l) q t (1+|q.1|)) J.toContinuousLinearMap X ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ 2 := by
  apply weighted_inverse_of_field (by positivity) hB hA (K := 5*(1+|q.1|)) (by positivity)
    (by linarith only [show |t| * B*(5*(1+|q.1|)) = 5*(|t| * B*(1+|q.1|)) by ring,small])
    (fold_field_sub q hk l) hx
  intro i
  unfold A05.field
  fun_prop

def weightedIncrements (q : Plane) (R : ℝ) (S : Fin n → Plane) : Blocks n :=
  (fun i => ((S i).1-q.1)/R, fun i => ((S i).2-q.2)/R^2)

/-- On the zero-step branch the weighted residual vanishes and its derivative
has an actual two-sided inverse at the same stages, throughout the physical range. -/
theorem selected_weighted_inverse {A : Matrix (Fin n) (Fin n) ℝ} {B k l t h r δ z W : ℝ}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hk : |k| ≤ 1)
    (hr : 0 < r) (hh : 0 ≤ h) (hz : |z| ≤ δ/r) (ht : |t| ≤ h*r)
    (hW : |W| ≤ 1/8) (small : B*h*(r+δ) ≤ 1/64) :
    let p : Params := (t,z,W)
    let q := base k p
    let R := 1+|z|
    let X := weightedIncrements q R (stages A k l p)
    let E := weightedResidual A (A05.field k l) q t R
    ‖X‖ < 1 ∧ E X = 0 ∧ ∃ J : Blocks n ≃L[ℝ] Blocks n,
      HasFDerivAt E J.toContinuousLinearMap X ∧ ‖J.symm.toContinuousLinearMap‖ ≤ 2 := by
  let p : Params := (t,z,W)
  let q := base k p
  let R := 1+|z|
  let S := stages A k l p
  let X := weightedIncrements q R S
  have hp := physical_domain hB hr hh hz ht hk hW small
  have hsize := physical_size hB hr hh hz ht hk
  have bound := (selected_spec hB hA hl hp).1
  have b : ‖selected A k l p‖ ≤ 1/8 := by
    change ‖selected A k l p‖ ≤ size B t (2*z+k)*3 at bound
    linarith only [bound,hsize,small]
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg z]
  have Rp : 0 < R := by linarith
  have hm : |2*z+k|+1 ≤ 2*R := by
    have a := abs_add_le (2*z) k
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at a
    dsimp [R]; linarith
  have inside : ‖X‖ ≤ 1/2 := by
    apply norm_prod_le_iff.mpr
    constructor <;> apply (pi_norm_le_iff_of_nonneg (by norm_num)).2 <;> intro i
    · change |(z+(selected A k l p).1 i-z)/R| ≤ _
      rw [add_sub_cancel_left,abs_div,abs_of_pos Rp,div_le_iff₀ Rp]
      linarith [((components_le (selected A k l p) i).1).trans b]
    · let U := selected A k l p
      change |((q.2+(2*z+k)*U.1 i+U.2 i)-q.2)/R^2| ≤ _
      rw [show q.2+(2*z+k)*U.1 i+U.2 i-q.2 = (2*z+k)*U.1 i+U.2 i by ring,
        abs_div,abs_of_pos (sq_pos_of_pos Rp),div_le_iff₀ (sq_pos_of_pos Rp)]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      have u := mul_le_mul_of_nonneg_left (((components_le U i).1).trans b) (abs_nonneg (2*z+k))
      nlinarith only [u,((components_le U i).2).trans b,hm,hR,sq_nonneg (R-1)]
  have point (i) : weightedPoint q R (entry X i) = S i := by
    ext <;> dsimp [weightedPoint,entry,X,weightedIncrements] <;> field_simp <;> ring
  have rows := stage_rows hB hA hl hp
  have zero : weightedResidual A (A05.field k l) q t R X = 0 := by
    have err (i) : S i-(q+t • ∑ j, A i j • A05.field k l (S j)) = 0 := sub_eq_zero.mpr (rows i)
    ext i <;> simp only [weightedResidual,point,err,Prod.fst_zero,Prod.snd_zero,zero_div,Pi.zero_apply]
  have radius : |t| * B*R ≤ 1/10 := by
    have hz' := (le_div_iff₀ hr).mp hz
    calc
      _ ≤ (h*r)*B*R := by gcongr
      _ ≤ B*h*(r+δ) := by dsimp [R]; nlinarith only [mul_le_mul_of_nonneg_left hz' (mul_nonneg hB hh)]
      _ ≤ _ := small.trans (by norm_num)
  exact ⟨inside.trans_lt (by norm_num),zero,fold_weighted_inverse (q := q) hB hA hk radius
    (inside.trans_lt (by norm_num))⟩

end
end RKPilot.SmallStep.A06

module
public import RKPilot.MidpointFoldTransfer
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.MetricSpace.Contracting

/-! Coupled RK stages for the A05 fold in an affine chart at the input.
The chart subtracts the tangent line to the reference parabola from the
vertical increment. Its slope is frozen for each individual stage solve. -/
@[expose] public section
namespace RKPilot.SmallStep.A06
open Set Filter Metric
open scoped Topology NNReal ContDiff
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Blocks (n : ℕ) := Vec n × Vec n
abbrev Params := ℝ × Plane -- signed inner step, abscissa, straightened height

variable {n : ℕ}

/-- The absolute row-sum condition applies to either inward matrix. -/
def RowBound (A : Matrix (Fin n) (Fin n) ℝ) (B : ℝ) : Prop :=
  ∀ i, ∑ j, |A i j| ≤ B

def row (A : Matrix (Fin n) (Fin n) ℝ) : Vec n →L[ℝ] Vec n :=
  (Matrix.mulVecLin A).toContinuousLinearMap

theorem row_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : Vec n) (i : Fin n) :
    row A v i = ∑ j, A i j * v j := rfl

open scoped Matrix.Norms.Operator in
theorem row_norm {A : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : 0 ≤ B) (hA : RowBound A B)
    (v : Vec n) : ‖row A v‖ ≤ B * ‖v‖ := by
  have bound : ‖A‖₊ ≤ (⟨B,hB⟩ : ℝ≥0) := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro i _
    change ((∑ j, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ B
    simpa only [NNReal.coe_sum, coe_nnNorm] using (show ∑ j, ‖A i j‖ ≤ B from hA i)
  exact (Matrix.linfty_opNorm_mulVec A v).trans
    (mul_le_mul_of_nonneg_right (show ‖A‖ ≤ B from bound) (norm_nonneg _))

/-- Increments are u = S-z and v = U-Y-(2z+k)u. The actual excess of
the stage over the reference parabola is W-u²+v. -/
def excess (W : ℝ) (X : Blocks n) : Vec n := fun i => W - (X.1 i)^2 + X.2 i

def coupling (A : Matrix (Fin n) (Fin n) ℝ) (t m : ℝ) (f g e : Vec n) : Blocks n :=
  (t • row A f, t • row A g + (t*m) • row A e)

def update (A : Matrix (Fin n) (Fin n) ℝ) (k l : ℝ) (p : Params) (X : Blocks n) : Blocks n :=
  let e := excess p.2.2 X
  coupling A p.1 (2*p.2.1+k) (fun i => 1/2-e i) (fun i => X.1 i-l) e

def size (B t m : ℝ) := |t| * B * (1+|m|)

def domain (B k : ℝ) : Set Params := {p | size B p.1 (2*p.2.1+k) < 1/16 ∧ |p.2.2| < 1/4}

theorem domain_open (B k : ℝ) : IsOpen (domain B k) := by
  change IsOpen ({p : Params | size B p.1 (2*p.2.1+k) < 1/16} ∩ {p | |p.2.2| < 1/4})
  unfold size
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

/-- Both coupled blocks use the same row bound, independently of stage count. -/
theorem coupling_bound {A : Matrix (Fin n) (Fin n) ℝ} {B M : ℝ}
    (hB : 0 ≤ B) (hA : RowBound A B) (t m : ℝ) {f g e : Vec n}
    (hf : ‖f‖ ≤ M) (hg : ‖g‖ ≤ M) (he : ‖e‖ ≤ M) :
    ‖coupling A t m f g e‖ ≤ size B t m * M := by
  have hM := (norm_nonneg _).trans hf
  have rate (v : Vec n) (hv : ‖v‖ ≤ M) (a : ℝ) : ‖a • row A v‖ ≤ |a| * (B*M) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((row_norm hB hA v).trans (by gcongr)) (abs_nonneg _)
  apply norm_prod_le_iff.mpr
  constructor
  · have ht : 0 ≤ |t| * B * |m| * M := by positivity
    exact (rate f hf t).trans (by unfold size; nlinarith only [ht])
  · exact (norm_add_le _ _).trans ((add_le_add (rate g hg t) (rate e he (t*m))).trans
      (by rw [abs_mul]; dsimp [size]; nlinarith only []))

theorem coupling_sub (A : Matrix (Fin n) (Fin n) ℝ) (t m : ℝ) (f g e f' g' e' : Vec n) :
    coupling A t m f g e - coupling A t m f' g' e' =
      coupling A t m (f-f') (g-g') (e-e') := by
  unfold coupling
  ext <;> simp [map_sub, smul_sub] <;> ring

theorem components_le (X : Blocks n) (i : Fin n) :
    |X.1 i| ≤ ‖X‖ ∧ |X.2 i| ≤ ‖X‖ :=
  ⟨(norm_le_pi_norm X.1 i).trans (norm_fst_le X), (norm_le_pi_norm X.2 i).trans (norm_snd_le X)⟩

theorem excess_bound {W : ℝ} (hW : |W| ≤ 1/4) {X : Blocks n} (hX : ‖X‖ ≤ 1)
    (i : Fin n) : |excess W X i| ≤ 9/4 := by
  obtain ⟨hu,hv⟩ := components_le X i
  have hs := (abs_le.mp (hu.trans hX))
  have hsq : (X.1 i)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 1+X.1 i by linarith only [hs.1])]
  unfold excess
  have h := abs_sub W ((X.1 i)^2)
  rw [abs_of_nonneg (sq_nonneg (X.1 i))] at h
  exact (abs_add_le ..).trans (by linarith)

theorem update_bound {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hp : p ∈ domain B k)
    {X : Blocks n} (hX : ‖X‖ ≤ 1) :
    ‖update A k l p X‖ ≤ size B p.1 (2*p.2.1+k) * 3 := by
  have he := excess_bound hp.2.le hX
  apply coupling_bound hB hA <;> apply (pi_norm_le_iff_of_nonneg (by norm_num)).2 <;> intro i
  · exact (abs_sub _ _).trans (by norm_num; linarith [he i])
  · exact (abs_sub _ _).trans (by linarith [(components_le X i).1])
  · exact (he i).trans (by norm_num)

theorem excess_sub_bound (W : ℝ) {X Y : Blocks n} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (i : Fin n) :
    |excess W X i - excess W Y i| ≤ 3*‖X-Y‖ := by
  have hs : |X.1 i + Y.1 i| ≤ 2 :=
    (abs_add_le ..).trans (by linarith [(components_le X i).1, (components_le Y i).1])
  have du : |X.1 i-Y.1 i| ≤ ‖X-Y‖ := (components_le (X-Y) i).1
  have dv : |X.2 i-Y.2 i| ≤ ‖X-Y‖ := (components_le (X-Y) i).2
  rw [show excess W X i-excess W Y i =
    (X.2 i-Y.2 i) - (X.1 i+Y.1 i)*(X.1 i-Y.1 i) by unfold excess; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul hs du (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem update_sub_bound {A : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : 0 ≤ B) (hA : RowBound A B)
    (k l : ℝ) (p : Params) {X Y : Blocks n} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖update A k l p X-update A k l p Y‖ ≤ size B p.1 (2*p.2.1+k) * (3*‖X-Y‖) := by
  unfold update
  rw [coupling_sub]
  have he := excess_sub_bound p.2.2 hX hY
  apply coupling_bound hB hA <;> apply (pi_norm_le_iff_of_nonneg (by positivity)).2 <;> intro i
  · change |(1/2-excess p.2.2 X i)-(1/2-excess p.2.2 Y i)| ≤ _
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using he i
  · change |(X.1 i-l)-(Y.1 i-l)| ≤ _
    rw [sub_sub_sub_cancel_right]
    exact ((components_le (X-Y) i).1).trans (by linarith [norm_nonneg (X-Y)])
  · exact he i

def stageBall (n : ℕ) := closedBall (0 : Blocks n) 1

theorem mem_stageBall {X : Blocks n} : X ∈ stageBall n ↔ ‖X‖ ≤ 1 := by
  simp [stageBall, mem_closedBall]

theorem contraction {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hp : p ∈ domain B k) :
    LipschitzOnWith (1/2) (update A k l p) (stageBall n) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro X hX Y hY
  simp only [dist_eq_norm]
  have h := update_sub_bound hB hA k l p (mem_stageBall.mp hX) (mem_stageBall.mp hY)
  have coeff : size B p.1 (2*p.2.1+k)*3 ≤ 1/2 := by linarith [hp.1]
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right coeff (norm_nonneg _))

def selected (A : Matrix (Fin n) (Fin n) ℝ) (k l : ℝ) (p : Params) : Blocks n :=
  Classical.epsilon fun X => X ∈ stageBall n ∧ update A k l p X = X

theorem selected_spec {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hp : p ∈ domain B k) :
    let X := selected A k l p
    ‖X‖ ≤ size B p.1 (2*p.2.1+k)*3 ∧ update A k l p X = X ∧
      ∀ Y ∈ stageBall n, update A k l p Y = Y → Y = X := by
  let F := update A k l p
  have maps : MapsTo F (stageBall n) (stageBall n) := fun X hX => mem_stageBall.mpr
    ((update_bound hB hA hl hp (mem_stageBall.mp hX)).trans (by linarith [hp.1]))
  have lip := contraction (l := l) hB hA hp
  have hc : ContractingWith (1/2) (maps.restrict F _ _) :=
    ⟨by norm_num, fun X Y => lip X.property Y.property⟩
  let _ : Nonempty (stageBall n) := ⟨⟨0,mem_stageBall.mpr (by simp)⟩⟩
  let _ : CompleteSpace (stageBall n) := isClosed_closedBall.completeSpace_coe
  let X := hc.fixedPoint
  have hx : F X.val = X.val := congrArg Subtype.val hc.fixedPoint_isFixedPt
  have hs : selected A k l p ∈ stageBall n ∧ F (selected A k l p) = selected A k l p :=
    Classical.epsilon_spec (show ∃ V ∈ stageBall n, F V = V from ⟨X,X.property,hx⟩)
  refine ⟨hs.2 ▸ update_bound hB hA hl hp (mem_stageBall.mp hs.1), hs.2, ?_⟩
  intro Y hY eq
  exact congrArg Subtype.val (hc.fixedPoint_unique' (x := ⟨Y,hY⟩)
    (y := ⟨selected A k l p,hs.1⟩) (Subtype.ext eq) (Subtype.ext hs.2))

/-- Quantitative Neumann inverse for the entire residual, in the norm of its
given Banach space. The estimate acts on arbitrary forcing in both blocks. -/
theorem inverse_of_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] E) (h : ‖D‖ ≤ 1/2) :
    ∃ J : E ≃L[ℝ] E, J.toContinuousLinearMap = 1-D ∧ ‖J.symm.toContinuousLinearMap‖ ≤ 2 := by
  let J := ContinuousLinearEquiv.ofUnit (Units.oneSub D (h.trans_lt (by norm_num)))
  refine ⟨J,rfl,J.symm.toContinuousLinearMap.opNorm_le_bound (by norm_num) fun y => ?_⟩
  let x := J.symm y
  have eq : x-D x = y := J.apply_symm_apply y
  have bound : ‖D x‖ ≤ 1/2*‖x‖ := (D.le_opNorm x).trans (by gcongr)
  have hx := norm_add_le y (D x)
  rw [← eq, sub_add_cancel] at hx
  change ‖x‖ ≤ 2*‖y‖
  rw [eq] at hx
  linarith

theorem update_smooth (A : Matrix (Fin n) (Fin n) ℝ) (k l : ℝ) :
    ContDiff ℝ ω (fun a : Params × Blocks n => update A k l a.1 a.2) := by
  unfold update coupling excess
  fun_prop

theorem update_jacobian {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hp : p ∈ domain B k)
    {X : Blocks n} (hX : ‖X‖ < 1) : ‖fderiv ℝ (update A k l p) X‖ ≤ 1/2 := by
  have nh : stageBall n ∈ 𝓝 X := mem_of_superset
    (isOpen_lt continuous_norm continuous_const |>.mem_nhds hX) (fun _ h => mem_stageBall.mpr h.le)
  exact norm_fderiv_le_of_lipschitzOn ℝ nh (contraction hB hA hp)

def residual (A : Matrix (Fin n) (Fin n) ℝ) (k l : ℝ) (a : Params × Blocks n) :=
  a.2-update A k l a.1 a.2

/-- Inverse of the actual coupled stage residual in divided affine increments. -/
theorem stage_inverse {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hp : p ∈ domain B k) {X : Blocks n} (hX : ‖X‖ < 1) :
    ∃ J : Blocks n ≃L[ℝ] Blocks n,
      HasFDerivAt (fun V => residual A k l (p,V)) J.toContinuousLinearMap X ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ 2 := by
  have smooth : ContDiff ℝ ω (update A k l p) :=
    (update_smooth A k l).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨J,eq,bound⟩ := inverse_of_half _ (update_jacobian (l := l) hB hA hp hX)
  exact ⟨J, eq ▸ (hasFDerivAt_id X).sub ((smooth.differentiable (by decide) X).hasFDerivAt), bound⟩

/-- The local analytic IFT branch agrees on a neighbourhood with the unique
Banach solution of the coupled rows, including at zero step. -/
theorem selected_smooth {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hp : p ∈ domain B k) :
    ContDiffAt ℝ ω (selected A k l) p := by
  let X := selected A k l p
  let F := residual A k l
  obtain ⟨bound,fixed,_⟩ := selected_spec hB hA hl hp
  have inside : ‖X‖ < 1 := by linarith [hp.1]
  obtain ⟨J,hJ,_⟩ := stage_inverse (l := l) hB hA hp inside
  have hf : ContDiffAt ℝ ω F (p,X) := (contDiff_snd.sub (update_smooth A k l)).contDiffAt
  have ins : HasFDerivAt (fun v : Blocks n => (p,v)) (.inr ℝ Params (Blocks n)) X :=
    (hasFDerivAt_const p X).prodMk (hasFDerivAt_id X)
  have part := (hf.differentiableAt (by decide)).hasFDerivAt.comp X ins
  have inv : ((fderiv ℝ F (p,X)).comp (.inr ℝ Params (Blocks n))).IsInvertible :=
    ⟨J,hJ.unique part⟩
  let g := hf.implicitFunction (by decide) inv
  have hg : ContDiffAt ℝ ω g p := hf.contDiffAt_implicitFunction (by decide) inv
  have hg0 : g p = X := hf.implicitFunction_apply_self (by decide) inv
  have near : ∀ᶠ q in 𝓝 p, ‖g q‖ < 1 :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (hg0 ▸ inside)
  apply hg.congr_of_eventuallyEq
  filter_upwards [(domain_open B k).mem_nhds hp, near,
    hf.eventually_apply_implicitFunction (by decide) inv] with q hq hgq heq
  have zero : F (p,X) = 0 := sub_eq_zero.mpr fixed.symm
  exact ((selected_spec hB hA hl hq).2.2 (g q) (mem_stageBall.mpr hgq.le)
    (sub_eq_zero.mp (heq.trans zero)).symm).symm

/-- The paper's bound on the physical chain, with the slope of the A05
parabola retained in the stage criterion. -/
theorem physical_size {B t h r δ z k : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hh : 0 ≤ h)
    (hz : |z| ≤ δ/r) (ht : |t| ≤ h*r) (hk : |k| ≤ 1) :
    size B t (2*z+k) ≤ 2*B*h*(r+δ) := by
  have hm : |2*z+k| ≤ 2*|z|+1 :=
    (abs_add_le ..).trans (by rw [abs_mul]; norm_num; linarith)
  have hz' := (le_div_iff₀ hr).mp hz
  calc
    size B t (2*z+k) ≤ (h*r)*B*(1+(2*|z|+1)) := by unfold size; gcongr
    _ ≤ 2*B*h*(r+δ) := by nlinarith only [mul_le_mul_of_nonneg_left hz' (mul_nonneg (by positivity : 0 ≤ 2*B) hh)]

theorem physical_domain {B t h r δ z k W : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hh : 0 ≤ h)
    (hz : |z| ≤ δ/r) (ht : |t| ≤ h*r) (hk : |k| ≤ 1) (hW : |W| ≤ 1/8)
    (small : B*h*(r+δ) ≤ 1/64) : (t,z,W) ∈ domain B k := by
  have h := physical_size hB hr hh hz ht hk
  exact ⟨by change size B t (2*z+k) < _; linarith, by change |W| < _; linarith⟩

end
end RKPilot.SmallStep.A06

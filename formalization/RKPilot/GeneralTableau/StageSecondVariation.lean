module
public import RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.StageMap

/-! Second variation of the simultaneous RK rows and the weight row. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Filter Physical
open scoped Topology ContDiff
noncomputable section

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The second Fréchet derivative on two specified directions, in that order. -/
def secondVariation (f : E → F) (z a b : E) : F := iteratedFDeriv ℝ 2 f z ![a,b]

namespace SecondVariation

theorem apply_eq (f : E → F) (z a b : E) :
    secondVariation f z a b = fderiv ℝ (fderiv ℝ f) z a b :=
  iteratedFDeriv_two_apply f z ![a,b]

theorem comp {f : F → Y} {g : E → F} {z : E} (hf : ContDiffAt ℝ 2 f (g z))
    (hg : ContDiffAt ℝ 2 g z) (a b : E) :
    secondVariation (fun x => f (g x)) z a b =
      fderiv ℝ f (g z) (secondVariation g z a b) +
      secondVariation f (g z) (fderiv ℝ g z a) (fderiv ℝ g z b) := by
  have near : fderiv ℝ (fun x => f (g x)) =ᶠ[𝓝 z]
      fun x => (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := by
    filter_upwards [hg.eventually (by decide), hg.continuousAt.tendsto.eventually
      (hf.eventually (by decide))] with x gx fx
    exact fderiv_comp x (fx.differentiableAt (by decide)) (gx.differentiableAt (by decide))
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simp only [apply_eq]
  rw [near.fderiv_eq]
  have d := (df.hasFDerivAt.comp z (hg.differentiableAt (by decide)).hasFDerivAt).clm_comp dg.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] Y => L a b) d.fderiv

theorem linear_comp (L : F →L[ℝ] Y) {f : E → F} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (a b : E) :
    secondVariation (fun x => L (f x)) z a b = L (secondVariation f z a b) := by
  exact congrArg (fun M : E [×2]→L[ℝ] Y => M ![a,b]) (L.iteratedFDeriv_comp_left hf le_rfl)

theorem prod {f : E → F} {g : E → Y} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) (a b : E) :
    secondVariation (fun x => (f x,g x)) z a b =
      (secondVariation f z a b,secondVariation g z a b) := by
  have both := hf.prodMk hg
  exact Prod.ext (linear_comp (.fst ℝ F Y) both a b).symm (linear_comp (.snd ℝ F Y) both a b).symm

theorem add {f g : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (a b : E) : secondVariation (fun x => f x+g x) z a b =
      secondVariation f z a b + secondVariation g z a b := by
  unfold secondVariation
  rw [fun_iteratedFDeriv_add_apply hf hg,add_apply]

theorem sub {f g : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (a b : E) : secondVariation (fun x => f x-g x) z a b =
      secondVariation f z a b - secondVariation g z a b := by
  unfold secondVariation
  rw [fun_iteratedFDeriv_sub_apply hf hg,sub_apply]

theorem linear (L : E →L[ℝ] F) (z a b : E) : secondVariation L z a b = 0 := by
  rw [apply_eq,show fderiv ℝ (L : E → F) = fun _ => L from funext fun _ => L.hasFDerivAt.fderiv]
  simp

theorem affine (L : E →L[ℝ] F) (c : F) (z a b : E) :
    secondVariation (fun x => c+L x) z a b = 0 := by
  rw [apply_eq, show fderiv ℝ (fun x => c+L x) = fun _ => L from
    funext fun x => (L.hasFDerivAt.const_add c).fderiv]
  simp

theorem congr {f g : E → F} {z : E} (eq : f =ᶠ[𝓝 z] g) (a b : E) :
    secondVariation f z a b = secondVariation g z a b := by
  rw [apply_eq,apply_eq,eq.fderiv.fderiv_eq]

variable {n : ℕ}

private theorem row {q : E → Plane} {k : Fin n → E → Plane} {z : E}
    (hq : ContDiffAt ℝ 2 q z) (hk : ∀ j, ContDiffAt ℝ 2 (k j) z)
    (τ : ℝ) (w : Fin n → ℝ) (a b : E) :
    secondVariation (fun x => q x+τ • ∑ j, w j • k j x) z a b =
      secondVariation q z a b + τ • ∑ j, w j • secondVariation (k j) z a b := by
  have single (j) := (hk j).const_smul (w j)
  have total := ContDiffAt.sum (s := Finset.univ) (fun j _ => single j)
  unfold secondVariation
  rw [fun_iteratedFDeriv_add_apply hq (total.const_smul τ),iteratedFDeriv_const_smul_apply' total,
    iteratedFDeriv_fun_sum_apply (fun j _ => single j)]
  simp only [iteratedFDeriv_const_smul_apply' (hk _),add_apply,
    smul_apply,sum_apply]

/-- A second variation feeds back through the same stage matrix as a first
variation. The forcing is the field Hessian evaluated on two first variations. -/
private theorem forced_rows {T : Table n} {l k : Fin n → Plane} {τ B K M : ℝ}
    (bp : 0 ≤ B) (kp : 0 ≤ K) (mp : 0 ≤ M) (small : |τ| *B*K ≤ 1/2)
    (rows : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (rate : ∀ j, ‖k j‖ ≤ K*‖l‖+M) (eq : ∀ i, l i = τ • ∑ j, T.1 i j • k j) :
    ‖l‖ ≤ 2*|τ| *B*M ∧ ‖τ • ∑ j, T.2.1 j • k j‖ ≤ 2*|τ| *B*M := by
  have estimate (w : Fin n → ℝ) (hw : ∑ j, |w j| ≤ B) :
      ‖τ • ∑ j, w j • k j‖ ≤ (1/2)*‖l‖+|τ| *B*M := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |τ| *(B*(K*‖l‖+M)) := mul_le_mul_of_nonneg_left
        (weighted_sum w k hw (by positivity) rate) (abs_nonneg _)
      _ = (|τ| *B*K)*‖l‖+|τ| *B*M := by ring
      _ ≤ _ := by gcongr
  have bound : ‖l‖ ≤ (1/2)*‖l‖+|τ| *B*M :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (eq i) ▸ estimate _ (rows i)
  constructor <;> linarith only [bound,estimate _ wt]

/-- Differentiate the physical stage equations in two directions. The input
state and parameter may vary together. A zero mixed variation of those two
inputs leaves only the field Hessian as the inhomogeneous stage term. -/
theorem stage_output {T : Table n} {τ B K D A V : ℝ} {q par : E → Plane}
    {s : Fin n → E → Plane} {field : Plane × Plane → Plane} {z a b : E}
    (hq : ContDiffAt ℝ 2 q z) (hp : ContDiffAt ℝ 2 par z)
    (hs : ∀ j, ContDiffAt ℝ 2 (s j) z)
    (hf : ∀ j, ContDiffAt ℝ 2 field (s j z,par z))
    (rows : ∀ᶠ x in 𝓝 z, ∀ i, s i x = q x+τ • ∑ j, T.1 i j • field (s j x,par x))
    (rk : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (bp : 0 ≤ B) (kp : 0 ≤ K) (dp : 0 ≤ D) (small : |τ| *B*K ≤ 1/2)
    (db : ∀ j, ‖fderiv ℝ field (s j z,par z)‖ ≤ K)
    (ddb : ∀ j u v, ‖secondVariation field (s j z,par z) u v‖ ≤ D*‖u‖*‖v‖)
    (left : ‖(fderiv ℝ q z a,fderiv ℝ par z a)‖ ≤ A)
    (right : ‖(fderiv ℝ q z b,fderiv ℝ par z b)‖ ≤ V)
    (q₂ : secondVariation q z a b = 0) (par₂ : secondVariation par z a b = 0) :
    let p := fun x => q x+τ • ∑ j, T.2.1 j • field (s j x,par x)
    let l := fun j => secondVariation (s j) z a b
    ‖l‖ ≤ 8*|τ| *B*D*A*V ∧ ‖secondVariation p z a b‖ ≤ 8*|τ| *B*D*A*V ∧
      ‖fderiv ℝ p z a-fderiv ℝ q z a‖ ≤ 2*|τ| *B*K*A ∧
      ‖fderiv ℝ p z b-fderiv ℝ q z b‖ ≤ 2*|τ| *B*K*V := by
  let W := fun j (x : E) => (s j x,par x)
  let f := fun j x => field (W j x)
  let J := fun j => fderiv ℝ field (W j z)
  let p := fun x => q x+τ • ∑ j, T.2.1 j • f j x
  have Wreg (j) : ContDiffAt ℝ 2 (W j) z := (hs j).prodMk hp
  have reg (j) : ContDiffAt ℝ 2 (f j) z := (hf j).comp z (Wreg j)
  have dW (j) := ( (hs j).differentiableAt (by decide)).hasFDerivAt.prodMk
    (hp.differentiableAt (by decide)).hasFDerivAt
  have first (v : E) {M : ℝ} (input : ‖(fderiv ℝ q z v,fderiv ℝ par z v)‖ ≤ M) :
      (∀ i, ‖fderiv ℝ (W i) z v‖ ≤ 2*M) ∧
      ‖fderiv ℝ p z v-fderiv ℝ q z v‖ ≤ 2*|τ| *B*K*M := by
    let e := fderiv ℝ q z v
    let l := fun j => fderiv ℝ (s j) z v
    let param := fderiv ℝ par z v
    have mp := (norm_nonneg _).trans input
    have fd (w : Fin n → ℝ) := (hq.differentiableAt (by decide)).hasFDerivAt.fun_add
      ((HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (((hf j).differentiableAt (by decide)).hasFDerivAt.comp z
        (dW j)).const_smul (w j))).const_smul τ)
    have derivative (w : Fin n → ℝ) :
        fderiv ℝ (fun x => q x+τ • ∑ j, w j • f j x) z v =
        e+τ • ∑ j, w j • J j (l j,param) := by
      have hw : HasFDerivAt (fun x => q x+τ • ∑ j, w j • f j x) _ z := fd w
      rw [hw.fderiv]
      simp [e,l,J,param,sum_apply,W]
    have eq (i) : s i =ᶠ[𝓝 z] (fun x => q x+τ • ∑ j, T.1 i j • f j x) :=
      rows.mono fun x hx => hx i
    have eq' (i) : l i = e+τ • ∑ j, T.1 i j • J j (l j,param) := by
      change fderiv ℝ (s i) z v = _
      rw [(eq i).fderiv_eq]
      exact derivative _
    have bound (i) (t : Plane × Plane) : ‖J i t‖ ≤ K*‖t‖ :=
      (J i).le_of_opNorm_le (db i) t
    obtain ⟨st,out⟩ := coupled_base_variation J kp bp (mul_nonneg kp mp) small rk wt
      (fun i u => (bound i (u,0)).trans_eq (by simp [Prod.norm_def]))
      (fun i => (bound i (e,param)).trans (mul_le_mul_of_nonneg_left input kp)) eq'
    have en := (norm_fst_le _).trans input
    have pn := (norm_snd_le _).trans input
    constructor
    · intro i
      rw [show fderiv ℝ (W i) z = _ from (dW i).fderiv]
      apply norm_prod_le_iff.mpr
      refine ⟨?_,by change ‖param‖ ≤ _; linarith⟩
      change ‖l i‖ ≤ _
      linarith only [norm_le_norm_sub_add (l i) e,st i,en,mul_le_mul_of_nonneg_right small mp]
    · change ‖fderiv ℝ (fun x => q x+τ • ∑ j, T.2.1 j • f j x) z v-e‖ ≤ _
      rw [derivative,add_sub_cancel_left]
      exact out.trans_eq (by ring)
  obtain ⟨sa,oa⟩ := first a left
  obtain ⟨sb,ob⟩ := first b right
  let l := fun i => secondVariation (s i) z a b
  let k := fun i => secondVariation (f i) z a b
  have m0 := (norm_nonneg _).trans left
  have v0 := (norm_nonneg _).trans right
  have rate (j) : ‖k j‖ ≤ K*‖l‖+4*D*A*V := by
    change ‖secondVariation (fun x => field (W j x)) z a b‖ ≤ _
    rw [comp (g := W j) (hf j) (Wreg j),show secondVariation (W j) z a b = _ from prod (hs j) hp a b,par₂]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · exact ((J j).le_of_opNorm_le (db j) _).trans (mul_le_mul_of_nonneg_left (by
        simpa [Prod.norm_def,l] using norm_le_pi_norm l j) kp)
    · have bd := (ddb j _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (sa j) dp) (sb j)
          (norm_nonneg _) (by positivity))
      exact bd.trans_eq (by ring)
  have rows₂ (i) : l i = τ • ∑ j, T.1 i j • k j := by
    calc
      l i = _ := congr (rows.mono fun x hx => hx i) a b
      _ = _ := by rw [row hq reg,q₂,zero_add]
  have output₂ : secondVariation p z a b = τ • ∑ j, T.2.1 j • k j := by
    change secondVariation (fun x => q x+τ • ∑ j, T.2.1 j • f j x) z a b = _
    rw [row hq reg,q₂,zero_add]
  obtain ⟨st,out⟩ := forced_rows bp kp (by positivity) small rk wt rate rows₂
  exact ⟨st.trans_eq (by ring),output₂ ▸ out.trans_eq (by ring),oa,ob⟩

end SecondVariation
end
end RKPilot.SmallStep.CompactFold

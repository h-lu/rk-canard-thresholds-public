module
public import RKPilot.GeneralTableau.CriticalSlope
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.Collar

/-! Normal differentiation of the simultaneous rows and the weighted output. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

def liftHeight (φ : ℝ → ℝ) (ν x v : ℝ) : Plane := (x,φ x+ν*v)
def dividedHeight (φ : ℝ → ℝ) (ν : ℝ) (p : Plane) := (p.2-φ p.1)/ν

variable {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)}

/-- One row of the divided stage system (S2.11). -/
def dividedRow (φ : ℝ → ℝ) (J : Data ρ) (ν L τ x v : ℝ)
    (b : Fin n → ℝ) (S : Fin n → Plane) (p : Plane) : Prop :=
  let Y := fun j => dividedHeight φ ν (S j)
  let F := fun j => parts J ν (ν*L) (liftHeight φ ν (S j).1 (Y j))
  p.1 = x+τ*ν*∑ j, b j*((F j).1/ν) ∧
    dividedHeight φ ν p = v+τ*(∑ j, b j*(F j).2)-(φ p.1-φ x)/ν

/-- Substitution in the simultaneous physical equations works for every
stage row and for the weight row, with the same reconstructed stage points. -/
theorem divided_row {J : Data ρ} (φ : ℝ → ℝ) {ν : ℝ} (hν : 0 < ν)
    (L τ x v : ℝ) (b : Fin n → ℝ) (S : Fin n → Plane) :
    dividedRow φ J ν L τ x v b S
      (stepOutput b (vector J ν (ν*L)) τ (liftHeight φ ν x v) S) := by
  unfold dividedRow
  have iden (j : Fin n) : liftHeight φ ν (S j).1 (dividedHeight φ ν (S j)) = S j := by
    refine Prod.ext ?_ ?_
    · rfl
    change φ (S j).1+ν*(((S j).2-φ (S j).1)/ν) = _
    field_simp
    ring
  dsimp only
  simp_rw [iden]
  simp only [stepOutput,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sum,
    Prod.snd_sum,smul_eq_mul,liftHeight,dividedHeight,vector]
  constructor
  · rw [show (∑ j, b j*((parts J ν (ν*L) (S j)).1/ν)) =
        (∑ j, b j*(parts J ν (ν*L) (S j)).1)/ν by simp [Finset.sum_div,mul_div_assoc]]
    field_simp
  · simp_rw [show ∀ j, b j*(ν*(parts J ν (ν*L) (S j)).2) =
      ν*(b j*(parts J ν (ν*L) (S j)).2) by intro j; ring, ← Finset.mul_sum]
    field_simp
    ring

/-- Estimates for the physical field and its first derivative, retaining the
factor ν in the slow component and the sign of the vertical fast derivative. -/
structure SliceBounds (V : Plane → Plane) (ν d K η : ℝ) : Prop where
  bounded : ∀ z, ‖z‖ ≤ d → ‖V z‖ ≤ K
  lip : ∀ z z', ‖z‖ ≤ d → ‖z'‖ ≤ d → ‖V z-V z'‖ ≤ K*‖z-z'‖
  regular : ∀ z, ‖z‖ ≤ d → ContDiffAt ℝ ω V z
  derivative : ∀ z, ‖z‖ < d → let D := fderiv ℝ V z
    ‖D‖ ≤ K ∧ |(D (0,1)).1+1| ≤ η ∧ ∀ u, |(D u).2| ≤ ν*K*‖u‖

theorem field_slice (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    {d K η : ℝ} (box : FieldBox Ω ρ G d K η) (η0 : 0 ≤ η)
    {J : Data ρ} (hJ : J ∈ G) {ν lam : ℝ} (hν : ν ∈ Icc 0 1)
    (he : ν ≤ d) (hl : |lam| ≤ d) : SliceBounds (vector J ν lam) ν d K η := by
  let V := vector J ν lam
  have kp : 0 ≤ K := by linarith [box.bound_one]
  have mem {p : Plane} (hp : ‖p‖ ≤ d) := coords_le hp ((abs_of_nonneg hν.1).trans_le he) hl
  have part {p q : Plane} (hp : ‖p‖ ≤ d) (hq : ‖q‖ ≤ d) :
      ‖parts J ν lam p - parts J ν lam q‖ ≤ K*‖p-q‖ :=
    (box.lipschitz J hJ _ _ _ _ _ _ (mem hp) (mem hq)).trans (mul_le_mul_of_nonneg_left (coords_fixed ..) kp)
  have slow {p q : Plane} (hp : ‖p‖ ≤ d) (hq : ‖q‖ ≤ d) :
      |(V p).2-(V q).2| ≤ ν*K*‖p-q‖ := by
    change |ν*_-ν*_| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg hν.1,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (part hp hq)) hν.1
  have lp (p q : Plane) (hp : ‖p‖ ≤ d) (hq : ‖q‖ ≤ d) : ‖V p-V q‖ ≤ K*‖p-q‖ := by
    refine norm_prod_le_iff.mpr ⟨(norm_fst_le (parts J ν lam p-parts J ν lam q)).trans (part hp hq),(slow hp hq).trans ?_⟩
    rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hν.2
  have reg (p : Plane) (hp : ‖p‖ ≤ d) : ContDiffAt ℝ ω V p :=
    vector_analytic hn hJ (fun i => (box.contained _ (mem hp) i).trans (hΩ i).2)
  refine ⟨?_,lp,reg,?_⟩
  · intro p hp
    obtain ⟨f,g⟩ := norm_prod_le_iff.mp (box.bounded J hJ _ _ _ (mem hp))
    refine norm_prod_le_iff.mpr ⟨f,?_⟩
    change |ν*_| ≤ _
    rw [abs_mul,abs_of_nonneg hν.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hν.2).trans g
  · intro z hz
    let D := fderiv ℝ V z
    have df := ((reg z hz.le).differentiableAt (by decide)).hasFDerivAt
    have nh := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    have vline := df.fst.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    have dy := fast_vertical box η0 hJ hz ((abs_of_nonneg hν.1).trans_le he) hl vline.differentiableAt
    have hd : deriv (fun y => (parts J ν lam (z.1,y)).1) z.2 = (D (0,1)).1 := vline.deriv
    rw [hd,add_comm] at dy
    refine ⟨norm_fderiv_le_of_lip' ℝ kp (by filter_upwards [nh] with p hp using lp p z hp.le hz.le),dy,?_⟩
    have small := norm_fderiv_le_of_lip' ℝ (f := fun p => (V p).2) (mul_nonneg hν.1 kp)
      (by filter_upwards [nh] with p hp using slow hp.le hz.le)
    rw [df.snd.fderiv] at small
    exact fun u => ((ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp D).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right small (norm_nonneg _))

private theorem scalar_sum (b v : Fin n → ℝ) {B m : ℝ} (hb : ∑ j, |b j| ≤ B)
    (hm : 0 ≤ m) (bound : ∀ j, |v j| ≤ m) : |∑ j, b j*v j| ≤ B*m := by
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun j _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (bound j) (abs_nonneg (b j))))).trans
    (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hb hm))

/-- Differentiating a row along the initial divided height. -/
private theorem row_derivative {q : ℝ → Plane} {S : ℝ → Fin n → Plane}
    {V : Plane → Plane} {v τ : ℝ} {l : Fin n → Plane} {e : Plane}
    (dq : HasDerivAt q e v) (ds : ∀ j, HasDerivAt (fun u => S u j) (l j) v)
    (df : ∀ j, DifferentiableAt ℝ V (S v j)) (b : Fin n → ℝ) :
    HasDerivAt (fun u => stepOutput b V τ (q u) (S u))
      (e+τ • ∑ j, b j • fderiv ℝ V (S v j) (l j)) v :=
  dq.fun_add ((HasDerivAt.fun_sum (fun j _ =>
    ((df j).hasFDerivAt.comp_hasDerivAt v (ds j)).const_smul (b j))).const_smul τ)

/-- The two components of the weight row have a common signed time. The
fast component of the weighted derivative has negative sign even for signed
weights. The slow component retains an extra power of ν. -/
theorem coupled_normal_column {T : Table n} {V : Plane → Plane} {S : ℝ → Fin n → Plane}
    {q : ℝ → Plane} {v ν τ d K η B : ℝ} (slice : SliceBounds V ν d K η)
    (νp : 0 < ν) (k1 : 1 ≤ K) (b1 : 1 ≤ B) (η0 : 0 ≤ η) (ηb : B*η ≤ 1/8)
    (small : |τ| *B*K ≤ 1/2) (accuracy : 2*|τ| *B^2*K^2 ≤ 1/8)
    (row : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B) (one : ∑ j, T.2.1 j = 1)
    (dq : HasDerivAt q (0,ν) v) (reg : DifferentiableAt ℝ S v)
    (inside : ∀ j, ‖S v j‖ < d) (rows : ∀ᶠ u in 𝓝 v, Stages T.1 V τ (q u) (S u)) :
    let l := deriv S v
    let p := fun u => stepOutput T.2.1 V τ (q u) (S u)
    DifferentiableAt ℝ p v ∧ (∀ i, ‖l i-(0,ν)‖ ≤ 2*|τ| *B*K*ν) ∧
      ∃ a b : ℝ, a ∈ Icc (1/2) 2 ∧ |b| ≤ 2*B*K*ν ∧
        (deriv p v).1 = -(τ*ν*a) ∧ (deriv p v).2 = ν+τ*ν*b := by
  let l := deriv S v
  let e : Plane := (0,ν)
  let D := fun j => fderiv ℝ V (S v j)
  have kp : 0 ≤ K := by linarith
  have bp : 0 ≤ B := by linarith
  have en : ‖e‖ = ν := by simp [e,Prod.norm_def,Real.norm_eq_abs,abs_of_pos νp,νp.le]
  have ds := hasDerivAt_pi.mp reg.hasDerivAt
  have df := fun j => (slice.regular _ (inside j).le).differentiableAt (by decide)
  have db := fun j => slice.derivative _ (inside j)
  have rhs (b : Fin n → ℝ) := row_derivative (τ := τ) dq ds df b
  have eq (i : Fin n) : l i = e+τ • ∑ j, T.1 i j • (D j) (l j) :=
    (ds i).unique ((rhs (T.1 i)).congr_of_eventuallyEq (by filter_upwards [rows] with u hu using hu i))
  have bound (j : Fin n) : ‖(D j) (l j)‖ ≤ K*‖l‖ := ((D j).le_opNorm _).trans
    (mul_le_mul (db j).1 (norm_le_pi_norm l j) (norm_nonneg _) kp)
  have inc (i : Fin n) : ‖l i-e‖ ≤ (|τ| *B*K)*‖l‖ := by
    rw [eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ (row i) (by positivity) bound) (abs_nonneg τ)).trans_eq (by ring)
  have rough : ‖l‖ ≤ ν+(1/2)*‖l‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have tri := norm_le_norm_sub_add (l i) e
    rw [en] at tri
    linarith only [tri,inc i,mul_le_mul_of_nonneg_right small (norm_nonneg l)]
  have lbound : ‖l‖ ≤ 2*ν := by linarith
  have err (i : Fin n) : ‖l i-e‖ ≤ 2*|τ| *B*K*ν := (inc i).trans
    ((mul_le_mul_of_nonneg_left lbound (by positivity)).trans_eq (by ring))
  let W := ∑ j, T.2.1 j • (D j) (l j)
  have fast (j : Fin n) : |((D j) (l j)).1+ν| ≤ (2*|τ| *B*K^2+η)*ν := by
    have d := ((norm_fst_le _).trans ((D j).le_opNorm (l j-e))).trans
      (mul_le_mul (db j).1 (err j) (norm_nonneg _) kp)
    rw [Real.norm_eq_abs] at d
    have ez : e = ν • ((0,1) : Plane) := by ext <;> simp [e]
    have iden : ((D j) (l j)).1+ν = ((D j) (l j-e)).1+ν*(((D j) (0,1)).1+1) := by
      rw [map_sub,ez,map_smul]; simp; ring
    rw [iden]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos νp]
    nlinarith only [d,mul_le_mul_of_nonneg_left (db j).2.1 νp.le]
  have fsum : |W.1+ν| ≤ ν/4 := by
    have iden : W.1+ν = ∑ j, T.2.1 j*(((D j) (l j)).1+ν) := by
      simp [W,Prod.fst_sum,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,one]
    rw [iden]
    exact (scalar_sum _ _ wt (by positivity) fast).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right (add_le_add accuracy ηb) νp.le])
  have ssum : |W.2| ≤ (2*B*K*ν)*ν := by
    change |(∑ j, T.2.1 j • (D j) (l j)).2| ≤ _
    simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul]
    apply (scalar_sum _ _ wt (by positivity : 0 ≤ ν*K*(2*ν)) (fun j =>
      ((db j).2.2 _).trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm l j).trans lbound) (by positivity)))).trans_eq
    ring
  have dp := rhs T.2.1
  refine ⟨dp.differentiableAt,err,-W.1/ν,W.2/ν,?_,?_,?_,?_⟩
  · obtain ⟨lo,hi⟩ := abs_le.mp fsum
    exact ⟨(le_div_iff₀ νp).mpr (by linarith),(div_le_iff₀ νp).mpr (by linarith)⟩
  · rwa [abs_div,abs_of_pos νp,div_le_iff₀ νp]
  · rw [dp.deriv]; change 0+τ*W.1 = _; field_simp; ring
  · rw [dp.deriv]; change ν+τ*W.2 = _; field_simp

end
end RKPilot.SmallStep.CompactFold

module
public import RKPilot.Finite.RecurrenceLinear

/-! Differentiation of an infinite recurrence. The Taylor error is removed by iterating the local bound at each fixed index. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Recurrence
open scoped ContDiff BoundedContinuousFunction
variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s : Set P} {f : Rule P V} {u : P → ℕ → V} {c : ℝ≥0} {M : ℝ} {p : P}

def derivative (u : P → ℕ → V) (p : P) (i : ℕ) := fderiv ℝ (fun q => u q i) p

namespace Regular
variable (h : Regular s f u c M)
include h

theorem quotient (hp : p ∈ s) {J : ℕ → P →L[ℝ] V} (hj : Limited J)
    (eq : Fits (atParam (response f u) p) J) (i : ℕ) :
    HasFDerivAt (fun q => u q i) (J i) p := by
  let L := M/(1-(c:ℝ))
  have cp : (c:ℝ) < 1 := h.small
  have hn : 0 ≤ L := div_nonneg h.nonneg (by linarith)
  let R := fun (q : P) (j : ℕ) => u q j-u p j-J j (q-p)
  let e := fun (q : P) (j : ℕ) => ‖R q j‖
  have start : ∀ᶠ q in 𝓝 p, ∀ j, e q j ≤ (2*L)*‖q-p‖ := by
    filter_upwards [h.opened.mem_nhds hp] with q hq
    intro j
    have m := ((J j).le_opNorm (q-p)).trans
      (mul_le_mul_of_nonneg_right (h.linear_bound hp hj eq j) (norm_nonneg _))
    exact (norm_sub_le ..).trans ((add_le_add (h.bound hp hq j) m).trans_eq (by unfold L; ring))
  have step (j : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ q in 𝓝 p, e q j ≤ c*peak (e q) j + ε*‖q-p‖ := by
    let z := fun q => (q,block (u q) j)
    have b (q) (hq : q ∈ s) : ‖z q-z p‖ ≤ (1+L)*‖q-p‖ := by
      change max ‖q-p‖ ‖block (u q) j - block (u p) j‖ ≤ _
      have v : ‖block (u q) j-block (u p) j‖ ≤ L*‖q-p‖ :=
        peak_le (h.bound hp hq) j
      rw [add_mul,one_mul]
      exact max_le (le_add_of_nonneg_right (by positivity))
        (v.trans (le_add_of_nonneg_left (norm_nonneg _)))
    have cz : ContinuousAt z p := by
      have l : LipschitzOnWith ⟨1+L,by positivity⟩ z s := by
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha d hd
        rw [dist_eq_norm,dist_eq_norm]
        change max ‖a-d‖ ‖block (u a) j-block (u d) j‖ ≤ (1+L)*‖a-d‖
        rw [add_mul,one_mul]
        exact max_le (le_add_of_nonneg_right (by positivity))
          ((peak_le (h.bound hd ha) j).trans (le_add_of_nonneg_left (norm_nonneg _)))
      exact l.continuousOn.continuousAt (h.opened.mem_nhds hp)
    have small := ((h.diff p hp j (block (u p) j)).differentiableAt one_ne_zero).hasFDerivAt
    have u' := Asymptotics.isLittleO_iff.mp small.isLittleO
      (show 0 < ε/(1+L) by positivity)
    filter_upwards [h.opened.mem_nhds hp,cz.eventually u'] with q hq a
    let D := derivRule f p (u p) j
    have rem : ‖u q j-u p j-D (z q-z p)‖ ≤ ε*‖q-p‖ := by
      rw [← h.equation q hq j,← h.equation p hp j]
      refine a.trans ((mul_le_mul_of_nonneg_left (b q hq) (by positivity :
        0 ≤ ε/(1+L))).trans_eq ?_)
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have aux : R q j = (u q j-u p j-D (z q-z p)) + D (0,block (R q) j) := by
      have v : z q-z p = total (block J j) (q-p) + (0,block (R q) j) := by
        change (q-p,u q (j-1)-u p (j-1),u q j-u p j,u q (j+1)-u p (j+1)) =
          (q-p+0,J (j-1) (q-p)+R q (j-1),J j (q-p)+R q j,J (j+1) (q-p)+R q (j+1))
        simp [R]
      have a : D (total (block J j) (q-p)) = J j (q-p) :=
        DFunLike.congr_fun (eq j) _
      rw [v,map_add,a]
      unfold R; abel
    change ‖R q j‖ ≤ _
    rw [aux,add_comm ((c:ℝ)*peak (e q) j)]
    exact (norm_add_le ..).trans (add_le_add rem
      (derivative_contract (h.diff p hp j _) (h.contraction p hp j) _))
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  exact decay c.coe_nonneg cp (fun q => norm_nonneg (q-p)) start step i he

variable [CompleteSpace V]

theorem derivative_spec (hp : p ∈ s) :
    Limited (derivative u p) ∧ Fits (atParam (response f u) p) (derivative u p) := by
  obtain ⟨J,hj,e⟩ := h.linear hp
  have m : derivative u p = J := funext fun i => (h.quotient hp hj e i).fderiv
  rw [m]
  exact ⟨hj,e⟩

theorem derivative_bound (hp : p ∈ s) (i : ℕ) : ‖derivative u p i‖ ≤ M/(1-c) :=
  h.linear_bound hp (h.derivative_spec hp).1 (h.derivative_spec hp).2 i

theorem has_deriv (hp : p ∈ s) (i : ℕ) : HasFDerivAt (fun q => u q i) (derivative u p i) p :=
  h.quotient hp (h.derivative_spec hp).1 (h.derivative_spec hp).2 i

theorem derivative_cont (hp : p ∈ s) (i : ℕ) :
    ContinuousAt (fun q => derivative u q i) p := by
  let R := derivative u
  let e := fun q j => ‖R q j-R p j‖
  have start : ∀ᶠ q in 𝓝 p, ∀ j, e q j ≤ (2*(M/(1-c)))*1 := by
    filter_upwards [h.opened.mem_nhds hp] with q hq
    intro j
    exact (norm_sub_le ..).trans ((add_le_add (h.derivative_bound hq j)
      (h.derivative_bound hp j)).trans_eq (by ring))
  have step (j : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ q in 𝓝 p, e q j ≤ c*peak (e q) j + ε*1 := by
    have v (k) : ContinuousAt (fun q => u q k) p := (h.has_deriv hp k).continuousAt
    have w : ContinuousAt (fun q => (q,block (u q) j)) p :=
      continuousAt_id.prodMk ((v _).prodMk ((v _).prodMk (v _)))
    have m := ((h.diff p hp j (block (u p) j)).continuousAt_fderiv one_ne_zero).comp
      (x := p) (f := fun q => (q,block (u q) j)) w
    have b : ContinuousAt (fun q => atParam (response f u) q j (block (R p) j)) p :=
      m.clm_comp continuousAt_const
    have a := Metric.continuousAt_iff'.mp b ε he
    filter_upwards [h.opened.mem_nhds hp,a] with q hq aq
    have d := lipschitzWith_iff_norm_sub_le.mp
      (response_lipschitz (u := u) (h.diff q hq j _) (h.contraction q hq j))
        (block (R q) j) (block (R p) j)
    have fq : atParam (response f u) q j (block (R q) j) = R q j := (h.derivative_spec hq).2 j
    have fp : atParam (response f u) p j (block (R p) j) = R p j := (h.derivative_spec hp).2 j
    rw [dist_eq_norm,fp] at aq
    rw [fq] at d
    rw [mul_one]
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add d aq.le)
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  have a := decay c.coe_nonneg (show (c:ℝ) < 1 from h.small)
    (fun _ : P => zero_le_one) start step i (half_pos he)
  filter_upwards [a] with q hq
  rw [dist_eq_norm]
  exact hq.trans_lt (by linarith)

theorem smooth (hp : p ∈ s) (i : ℕ) : ContDiffAt ℝ 1 (fun q => u q i) p := by
  apply contDiffAt_one_iff.mpr
  exact ⟨fun q => derivative u q i,s,h.opened.mem_nhds hp,
    fun _ hq => (h.derivative_cont hq i).continuousWithinAt,fun _ hq => h.has_deriv hq i⟩
end Regular

end Recurrence

end
end RKPilot.Physical.Finite

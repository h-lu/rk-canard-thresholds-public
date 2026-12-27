module
public import RKPilot.Finite.Superposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The Volterra operator on the unit interval. An exponential majorant gives a small power, for arbitrary size of the coefficient. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Operator
open scoped ContDiff
variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev Time := ↥(Icc (0:ℝ) 1)
abbrev Curve (E : Type) [TopologicalSpace E] := C(Time,E)

def atTime (t : ℝ) : Time := projIcc 0 1 zero_le_one t

@[simp] theorem atTime_coe (t : Time) : atTime t = t :=
  projIcc_of_mem zero_le_one t.property

theorem atTime_val {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : (atTime t).val = t := by
  rw [atTime,projIcc_of_mem _ h]

def extend (f : Curve E) (t : ℝ) := f (atTime t)

omit [CompleteSpace E] [NormedSpace ℝ E] in
@[fun_prop] theorem extend_cont (f : Curve E) : Continuous (extend f) :=
  f.continuous.comp (continuous_projIcc (h := zero_le_one))

def integral (f : Curve E) (t : ℝ) := ∫ s in 0..t, extend f s

theorem integral_deriv (f : Curve E) (t : ℝ) : HasDerivAt (integral f) (extend f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((extend_cont f).intervalIntegrable _ _)
    ((extend_cont f).stronglyMeasurableAtFilter _ _) (extend_cont f).continuousAt

theorem integral_cont (f : Curve E) : Continuous (integral f) :=
  continuous_iff_continuousAt.mpr fun t => (integral_deriv f t).continuousAt

def primitive : Curve E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => integral x t,(integral_cont x).comp continuous_subtype_val⟩
      map_add' := fun x y => by
        ext t
        exact intervalIntegral.integral_add ((extend_cont x).intervalIntegrable 0 t)
          ((extend_cont y).intervalIntegrable 0 t)
      map_smul' := fun c x => by
        ext t
        exact intervalIntegral.integral_smul c (extend x) }
    1 (fun x => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t => ?_
      have a : ‖integral x t‖ ≤ ‖x‖*|t.val-0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => x.norm_coe_le_norm (atTime s)
      rw [sub_zero,abs_of_nonneg t.property.1] at a
      exact a.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2))

private theorem exp_majorant {M A : ℝ} (ha : 0 ≤ A) (t : Time) :
    (∫ s : ℝ in 0..t.val, M*(A*Real.exp (2*M*s))) ≤ A/2*Real.exp (2*M*t.val) := by
  let G := fun s => A/2*Real.exp (2*M*s)
  have e : (∫ s : ℝ in 0..t.val, M*(A*Real.exp (2*M*s))) = G t.val-G 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (by
      apply Continuous.intervalIntegrable; fun_prop)
    intro x _
    convert (((hasDerivAt_id' x).const_mul (2*M)).exp).const_mul (A/2) using 1
    ring
  rw [e]
  exact sub_le_self _ (by unfold G; positivity)

theorem power_control {B : Curve E →L[ℝ] Curve E} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ f : Curve E, ∀ t, ‖B f t‖ ≤ M*‖f t‖) (n : ℕ) (f : Curve E) (t : Time) :
    ‖((primitive (E := E)*B)^n) f t‖ ≤ (1/2:ℝ)^n*‖f‖*Real.exp (2*M*t.val) := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    have a : 0 ≤ 2*M*t.val := mul_nonneg (by positivity) t.property.1
    exact (f.norm_coe_le_norm t).trans (le_mul_of_one_le_right (norm_nonneg f)
      (Real.one_le_exp_iff.mpr a))
  | succ n ih =>
    let g := ((primitive (E := E)*B)^n) f
    let A := (1/2:ℝ)^n*‖f‖
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    change ‖∫ s : ℝ in 0..t.val, extend (B g) s‖ ≤ _
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    have c : Continuous (fun s : ℝ => M*(A*Real.exp (2*M*s))) := by fun_prop
    refine (intervalIntegral.integral_mono_on t.property.1
      ((extend_cont (B g)).norm.intervalIntegrable _ _) (c.intervalIntegrable _ _) ?_).trans ?_
    · intro s hs
      have e := ih (atTime s)
      rw [atTime_val (show s ∈ Icc 0 1 from ⟨hs.1,hs.2.trans t.property.2⟩)] at e
      exact (h g (atTime s)).trans (mul_le_mul_of_nonneg_left e hm)
    · refine (exp_majorant (M := M) (A := A) (by unfold A; positivity) t).trans_eq ?_
      unfold A; ring

theorem invert_small_power {A : E →L[ℝ] E} {n : ℕ} (h : ‖A^n‖ < 1) :
    (1-A).IsInvertible := by
  have c : Commute (∑ i ∈ Finset.range n, A^i) (1-A) :=
    Commute.sum_left _ _ _ fun i _ =>
      (Commute.one_right _).sub_right ((Commute.refl A).pow_left i)
  have t : IsUnit ((∑ i ∈ Finset.range n, A^i)*(1-A)) := by
    rw [geom_sum_mul_neg]
    exact ⟨Units.oneSub _ h,rfl⟩
  obtain ⟨u,e⟩ := (c.isUnit_mul_iff.mp t).2
  exact ⟨ContinuousLinearEquiv.ofUnit u,e⟩

theorem volterra_invertible {B : Curve E →L[ℝ] Curve E} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ f : Curve E, ∀ t, ‖B f t‖ ≤ M*‖f t‖) :
    (1-primitive (E := E)*B).IsInvertible := by
  have v : Tendsto (fun n : ℕ => (1/2:ℝ)^n*Real.exp (2*M)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (Real.exp (2*M))
  obtain ⟨n,hn⟩ := (v.eventually (gt_mem_nhds zero_lt_one)).exists
  refine invert_small_power (lt_of_le_of_lt
    (((primitive (E := E)*B)^n).opNorm_le_bound (by positivity) ?_) hn)
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  refine (power_control hm h n f t).trans ?_
  rw [mul_right_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity) t.property.2)) (by positivity)

end Operator

end
end RKPilot.Physical.Finite

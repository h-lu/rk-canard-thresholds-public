module
public import RKPilot.Finite.CarryTaylor

/-! A uniform cubic estimate for the oriented physical stages with no differentiation of a stage selector. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace
variable {X Y : Plane} {V : Plane → Plane}


variable {R : Rates} {δ : ℝ}

theorem average_le {w : Row} {a b : ℝ} (h : ∑ i, |w i| ≤ a) (g : ∀ i, ‖R i‖ ≤ b) :
    ‖average w R‖ ≤ a*b := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g := fun i => |w i| *b)
    fun i _ => ?_).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (g i) (abs_nonneg _)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h ((norm_nonneg _).trans (g 0))

def pointAt (T : Method) (X : Plane) (k : ℝ) (R : Rates) (i : Index) :=
  X + k • average (T.1 i) R

structure Short (T : Method) (V : Plane → Plane) (X : Plane) (k : ℝ) (R : Rates) (δ : ℝ) : Prop where
  regular : Rough V
  speed : ∀ i, ‖R i‖ ≤ 10
  rows : ∀ i, ∑ j, |T.1 i j| ≤ 2
  weights : ∑ i, |T.2.1 i| ≤ 2
  moments : Moments T δ
  start : X ∈ site
  range : ∀ i, pointAt T X k R i ∈ site
  law : ∀ i, R i = V (pointAt T X k R i)
  step : 0 ≤ k

namespace Short
variable (h : Short T V X k R δ)
include h

theorem jump (i : Index) : ‖pointAt T X k R i-X‖ ≤ 20*k := by
  rw [pointAt,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.step]
  exact (mul_le_mul_of_nonneg_left (average_le (h.rows i) h.speed) h.step).trans_eq (by ring)

theorem rate (i : Index) : ‖R i-V X‖ ≤ 2000*k := by
  rw [h.law i]
  exact (h.regular.line_bounds h.start (h.range i)).1.trans (by linarith only [h.jump i])

theorem centered (i : Index) :
    ‖pointAt T X k R i - X - k • (nodesOf T i • V X)‖ ≤ 4000*k^2 := by
  have e := average_le (R := fun i => R i-V X) (h.rows i) h.rate
  rw [pointAt,add_sub_cancel_left,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.step]
  simp only [average,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at e
  exact (mul_le_mul_of_nonneg_left e h.step).trans_eq (by ring)

theorem residual (i : Index) :
    ‖R i - V X - k • (nodesOf T i • jacobian V X (V X))‖ ≤ 10^6*k^2 := by
  have j := h.regular.line_bounds h.start (h.range i)
  have d := j.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h.jump i) 2) (by norm_num))
  have l := (h.regular.jac h.start _).trans
    (mul_le_mul_of_nonneg_left (h.centered i) (by norm_num))
  rw [map_sub,map_smul,map_smul] at l
  have t := norm_add_le_of_le d l
  rw [sub_add_sub_cancel,← h.law i] at t
  exact t.trans (by linarith only [sq_nonneg k])

theorem endpoint :
    ‖X+k • average T.2.1 R - quadratic V X k‖ ≤ 2*10^6*k^3 := by
  have b := mul_le_mul_of_nonneg_left (average_le
    (R := fun i => R i-V X-k • (nodesOf T i • jacobian V X (V X))) h.weights h.residual) h.step
  have eq : X+k • average T.2.1 R - quadratic V X k =
      k • average T.2.1 (fun i => R i-V X-k • (nodesOf T i • jacobian V X (V X))) := by
    have e (a c : ℝ) (Y : Plane) : a • k • c • Y = k • ((a*c) • Y) := by
      rw [smul_comm a k,mul_smul]
    simp only [average,smul_sub,e,Finset.sum_sub_distrib,← Finset.sum_smul,← Finset.smul_sum,
      h.moments.total,h.moments.linear,one_smul,quadratic]
    module
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.step]
  exact b.trans_eq (by ring)

theorem compare {g : ℝ → Plane} (j : flight V k g) (a : g 0 = X)
    (b : MapsTo g (Icc 0 k) site) :
    ‖X+k • average T.2.1 R - g k‖ ≤ 3*10^6*k^3 := by
  have d := h.regular.fly h.step j a b
  rw [← sub_sub_sub_cancel_right (X+k • average T.2.1 R) (g k) (quadratic V X k)]
  exact (norm_sub_le_of_le h.endpoint d).trans_eq (by ring)

end Short

end Carry

end
end RKPilot.Physical.Finite

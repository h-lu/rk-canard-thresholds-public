module
public import RKPilot.Finite.RayComplex

/-! Quantitative first and second derivatives along a physical scan line. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

open Motion Scan
open scoped Matrix.Norms.Elementwise
namespace Ray
variable {x v : Point} {t : ℝ} {w : Wing} (l : Ray t x v)

theorem bound_center {f : ℂ → ℂ} {g : ℝ → ℝ} {a : ℝ}
    (h : Cauchy.Estimate f (1/25) (1/10^5))
    (j : Cauchy.Mirror f (fun r => g r-a)) :
    ContDiffAt ℝ 2 g 0 ∧ |deriv g 0| ≤ 1/100 ∧ |deriv (deriv g) 0| ≤ 1/10 := by
  have e := (Jet.of_smooth (h.smooth j)).add (Jet.const a)
  have k := e.congr (γ := g) (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  rw [k.first.deriv,k.second.deriv,add_zero,add_zero]
  exact ⟨k.smooth,(h.first j).trans (by norm_num),(h.second j).trans (by norm_num)⟩

theorem copy {g f : ℝ → ℝ} {a b c : ℝ} (h : Motion.Bound g a b c) (e : f =ᶠ[𝓝 0] g) :
    Motion.Bound f a b c :=
  (h.jet.congr e).bound h.value h.first h.second

theorem line_jet (x y : ℝ) : Jet (fun t => x+t*y) x y 0 := Jet.line x y

include l

theorem P_bounds : |deriv (P t x v) 0| ≤ 1/100 ∧ |deriv (deriv (P t x v)) 0| ≤ 1/10 :=
  (bound_center (g := P t x v) (a := pCenter) l.ask_estimate
    (Eventually.of_forall fun r => by simp only [ask_real,Complex.ofReal_sub])).2

theorem time_identity :
    v.1.2*step x+x.1.2*deriv (duration x v) 0 = e*v.2.2 ∧
    2*v.1.2*deriv (duration x v) 0+x.1.2*deriv (deriv (duration x v)) 0 = 0 := by
  have i := (line_jet x.1.2 v.1.2).mul (Jet.of_smooth l.k_smooth)
  have j := (Jet.const e).mul (line_jet x.2.2 v.2.2)
  have h : ∀ᶠ r : ℝ in 𝓝 0, 0 < x.1.2+r*v.1.2 :=
    (line_jet x.1.2 v.1.2).first.continuousAt.eventually
      (lt_mem_nhds (by simpa using l.positive : 0 < x.1.2+0*v.1.2))
  have k := j.congr (γ := fun r => (x.1.2+r*v.1.2)*duration x v r) (by
    filter_upwards [h] with r hr
    simp only [duration,step,kStep,point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,mul_div_cancel₀ _ hr.ne'])
  simpa only [duration_zero,zero_mul,mul_zero,add_zero,zero_add] using (i.unique k).2

theorem time_bounds : Motion.Bound (duration x v) (1/4) 1 1 := by
  have i := l.time_identity
  have j : 1/2 ≤ x.1.2 := l.valid.arg.1
  have u : |step x| ≤ 1/4 := by rw [abs_of_nonneg l.legal.1]; exact l.band_k.2
  have m : |x.1.2*deriv (duration x v) 0| ≤ 1/8 := by
    rw [show x.1.2*deriv (duration x v) 0 = e*v.2.2-v.1.2*step x by linarith only [i.1]]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos e_pos]
    have b := mul_le_mul_of_nonneg_left l.z e_pos.le
    unfold e at b ⊢
    linarith only [b,mul_le_mul l.y u (abs_nonneg _) (by norm_num)]
  rw [abs_mul,abs_of_pos l.positive] at m
  have f : |deriv (duration x v) 0| ≤ 1/4 :=
    by linarith only [mul_le_mul_of_nonneg_right j (abs_nonneg (deriv (duration x v) 0)),m]
  refine ⟨l.k_smooth,by rw [duration_zero,Real.norm_eq_abs]; exact u,
    by rw [Real.norm_eq_abs]; exact f.trans (by norm_num),?_⟩
  have k := congrArg abs (eq_neg_of_add_eq_zero_right i.2)
  rw [abs_mul,abs_of_pos l.positive,abs_neg,mul_assoc,abs_mul,abs_mul,abs_of_pos (by norm_num :
    (0:ℝ) < 2)] at k
  rw [Real.norm_eq_abs]
  linarith only [k,mul_le_mul l.y f (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right j (abs_nonneg (deriv (deriv (duration x v)) 0))]
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite

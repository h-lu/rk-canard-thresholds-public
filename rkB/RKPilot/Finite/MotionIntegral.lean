module
public import RKPilot.Finite.MotionVelocity

/-! Two derivatives of a selected continuous trajectory as integral equations in the space of curves. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x u v : E} {f : E → F} {g : F → G} {h : ℝ → E}

open Operator
variable {j : ℝ → F} {a b c : F}

theorem Jet.linear (d : Jet h x u v) (L : E →L[ℝ] F) :
    Jet (fun t => L (h t)) (L x) (L u) (L v) := by
  refine ⟨congrArg L d.value,L.hasFDerivAt.comp_hasDerivAt 0 d.first,?_,
    L.contDiff.contDiffAt.comp _ d.smooth⟩
  apply (L.hasFDerivAt.comp_hasDerivAt 0 d.second).congr_of_eventuallyEq
  filter_upwards [d.smooth.eventually (by decide)] with t ht
  exact (L.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by decide)).hasDerivAt).deriv

namespace Flight
open Circle
variable {w : Wing} {a : ℝ → TimeData} {U V : ℝ → Curve Plane}

def rateAlong (w : Wing) (a : ℝ → TimeData) (U : ℝ → Curve Plane) (t : ℝ) :=
  fieldPath (clockField w) (a t) (U t)

theorem rate_value (w : Wing) (a : ℝ → TimeData) (U : ℝ → Curve Plane) (p : ℝ) (t : Time) :
    rateAlong w a U p t = clockField w (a p,t.val,U p t) := by
  have h (d : Time) : ContinuousAt (clockField w) (profile (a p,U p) d) :=
    (clock_smooth w).continuous.continuousAt
  rw [rateAlong,fieldPath,subst_eval h,profile_apply]

theorem rate_smooth (w : Wing) (h : ContDiffAt ℝ 2 a 0) (g : ContDiffAt ℝ 2 U 0) :
    ContDiffAt ℝ 2 (rateAlong w a U) 0 := by
  have m : ContDiffAt ℝ 2 (substPath (clockField w)) (profile (a 0,U 0)) :=
    subst_smooth 2 (fun _ => (clock_smooth w).contDiffAt)
  have s := (profile_smooth (P := TimeData) (E := Plane) 2).contDiffAt.comp 0 (h.prodMk g)
  exact m.comp (f := fun t => profile (a t,U t)) 0 s

theorem along_time (w : Wing) (h : ContDiffAt ℝ 2 a 0) (g : ContDiffAt ℝ 2 U 0) (t : Time) :
    Jet (fun s => clockField w (a s,t.val,U s t)) (clockField w (a 0,t.val,U 0 t))
      (deriv (rateAlong w a U) 0 t) (deriv (deriv (rateAlong w a U)) 0 t) := by
  rw [← rate_value w a U 0 t]
  exact ((Jet.of_smooth (rate_smooth w h g)).linear (ContinuousMap.evalCLM ℝ t)).congr
    (Eventually.of_forall fun u => (rate_value w a U u t).symm)

theorem integral_eq (h : ContDiffAt ℝ 2 a 0) (g : ContDiffAt ℝ 2 U 0)
    (e : ∀ᶠ p in 𝓝 (0:ℝ), Sol (clockField w) startTime (a p) (Operator.extend (U p))) :
    let S := fun t => startTime (a t)
    let R := rateAlong w a U
    deriv U 0 = primitive (deriv R 0) + constPath (deriv S 0) ∧
    deriv (deriv U) 0 = primitive (deriv (deriv R) 0) + constPath (deriv (deriv S) 0) := by
  have c : ContDiffAt ℝ 2 (fun t => startTime (a t)) 0 := h.snd.snd.snd
  have d := ((Jet.of_smooth (rate_smooth w h g)).linear primitive).add
    ((Jet.of_smooth c).linear constPath)
  have m : U =ᶠ[𝓝 0] fun t => primitive (rateAlong w a U t) + constPath (startTime (a t)) := by
    filter_upwards [e] with t ht
    have j : equation (clockField w) startTime (a t,U t) = 0 :=
      (eq_iff (fun _ => (clock_smooth w).contDiffAt)).mpr ht
    rw [equation,sub_eq_zero,sub_eq_iff_eq_add] at j
    exact j
  exact ((Jet.of_smooth g).unique (d.congr m)).2

theorem gronwall {J K : Curve Plane} {a : Plane} {d e : ℝ}
    (eq : J = primitive K + constPath a) (h : ‖a‖ ≤ d) (p : 0 ≤ e)
    (g : ∀ t, ‖K t‖ ≤ 5*‖J t‖+e) (t : Time) :
    ‖J t‖ ≤ 160*d+32*e := by
  let f := fun s => integral K s+a
  have v (u : Time) : J u = f u := by rw [eq]; rfl
  have b (s : ℝ) : HasDerivAt f (Operator.extend K s) s := (integral_deriv K s).add_const a
  have l := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f) (f' := Operator.extend K) (δ := d) (K := 5) (ε := e)
    (fun s _ => (b s).continuousAt.continuousWithinAt)
    (fun s _ => (b s).hasDerivWithinAt) (by simpa [f,integral] using h) (fun s hs => by
      have r := g (atTime s)
      rw [v,atTime_val (Ico_subset_Icc_self hs)] at r
      exact r) t t.property
  rw [sub_zero,gronwallBound_of_K_ne_0 (by norm_num)] at l
  have u : Real.exp (5*t.val) ≤ 160 := by
    refine (Real.exp_le_exp.mpr (show 5*t.val ≤ 5 by linarith only [t.property.2])).trans ?_
    have m : Real.exp 5 = Real.exp 1 ^ 5 := by simpa only [Nat.cast_ofNat,mul_one] using Real.exp_nat_mul 1 5
    rw [m]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 273/100 by linarith [Real.exp_one_lt_d9]) 5).trans (by norm_num)
  rw [v]
  exact l.trans (by linarith only [mul_le_mul_of_nonneg_left u ((norm_nonneg _).trans h),
    mul_le_mul_of_nonneg_left u p,p])

end Flight

end Motion

end
end RKPilot.Physical.Finite

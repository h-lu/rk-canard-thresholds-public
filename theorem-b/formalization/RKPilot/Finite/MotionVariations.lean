module
public import RKPilot.Finite.MotionIntegral

/-! The actual velocity column has norm at most five on the unit time interval. This controls the two trajectory variations by Gronwall. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
namespace Flight
open Circle Operator RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {b : ℝ} {η p k x z : ℝ → ℝ} {X V : Plane}

variable {a : ℝ → TimeData} {U : ℝ → Curve Plane}

theorem vertical_charge {w : Wing} {a : TimeData} {t : ℝ} {X : Plane}
    (he : a.1 ∈ slowBox) (hp : a.2.1 ∈ pBox) (hk : ‖a.2.2.1‖ ≤ 1/4)
    (hz : X.2 ∈ inside) (v : Plane) :
    ‖lin (clockField w) (a,t,X) (0,0,v)‖ ≤ 5*‖v‖ := by
  have c := Jet.along ((clock_smooth w).contDiffAt (x := (a,t,X))) ((0:TimeData),0,v)
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp c.first).norm
  have j : ∀ᶠ u : ℝ in 𝓝 0, (X+u • v).2 ∈ tube :=
    (Jet.line X v).first.continuousAt.snd.eventually (by simpa only [zero_smul,add_zero] using (show ∀ᶠ z in 𝓝 X.2, z ∈ tube from tube_inner hz))
  filter_upwards [j.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s i n
  simp only [zero_add,zero_smul,add_zero,Prod.smul_mk,smul_zero,Prod.mk_add_mk,clockField,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv]
  have q := velocity_lip w he hp (X := X+s • v) (Y := X) i (inside_tube hz)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at q
  rw [inv_mul_le_iff₀ (abs_pos.mpr (show s ≠ 0 from n))]
  exact (mul_le_mul hk q (norm_nonneg _) (by norm_num)).trans_eq (by ring)

structure Orbit (w : Wing) (a : ℝ → TimeData) (U : ℝ → Curve Plane) : Prop where
  ctrl : Inputs (fun t => (a t).1) (fun t => (a t).2.1) (fun t => (a t).2.2.1)
  smooth : ContDiffAt ℝ 2 a 0
  initial : Bound (fun t => startTime (a t)) 2 10000 1
  path : ContDiffAt ℝ 2 U 0
  law : ∀ᶠ p in 𝓝 (0:ℝ), Sol (clockField w) startTime (a p) (Operator.extend (U p))
  strip : ∀ t, (U 0 t).2 ∈ inside

namespace Orbit
variable (r : Orbit w a U)
include r

theorem equations (t : Time) :
    let F := clockField w
    let z := (a 0,t.val,U 0 t)
    let q := (deriv a 0,0,deriv U 0 t)
    let v := (deriv (deriv a) 0,0,deriv (deriv U) 0 t)
    deriv (rateAlong w a U) 0 t = lin F z q ∧
    deriv (deriv (rateAlong w a U)) 0 t = quad F z q + lin F z v := by
  have j := (Jet.of_smooth r.path).linear (ContinuousMap.evalCLM ℝ t)
  have e := ((Jet.of_smooth r.smooth).pair ((Jet.const t.val).pair j)).push (clock_smooth w).contDiffAt
  exact ((along_time w r.smooth r.path t).unique e).2

theorem drive (t : Time) (v : Plane) :
    ‖lin (clockField w) (a 0,t.val,U 0 t) (0,0,v)‖ ≤ 5*‖v‖ :=
  vertical_charge r.ctrl.arg r.ctrl.pin r.ctrl.step.value (r.strip t) v

theorem affine (t : Time) (v : Plane) (s : b = 0 ∨ b = 1) (h : ‖v‖ ≤ 10^7*b) :
    let F := clockField w
    let z := (a 0,t.val,U 0 t)
    let q := (deriv a 0,0,v)
    ‖lin F z q‖ ≤ 10+10^17*b ∧
    ‖quad F z q + lin F z (deriv (deriv a) 0,0,0)‖ ≤ 10^36 := by
  have j := ((Jet.of_smooth r.smooth).pair ((Jet.const t.val).pair
    (Jet.line (U 0 t) v))).push (clock_smooth w).contDiffAt
  have l := r.ctrl.forcing w (X := U 0 t) (inside_tube (r.strip t)) s h
  exact ⟨by rw [← j.first.deriv]; exact l.first,
    by rw [← j.second.deriv]; exact l.second⟩

theorem speed (t : Time) : ‖deriv U 0 t‖ ≤ 1700000 := by
  have e := (integral_eq r.smooth r.path r.law).1
  refine (gronwall e r.initial.first (by norm_num : (0:ℝ) ≤ 10) ?_ t).trans (by norm_num)
  intro u
  have b := (r.affine u 0 (Or.inl rfl) (by simp)).1
  simp only [mul_zero,add_zero] at b
  have d := r.drive u (deriv U 0 u)
  rw [(r.equations u).1]
  have i : (deriv a 0,(0:ℝ),deriv U 0 u) =
      ((0:TimeData),0,deriv U 0 u) + (deriv a 0,0,0) := by simp
  rw [i,lin,map_add]
  exact (norm_add_le ..).trans (add_le_add d b)

theorem bend (t : Time) : ‖deriv (deriv U) 0 t‖ ≤ 10^39 := by
  have e := (integral_eq r.smooth r.path r.law).2
  refine (gronwall e r.initial.second (by norm_num : (0:ℝ) ≤ 10^36) ?_ t).trans (by norm_num)
  intro u
  have b := (r.affine u (deriv U 0 u) (Or.inr rfl) ((r.speed u).trans (by norm_num))).2
  have d := r.drive u (deriv (deriv U) 0 u)
  rw [(r.equations u).2]
  have i : (deriv (deriv a) 0,(0:ℝ),deriv (deriv U) 0 u) =
      (deriv (deriv a) 0,0,0) + ((0:TimeData),0,deriv (deriv U) 0 u) := by simp
  rw [i,lin,map_add,← add_assoc,add_comm]
  exact (norm_add_le ..).trans (add_le_add d b)

end Orbit

end Flight

end Motion

end
end RKPilot.Physical.Finite

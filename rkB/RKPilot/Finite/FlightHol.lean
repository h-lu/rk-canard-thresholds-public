module
public import RKPilot.Finite.FlightSolve
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphy along arbitrary analytic curves by a uniform limit of explicit Picard iterates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

def picard (a : Data ℂ) (s B : ℂ) (p : Pair) : ℕ → Rates
  | 0 => 0
  | n+1 => act a s B p (picard a s B p n)

theorem picard_control {a : Data ℂ} {s B : ℂ} {p : Pair} (l : Room s B p)
    (b : Params a) (n : ℕ) : ‖picard a s B p n‖ ≤ 12 ∧
    ‖solve a s B p-picard a s B p n‖ ≤ (3/10)^n*12 := by
  induction n with
  | zero => simpa [picard] using l.bound b
  | succ n ih =>
    refine ⟨l.into b ih.1,?_⟩
    have k := l.contract b (l.bound b) ih.1
    rw [l.fixed b] at k
    rw [picard,pow_succ]
    linarith only [k,ih.2]

variable {a : ℂ → Data ℂ} {s B : ℂ → ℂ} {p v : ℂ → Pair} {X : ℂ → Rates} {z : ℂ}

structure Arc (a : ℂ → Data ℂ) (s B : ℂ → ℂ) (p : ℂ → Pair) (z : ℂ) : Prop where
  room : Room (s z) (B z) (p z)
  table : Params (a z)
  slow : DifferentiableAt ℂ s z
  price : DifferentiableAt ℂ B z
  site : DifferentiableAt ℂ p z
  step : DifferentiableAt ℂ (fun i => (a i).h) z
  matrix : ∀ j k, DifferentiableAt ℂ (fun i => (a i).A j k) z

theorem advance_diff (d : DifferentiableAt ℂ s z) (e : DifferentiableAt ℂ p z)
    (k : DifferentiableAt ℂ v z) :
    DifferentiableAt ℂ (fun i => advance (s i) (p i) (v i)) z := by
  unfold advance rise; fun_prop

theorem velocity_diff (d : DifferentiableAt ℂ s z) (e : DifferentiableAt ℂ B z)
    (k : DifferentiableAt ℂ p z) (m : Tube (p z)) :
    DifferentiableAt ℂ (fun i => velocity (s i) (B i) (p i)) z := by
  unfold velocity gain drift top factor; fun_prop (disch := exact denom_ne m.x)

namespace Arc
variable (h : Arc a s B p z)
include h

theorem act_diff (k : DifferentiableAt ℂ X z) (l : ‖X z‖ ≤ 12) :
    DifferentiableAt ℂ (fun i => act (a i) (s i) (B i) (p i) (X i)) z := by
  apply differentiableAt_pi.mpr
  intro j
  have u : DifferentiableAt ℂ (fun i => mix (a i) (X i) j) z := by
    unfold mix combine
    apply h.step.smul
    exact DifferentiableAt.fun_sum fun t _ => (h.matrix j t).smul (differentiableAt_pi.mp k t)
  exact velocity_diff h.slow h.price (advance_diff h.slow h.site u)
    (h.room.shift (mix_cap h.table l j))

theorem picard_diff (n : ℕ) :
    DifferentiableAt ℂ (fun i => picard (a i) (s i) (B i) (p i) n) z := by
  induction n with
  | zero => exact differentiableAt_const _
  | succ n ih => exact h.act_diff ih (picard_control h.room h.table n).1

omit h in
theorem solve_diff (k : ∀ᶠ i in 𝓝 z, Arc a s B p i) :
    DifferentiableAt ℂ (fun i => solve (a i) (s i) (B i) (p i)) z := by
  obtain ⟨U,l,o,b⟩ := _root_.mem_nhds_iff.mp k
  have v : TendstoUniformlyOn (fun n i => picard (a i) (s i) (B i) (p i) n)
      (fun i => solve (a i) (s i) (B i) (p i)) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have e : Tendsto (fun n : ℕ => (3/10:ℝ)^n*12) atTop (𝓝 (0*12)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    filter_upwards [e.eventually (gt_mem_nhds (by simpa using hε : (0:ℝ)*12 < ε))] with n hn
    intro i hi
    rw [dist_eq_norm]
    have j : Arc a s B p i := l hi
    exact lt_of_le_of_lt (picard_control j.room j.table n).2 hn
  refine (v.tendstoLocallyUniformlyOn.differentiableOn ?_ o).differentiableAt (o.mem_nhds b)
  exact Eventually.of_forall fun n i hi =>
    (Arc.picard_diff (show Arc a s B p i from l hi) n).differentiableWithinAt

omit h in
theorem step_diff (k : ∀ᶠ i in 𝓝 z, Arc a s B p i) :
    DifferentiableAt ℂ (fun i => Flight.step (a i) (s i) (B i) (p i)) z := by
  have j := k.self_of_nhds
  have v := solve_diff k
  apply advance_diff j.slow j.site
  unfold total combine
  apply j.step.smul
  exact DifferentiableAt.fun_sum fun t _ =>
    (differentiableAt_const (weights t:ℂ)).smul (differentiableAt_pi.mp v t)

end Arc
end Inner.Flight


end
end RKPilot.Physical.Finite

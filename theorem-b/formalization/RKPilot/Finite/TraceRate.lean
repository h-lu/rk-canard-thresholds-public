module
public import RKPilot.Finite.TracePower

/-! For a smooth RK mean rate the time derivative of the local error is second order. Joint limits here permit the stage data to move with the step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : P} {v : ℝ × P}

def dt (f : ℝ × P → E) (a : ℝ × P) := deriv (fun t => f (t,a.2)) a.1

theorem time_deriv {f : ℝ × P → E} {n : ℕ∞ω} (c : ContDiffAt ℝ n f v) (hn : n ≠ 0) :
    HasDerivAt (fun t => f (t,v.2)) (dt f v) v.1 :=
  ((c.comp v.1 (by fun_prop : ContDiffAt ℝ n (fun t => (t,v.2)) v.1)).differentiableAt hn).hasDerivAt

theorem dt_smooth {f : ℝ × P → E} {m n : ℕ∞ω} (c : ContDiffAt ℝ n f v)
    (h : m+1 ≤ n) (a : n ≠ ∞) : ContDiffAt ℝ m (dt f) v := by
  refine ((c.fderiv_right h).clm_apply (contDiffAt_const (c := ((1:ℝ),(0:P))))).congr_of_eventuallyEq ?_
  filter_upwards [c.eventually a] with x hx
  have b : n ≠ 0 := by
    rintro rfl
    have k : (1 : ℕ∞ω) ≤ m + 1 := le_add_self
    exact (by decide : ¬ (1 : ℕ∞ω) ≤ 0) (k.trans h)
  exact ((hx.differentiableAt b).hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv

theorem pair_quotient {P : Type} {l : Filter P} {f g : ℝ × P → Plane} {c : Plane}
    (a : ∀ᶠ p in l, f (0,p) = 0 ∧ ContinuousAt (fun t => f (t,p)) 0)
    (d : ∀ᶠ v in near l, HasDerivAt (fun t => f (t,v.2)) (g v) v.1)
    (b : Tendsto g (near l) (𝓝 c)) :
    Tendsto (fun v => v.1⁻¹ • f v) (near l) (𝓝 c) := by
  simpa using pair_step (n := 0) a d (c := c) (by simpa using b)

def defect (A B : ℝ × P → Plane) (a : ℝ × P) := A a + a.1 • dt A a - B a

variable {A B : ℝ × P → Plane}

theorem defect_limit (hA : ContDiffAt ℝ 2 A (0,p)) (hB : ContDiffAt ℝ 2 B (0,p))
    (law : ∀ᶠ q in 𝓝 p, A (0,q) = B (0,q) ∧ 2 • dt A (0,q) = dt B (0,q)) :
    Tendsto (fun a => (a.1^2)⁻¹ • defect A B a) (near (𝓝 p))
      (𝓝 ((2:ℝ)⁻¹ • (3 • dt (dt A) (0,p) - dt (dt B) (0,p)))) := by
  let G := fun a => 2 • dt A a - dt B a
  let H := fun a => 2 • dt (dt A) a - dt (dt B) a
  have a := dt_smooth (m := 1) hA (by decide) (by decide)
  have b := dt_smooth (m := 1) hB (by decide) (by decide)
  have c := (dt_smooth (m := 0) a (by decide) (by decide)).continuousAt
  have d := (dt_smooth (m := 0) b (by decide) (by decide)).continuousAt
  have u : Tendsto (fun q : P => ((0:ℝ),q)) (𝓝 p) (𝓝 (0,p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have s := (a.eventually (by decide)).and (b.eventually (by decide))
  have dg : ∀ᶠ v in 𝓝 ((0:ℝ),p), HasDerivAt (fun t => G (t,v.2)) (H v) v.1 := by
    filter_upwards [s] with x e
    exact ((time_deriv e.1 (by decide)).const_smul (2:ℕ)).sub (time_deriv e.2 (by decide))
  have w : Tendsto (fun v => v.1⁻¹ • G v) (near (𝓝 p)) (𝓝 (H (0,p))) := by
    refine pair_quotient (g := H) ?_ (tends_input.eventually dg) ?_
    · filter_upwards [law,u.eventually dg] with q hq k
      exact ⟨sub_eq_zero.mpr hq.2,k.continuousAt⟩
    exact ((c.tendsto.const_smul (2:ℕ)).sub d.tendsto).comp tends_input
  let J := fun v : ℝ × P => G v + v.1 • dt (dt A) v
  have dj : ∀ᶠ v in 𝓝 ((0:ℝ),p),
      HasDerivAt (fun t => defect A B (t,v.2)) (J v) v.1 := by
    filter_upwards [s,hA.eventually (by decide),hB.eventually (by decide)] with x e i j
    have z := ((time_deriv i (by decide)).add
      ((hasDerivAt_id' x.1).smul (time_deriv e.1 (by decide)))).sub (time_deriv j (by decide))
    apply z.congr_deriv
    simp only [G,J,one_smul,two_smul]
    abel
  rw [show (2:ℝ) = (↑(1:ℕ):ℝ)+1 by norm_num]
  refine pair_step (f := defect A B) (g := J) (n := 1)
    (c := 3 • dt (dt A) (0,p) - dt (dt B) (0,p)) ?_ (tends_input.eventually dj) ?_
  · filter_upwards [law,u.eventually dj] with q hq k
    exact ⟨by simp [defect,hq.1],k.continuousAt⟩
  have m := w.add (c.tendsto.comp tends_input)
  have n : H (0,p) + dt (dt A) (0,p) = 3 • dt (dt A) (0,p) - dt (dt B) (0,p) := by
    unfold H; abel
  rw [← n]
  apply m.congr'
  filter_upwards [positive (𝓝 p)] with t ht
  simp [J,smul_add,inv_smul_smul₀ ht.ne']

end Trace

end
end RKPilot.Physical.Finite

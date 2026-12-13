module
public import RKPilot.Finite.MotionPeriodic

/-! Bounds independent of the length of the incoming chain. The first and second derivatives are propagated in the physical distance variable. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

open Carry

theorem rescale_size (u : Plane) :
    size scale (u.1,angle u.2) ≤ 3*size scale u := by
  apply max_le
  · exact (first_le scale u).trans (by linarith only [size_ge scale u])
  change |angle u.2| ≤ _
  rw [angle,abs_div,abs_neg,abs_of_pos (by norm_num [width] : 0 < width)]
  rw [div_le_iff₀ (by norm_num [width] : 0 < width)]
  refine (second_le scale u).trans ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (size_ge scale u) (by norm_num [width])

namespace Road
variable (r : Road w)

def RawCost := ∀ x ∈ run, Charge r.raw r.start.k x (r.inner (base x))
structure Cost : Prop where
  outer : r.PeriodicCost
  raw : r.RawCost

theorem predecessor (h : x ∈ run) (e : x ≤ 418/10000)
    {n : ℕ} {z : ℝ} (a : r.start.Reach (r.p 0) (n+1) x z) :
    ∃ v ∈ run, r.arrive v = x ∧ r.start.Reach (r.p 0) n v (r.inner (base v)) := by
  obtain ⟨t,u,b,m,_⟩ := a.pre (by linarith)
  refine ⟨t,⟨by linarith only [m,b.progress.2.1,h.1],by linarith only [m,b.progress.2.2,e]⟩,?_,?_⟩
  · rw [arrive,Setup.landing,b.sheet_eq]
    exact m
  rwa [← b.sheet_eq] at b

theorem induction_run (P : ℝ → Prop) (entry : ∀ x ∈ run, 418/10000 < x → P x)
    (push : ∀ x ∈ run, r.arrive x ∈ run → P x → P (r.arrive x))
    (h : x ∈ run) : P x := by
  obtain ⟨n,a⟩ := r.start.covered (r.valid 0)
  have z := a x (run_sub h)
  clear a
  induction n generalizing x with
  | zero =>
    generalize r.start.sheet (r.p 0) x = u at z
    cases z with
    | seed _ _ i => exact entry _ h i.1
  | succ n ih =>
    rcases lt_or_ge (418/10000) x with b|b
    · exact entry _ h b
    obtain ⟨v,hv,rfl,e⟩ := r.predecessor h b z
    exact push _ hv h (ih hv e)

theorem fine_side (h : x ∈ run) : |side r.inner x| ≤ 5070 :=
  (r.inner_side h).trans (RK.cap_upper (run_sub h))

theorem raw_invert (a : r.RawCost) (h : x ∈ run) (d : r.arrive x ∈ run)
    (p : |param r.inner x| ≤ 10^19) :
    Invert r.raw r.inner x scale (keep r.start.η r.start.k x) := by
  have l := r.link (run_sub h) d.1.le
  have b := mul_pos l.ep l.kp
  refine invert (τ := 5*r.start.η*r.start.k) l.keep_pos l.keep_mem.2
    (by have := l.ep; have := l.kp; positivity) ?_ ?_
  · have c := mul_le_mul_of_nonneg_left (cap_le h.1.le) b.le
    unfold keep Carry.loss
    have j := r.raw_base h d
    unfold RK.compression at j
    linarith only [j,c]
  rw [land_horizontal]
  refine scalar_charge (r.raw_up (run_sub h) (r.inner_height (run_sub h))).1 p (a x h).lateral ?_
  unfold scale
  linarith only [mul_le_mul_of_nonneg_right l.slow.1 l.kp.le,l.kp]

namespace Cost
variable {r : Road w} (a : r.Cost)
include a

theorem first (h : x ∈ run) : |param r.inner x| ≤ 10^19*full x := by
  refine r.induction_run (fun t => |param r.inner t| ≤ 10^19*full t) ?_ ?_ h
  · intro t ht e
    have v := (r.entry_jets ht e horizontal).1
    rw [show (horizontal.1,angle horizontal.2) = horizontal by simp [horizontal,angle]] at v
    change param r.inner t = param r.incident (angle t) at v
    rw [v]
    linarith only [(full_mem ht.1.le).1,a.outer.slope (angle t)]
  intro t ht d ih
  have l := r.link (run_sub ht) d.1.le
  have z := l.full_budget.zeroth
  have s := (r.raw_graph ht d).param_step (r.raw_factor ht d) ih
    ((a.raw t ht).cost l.kp (r.fine_side d))
  have u := mul_le_mul_of_nonneg_right
    (mul_le_mul (full_mem ht.1.le).1 l.slow.1 (by norm_num) l.full_budget.positive.le) l.kp.le
  exact s.trans (by linarith only [z,u,l.kp])

theorem fixed (h : x ∈ run) : |param r.inner x| ≤ 10^19 :=
  (a.first h).trans (mul_le_of_le_one_right (by norm_num) (full_mem h.1.le).2)

theorem valid (h : x ∈ run) (d : r.arrive x ∈ run) :
    Invert r.raw r.inner x scale (keep r.start.η r.start.k x) :=
  r.raw_invert a.raw h d (a.fixed h)

theorem second (h : x ∈ run) : Second r.inner x scale (10^85*full x) := by
  refine r.induction_run (fun t => Second r.inner t scale (10^85*full t)) ?_ ?_ h
  · intro t ht e u
    rw [(r.entry_jets ht e u).2]
    refine (a.outer.bend (angle t) _).trans ?_
    have j := pow_le_pow_left₀ (size_ge _ _) (rescale_size u) 2
    refine (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 10^80)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [(full_mem ht.1.le).1]) (sq_nonneg _)
  intro t ht d ih
  have l := r.link (run_sub ht) d.1.le
  have z := l.full_budget.factor
  have u := mul_le_mul_of_nonneg_right
    (mul_le_mul (full_mem ht.1.le).1 l.slow.1 (by norm_num) l.full_budget.positive.le) l.kp.le
  exact (r.raw_graph ht d).second_step (a.valid ht d) (r.raw_factor ht d) ih
    ((a.raw t ht).hessian l.kp (r.fine_side d) (a.fixed ht) (r.fine_side ht))
    (by linarith only [u,z,l.kp]) (by have := l.full_budget.next_pos; positivity)

theorem bend (h : x ∈ run) : Second r.inner x scale (10^85) :=
  fun u => (a.second h u).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (full_mem h.1.le).2) (sq_nonneg _))

end Cost
end Road

end Motion

end
end RKPilot.Physical.Finite

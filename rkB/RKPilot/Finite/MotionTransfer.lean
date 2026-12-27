module
public import RKPilot.Finite.MotionProfile

/-! Two weighted derivative inductions, valid up to arbitrarily small positive target distances. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
open Carry (tip central extended collar sharp)
variable {w : Wing} {x y z : ℝ} {r : Road w} {S : Surface}

namespace Road
variable {b : ℝ}

theorem core_induction (r : Road w) (P : ℝ → Prop)
    (edge : ∀ x ∈ run, x ∈ Carry.collar → P x)
    (step : ∀ x ∈ run, x ∈ central → r.arrive x ∈ run → P x → P (r.arrive x))
    (h : x ∈ run) (j : x ∈ central) : P x := by
  obtain ⟨n,a⟩ := r.start.covered (r.valid 0)
  have z := a x (run_sub h)
  clear a
  induction n generalizing x with
  | zero =>
    generalize r.start.sheet (r.p 0) x = u at z
    cases z with
    | seed _ _ i => unfold central tip at j; linarith only [i.1,j.2]
  | succ n ih =>
    rcases le_total (tip-3/10^6) x with g|g
    · exact edge _ h ⟨g,j.2⟩
    have e : x ≤ 418/10000 := by unfold tip at g; linarith
    obtain ⟨v,hv,rfl,k⟩ := r.predecessor h e z
    have t : v ∈ central := ⟨hv.1.le,(sub_le_sub_iff_right _).mp ((r.link (run_sub hv) h.1.le).travel.trans g)⟩
    exact step _ hv t h (ih hv t k)

theorem value_budget (l : Carry.Link r.start.η r.start.k x y) (g : x ≤ tip) (hb : 0 ≤ b) :
    Carry.normal r.start.η r.start.k x*(r.weight x*b)+1/10^5*r.start.k*r.weight x*b ≤
      r.weight y*b*Carry.keep r.start.η r.start.k x := by
  have u := l.sharp_budget g
  have ineq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l.slow.1
    (mul_pos l.kp u.positive).le) hb
  unfold weight
  linarith only [ineq,mul_le_mul_of_nonneg_right u.first hb,
    mul_nonneg (mul_pos l.kp u.positive).le hb]

theorem bend_budget (l : Carry.Link r.start.η r.start.k x y) (g : x ≤ tip) :
    Carry.normal r.start.η r.start.k x*(r.weight x*bendTol)+1/10^90*r.start.k*r.weight x+
      r.weight y*coarseTol*(10^28*r.start.k) ≤
      r.weight y*bendTol*Carry.keep r.start.η r.start.k x^2 := by
  have u := l.sharp_budget g
  have ineq := mul_le_mul_of_nonneg_right l.slow.1 (mul_pos l.kp u.positive).le
  unfold weight bendTol coarseTol
  linarith only [ineq,u.factor,mul_pos l.kp u.positive,mul_le_mul_of_nonneg_right (weight_ratio l) l.kp.le]

namespace Profile
variable (a : r.Profile S)
include a

theorem crude (h : x ∈ run) (i : x ∈ central) :
    First (error r.inner S) x scale 20000 :=
  by simpa only [show (10:ℝ)^4+10^4=20000 by norm_num] using first_add (r.sheet h) (a.smooth x i)
      (axis_size (a.mild.cost.fixed h) (r.fine_side h)) (a.first x i)

theorem propagate_first (h : x ∈ run) (j : x ∈ central)
    (hb : fineTol ≤ b) (p : r.Tangent S b) :
    First (error r.inner S) x scale (r.weight x*b) := by
  have bp : 0 < b := lt_of_lt_of_le (by norm_num [fineTol]) hb
  refine r.core_induction (fun t => First (error r.inner S) t scale (r.weight t*b)) ?_ ?_ h j
  · intro t ht i u
    refine (a.crude ht (Carry.collar_sub i) u).trans (mul_le_mul_of_nonneg_right ?_ (size_ge ..))
    exact le_trans (by norm_num [fineTol]) (mul_le_mul (Carry.sharp_in r.start.slow i.1 (run_sub ht))
      hb (by norm_num [fineTol]) (Real.exp_pos _).le)
  intro t ht i d ih
  have l := r.link (run_sub ht) d.1.le
  have q : r.arrive t ∈ central := ⟨d.1.le,l.fall.le.trans i.2⟩
  have v : |side S (r.arrive t)| ≤ Carry.roof t :=
    (a.lateral _ q).trans (by unfold Carry.roof; linarith only [sq_nonneg t])
  exact (r.raw_graph ht d).first_bound (a.smooth _ i) (a.smooth _ q) ih (a.mild.cost.valid ht d)
    (r.raw_normal (run_sub ht) v (r.inner_height (run_sub ht))) (p t i _ (a.near i))
    (value_budget l i.2 bp.le) (mul_pos (Real.exp_pos _) bp).le

theorem propagate_second (h : x ∈ run) (j : x ∈ central)
    (p : r.Tangent S coarseTol) (m : r.Curvature S) :
    Second (error r.inner S) x scale (r.weight x*bendTol) := by
  have i := show fineTol ≤ coarseTol by norm_num [fineTol,coarseTol]
  refine r.core_induction (fun t => Second (error r.inner S) t scale (r.weight t*bendTol)) ?_ ?_ h j
  · intro t ht k u
    have s := Carry.collar_sub k
    have b := second_add (r.sheet ht) (a.smooth t s) (a.mild.cost.bend ht) (a.second _ s)
    refine (b u).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact le_trans (by norm_num [bendTol])
      (mul_le_mul_of_nonneg_right (Carry.sharp_in r.start.slow k.1 (run_sub ht)) (by norm_num [bendTol]))
  intro t ht k d ih
  have l := r.link (run_sub ht) d.1.le
  have q : r.arrive t ∈ central := ⟨d.1.le,l.fall.le.trans k.2⟩
  exact (r.raw_graph ht d).second_bound (a.smooth _ k) (a.smooth _ q) ih (a.mild.cost.valid ht d)
    (r.raw_factor ht d)
    (fun u => m t k _ (a.near k) u _ (a.propagate_first ht k i p u) (a.crude ht k u))
    (side_le (a.propagate_first d q i p)) (a.mild.landing_curve ht (a.second t k))
    (bend_budget l k.2) (mul_nonneg (Real.exp_pos _).le (by norm_num [bendTol]))

end Profile
end Road

end Motion

end
end RKPilot.Physical.Finite

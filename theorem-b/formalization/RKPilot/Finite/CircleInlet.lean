module
public import RKPilot.Finite.CircleGraph

/-! Uniqueness among all continuous map inlets in the frozen physical strip, with quantitative dependence on attack. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

theorem compare_inlet (hp : p ∈ pBox) (hq : q ∈ pBox) {g : ℝ → ℝ}
    (per : Function.Periodic g 2) (cont : Continuous g) (ht : ∀ x, g x ∈ tube)
    (back : ∀ x, ∃ y, r.advance p (y,g y) = (x,g x)) (x : ℝ) :
    |g x-r.inlet q x| ≤ 17*r.η*|p-q| := by
  have a := r.inlet_spec hq
  have c : Continuous (fun t => |g t-r.inlet q t|) := (cont.sub a.cone.lip.continuous).abs
  obtain ⟨u,_,m⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)) c.continuousOn
  let M := |g u-r.inlet q u|
  have max' (t : ℝ) : |g t-r.inlet q t| ≤ M := by
    rw [← periodic_phase per t,← periodic_phase a.per t]
    exact m (Ico_subset_Icc_self (phase_in t))
  obtain ⟨y,hy⟩ := back u
  have dif := r.regraph_compare hp hq a.toAdmissible a.cone a.image y (ht y)
  rw [hy] at dif
  have step : M ≤ r.shrink*M + 32/100*r.k*r.η*|p-q| :=
    dif.trans (add_le_add_left (mul_le_mul_of_nonneg_left (max' y) r.shrink_pos.le) _)
  refine (max' x).trans (le_of_mul_le_mul_left ?_ r.kpos)
  unfold shrink at step
  linarith only [step,mul_nonneg (mul_nonneg r.kpos.le r.epos.le) (abs_nonneg (p-q))]

theorem inlet_lip (hp : p ∈ pBox) (hq : q ∈ pBox) (x : ℝ) :
    |r.inlet p x - r.inlet q x| ≤ 17*r.η*|p-q| := by
  have a := r.inlet_spec hp
  refine r.compare_inlet hp hq a.per a.cone.lip.continuous (fun t => inside_tube (a.strip t)) ?_ x
  intro t
  obtain ⟨y,rfl⟩ := (r.proj_bijective hp a.toAdmissible).surjective t
  exact ⟨y,Prod.ext rfl (a.image y)⟩

def mapGraph (p x : ℝ) := r.inlet p x / r.attackAt p

theorem map_graph (hp : p ∈ pBox) :
    mapInlet r.T r.w r.η (r.attackAt p) r.k (r.mapGraph p) := by
  have a := r.inlet_spec hp
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x; rw [mapGraph,mapGraph,a.per x]
  · exact a.cone.lip.continuous.div_const _
  · intro x; exact inside_to_strip r.slow hp (a.strip x)
  · intro x
    have h := r.circle hp (X := (x,r.inlet p x)) (inside_tube (a.strip x))
    refine ⟨⟨_,(h _).mpr rfl⟩,fun Y hy => ?_⟩
    rw [(h Y).mp hy]
    exact congrArg (· / r.attackAt p) (a.image x)
  · intro t
    obtain ⟨x,rfl⟩ := (r.proj_bijective hp a.toAdmissible).surjective t
    refine ⟨x,(r.circle hp (X := (x,r.inlet p x)) (inside_tube (a.strip x)) _).mpr ?_⟩
    exact Prod.ext rfl (congrArg (· / r.attackAt p) (a.image x).symm)

theorem map_graph_unique (hp : p ∈ pBox) {g : ℝ → ℝ}
    (h : mapInlet r.T r.w r.η (r.attackAt p) r.k g) : g = r.mapGraph p := by
  let f := fun t => r.attackAt p*g t
  have per : Function.Periodic f 2 := fun x => congrArg (r.attackAt p * ·) (h.1.1 x)
  have cont : Continuous f := continuous_const.mul h.1.2.1
  have m (t : ℝ) : f t ∈ tube := strip_tube r.slow hp (h.1.2.2 t)
  have b (x : ℝ) : ∃ y, r.advance p (y,f y) = (x,f x) := by
    obtain ⟨y,hy⟩ := h.2.2 x
    have e := r.circle hp (X := (y,f y)) (m y) (x,g x)
    have src : unscale (r.attackAt p) (y,f y) = (y,g y) :=
      unscale_scale (r.apos hp) (y,g y)
    rw [src] at e
    have s := congrArg (scale (r.attackAt p)) (e.mp hy)
    rw [scale_unscale (r.apos hp)] at s
    exact ⟨y,s.symm⟩
  funext x
  have eq := r.compare_inlet hp hp per cont m b x
  rw [sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at eq
  rw [mapGraph,← eq]
  exact (mul_div_cancel_left₀ (g x) (r.apos hp).ne').symm

theorem map_inlet_unique (hp : p ∈ pBox) :
    ∃! g, mapInlet r.T r.w r.η (r.attackAt p) r.k g :=
  ⟨r.mapGraph p,r.map_graph hp,fun _ h => r.map_graph_unique hp h⟩
end Setup

/-- The RK inlet selected by the original equations exists uniquely on the
whole physical capture interval, including the extreme physical step. -/
theorem original_inlet (w : Wing) {q d t y k L : ℝ}
    (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange)
    (hy : y ∈ yRange) (hk : k ∈ stepRange) (hl : capture y L) :
    ∃! g, mapInlet (lift q d t) w (eta y) (attack (eta y) L) k g := by
  have e : attack (eta y) L = chartAttack (eta y) (cp*L) := by
    unfold attack chartAttack; ring
  rw [e]
  exact (Setup.lifted w hq hd ht hy hk).map_inlet_unique (attack_mem hy hl)

end Circle

end
end RKPilot.Physical.Finite

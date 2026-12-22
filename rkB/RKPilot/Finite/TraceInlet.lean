module
public import RKPilot.Finite.TraceUniform

/-! Comparison with the true periodic inlet. A continuous trial projection of degree one suffices. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

open Circle

theorem one_turn {g F : ℝ → ℝ} (per : Function.Periodic g 2) (c : ContinuousOn F fullTurn)
    (e : F 1 = F (-1)+2) (u : ℝ) : ∃ x ∈ fullTurn, g (F x) = g u := by
  let a := F (-1)+1
  let v := u-a
  let y := phase v+a
  have m : y ∈ Icc (F (-1)) (F 1) := by
    rw [e]
    unfold y a
    constructor <;> linarith [(phase_in v).1,(phase_in v).2]
  obtain ⟨x,hx,d⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) c m
  have n : Function.Periodic (fun s => g (s+a)) 2 := fun s => by
    dsimp only
    rw [add_right_comm]; exact per _
  exact ⟨x,hx,by rw [d]; simpa only [v,sub_add_cancel] using periodic_phase n v⟩

theorem inlet_residual (r : Circle.Setup) {p ε : ℝ} {g : ℝ → ℝ} (hp : p ∈ pBox)
    (per : Function.Periodic g 2) (c : ContinuousOn g fullTurn)
    (a : ContinuousOn (r.proj p g) fullTurn) (hz : ∀ x ∈ fullTurn, g x ∈ tube)
    (err : ∀ x ∈ fullTurn, |r.out p g x - g (r.proj p g x)| ≤ 19/1000*ε*r.k^3)
    (x : ℝ) : |g x-r.inlet p x| ≤ ε*r.k^2 := by
  have h := r.inlet_spec hp
  let H := fun t => |g t-r.inlet p t|
  have b : Function.Periodic H 2 := fun t => by simp only [H,per t,h.per t]
  have ct : ContinuousOn H fullTurn := (c.sub h.cone.lip.continuous.continuousOn).abs
  obtain ⟨u,_,m⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)) ct
  have he : r.proj p g 1 = r.proj p g (-1)+2 := by
    nth_rw 1 [show (1:ℝ) = -1+2 by norm_num]
    rw [Setup.proj,per]
    exact congrArg Prod.fst (r.advance_period p (-1,g (-1)))
  obtain ⟨y,hy,eq⟩ := one_turn b a he u
  have ma : H (r.proj p g y) ≤ 19/1000*ε*r.k^3 + r.shrink*H u := by
    refine (abs_sub_le _ (r.out p g y) _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]; exact err y hy
    have dif := r.regraph_compare hp hp h.toAdmissible h.cone h.image y (hz y hy)
    simp only [sub_self,abs_zero,mul_zero,add_zero] at dif
    exact dif.trans (mul_le_mul_of_nonneg_left (m hy) r.shrink_pos.le)
  rw [eq] at ma
  change H x ≤ _
  rw [← periodic_phase b x]
  refine (m (Ico_subset_Icc_self (phase_in x))).trans (le_of_mul_le_mul_left ?_ r.kpos)
  unfold Setup.shrink at ma
  linarith only [ma]

structure PeriodicTrial (r : Frame) (p c : ℝ) (Z W : ℝ → ℝ) : Prop where
  base : Function.Periodic Z 2
  variation : Function.Periodic W 2
  law : ∀ x ∈ fullTurn, Consistent r.switched p c Z W x

namespace PeriodicTrial
variable {r : Frame} {p c k : ℝ} {Z W : ℝ → ℝ} (h : PeriodicTrial r p c Z W)
include h

theorem cont (k : ℝ) : ContinuousOn (trial Z W k) fullTurn := by
  intro x hx
  have a := h.law x hx
  exact (a.base.add (continuousAt_const.mul a.correction)).continuousWithinAt

theorem bound {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : u ∈ stepRange, ∀ x,
      |trial Z W u x-(r.setup hu).inlet (shiftP p c u) x| ≤ ε*u^2 := by
  filter_upwards [ready_arc (by positivity : 0 < 19/1000*ε) isCompact_Icc h.law,
    shift_in (h.law 0 (by constructor <;> norm_num)).valid.1 c] with k a d
  intro hk
  have t (x : ℝ) (hx : x ∈ fullTurn) : trial Z W k x ∈ tube :=
    interior_subset (a x hx).1.2
  have eq (x : ℝ) (hx : x ∈ fullTurn) : advance r.switched p c Z W (k,x) =
      (r.setup hk).advance (shiftP p c k) (x,trial Z W k x) :=
    r.switched_eq hk (s := feed p c Z W (k,x)) (interior_subset d) (t x hx)
      ⟨by change -101/100 ≤ x; linarith only [hx.1],by change x ≤ 101/100; linarith only [hx.2]⟩
  refine inlet_residual _ (interior_subset d)
    (fun x => by simp only [trial,h.base x,h.variation x]) (h.cont k) ?_ t ?_
  · have cn : ContinuousOn (fun x => advance r.switched p c Z W (k,x)) fullTurn := by
      intro x hx
      have t : Tendsto (fun u => (k,feed p c Z W (k,u))) (𝓝[fullTurn] x) (𝓝 (k,feed p c Z W (k,x))) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
          (continuousWithinAt_id.prodMk_nhds (h.cont k x hx)))
      exact (a x hx).2.1.continuousAt.tendsto.comp t
    exact cn.fst.congr fun x hx => congrArg Prod.fst (eq x hx).symm
  intro x hx
  have b := (a x hx).2.2
  unfold gap at b
  rw [eq x hx] at b
  exact b

end PeriodicTrial

end Trace

end
end RKPilot.Physical.Finite

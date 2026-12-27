module
public import RKPilot.Finite.CircleMix

/-! Vertical and parameter estimates for the switched step, and the cost of moving the source switch. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

theorem affine_le {s a b x y L : ℝ} (hs : s ∈ Icc 0 1) (ha : |a-x| ≤ L)
    (hb : |b-y| ≤ L) : |(1-s)*a+s*b-((1-s)*x+s*y)| ≤ L := by
  have p := sub_nonneg.mpr hs.2
  rw [show (1-s)*a+s*b-((1-s)*x+s*y) = (1-s)*(a-x)+s*(b-y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul (1-s),abs_mul s,abs_of_nonneg p,abs_of_nonneg hs.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha p)
    (mul_le_mul_of_nonneg_left hb hs.1)).trans_eq (by ring)

theorem affine_vary {s t a b x y L M : ℝ} (hs : s ∈ Icc 0 1) (ha : |a-x| ≤ L)
    (hb : |b-y| ≤ L) (hm : |s-t| * |y-x| ≤ M) :
    |(1-s)*a+s*b-((1-t)*x+t*y)| ≤ L+M := by
  refine (abs_sub_le _ ((1-s)*x+s*y) _).trans (add_le_add (affine_le hs ha hb) ?_)
  rw [show (1-s)*x+s*y-((1-t)*x+t*y) = (s-t)*(y-x) by ring,abs_mul]
  exact hm

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

theorem mix_same_phase (hp : p ∈ pBox) (hq : q ∈ pBox) (x : ℝ) (hz : z ∈ tube) (hv : v ∈ tube) :
    |inc (x,z) (r.mix p (x,z)) - inc (x,v) (r.mix q (x,v))| ≤
      r.k * (42/10^7*|z-v| + 6/10^6*(r.η*|p-q|)) ∧
    |(r.mix p (x,z)).2 - (r.mix q (x,v)).2| ≤
      (1-25/1000*r.k)*|z-v| + r.k*(31/100*(r.η*|p-q|)) := by
  have a := arrive_diff r.w r.slow hp hq r.step (X := (x,z)) (Y := (x,v)) hz hv
  obtain ⟨ah,av⟩ := a
  simp only [sub_self,abs_zero,mul_zero,zero_add] at ah av
  by_cases n : gate x = 0
  · rw [r.mix_inactive p (X := (x,z)) n,r.mix_inactive q (X := (x,v)) n]
    exact ⟨ah,av⟩
  have hx := gate_window n
  have z' := r.discrete_z_diff hp hx hz hv
  have p' := r.discrete_p_diff hp hq (window_arc hx) hv
  rw [r.mix_inc,r.mix_inc,r.mix_snd,r.mix_snd]
  constructor
  · apply affine_le (gate_mem x) ah
    rw [mul_add]
    exact (abs_sub_le ..).trans (add_le_add z'.1 p'.1)
  · apply affine_le (gate_mem x) av
    exact (abs_sub_le ..).trans (add_le_add z'.2 p'.2)

theorem mix_cost (hp : p ∈ pBox) (hx : x ≤ y) (hy : y ∈ window) (hz : z ∈ tube) :
    |gate x-gate y| * |inc (y,z) (r.discrete p (y,z))-inc (y,z) (r.exactFlow p (y,z))| ≤
      r.k*(5/10000*|x-y|) ∧
    |gate x-gate y| * |(r.discrete p (y,z)).2 - (r.exactFlow p (y,z)).2| ≤
      r.k*(19*|x-y|) := by
  have a := (journey r.w r.slow hp r.step (X := (y,z)) hz)
  have b := a.x_bound r.slow (right_mem_Icc.mpr r.kpos.le)
  have c := r.motion_bound hp (X := (y,z)) (window_arc hy) hz
  have k := r.kpos
  have d := r.discrete_z hp (X := (y,z)) hy hz
  have f := r.exact_z hp (X := (y,z)) hy hz
  have u := mul_nonneg k.le (abs_nonneg (x-y))
  constructor
  · have m : |inc (y,z) (r.discrete p (y,z))| ≤ 24/10^7*r.k := by
      rw [inc,discrete]
      dsimp only
      rw [add_sub_cancel_left,abs_mul,abs_of_pos k,abs_of_nonneg
        (show 0 ≤ r.motion p (y,z) by linarith [c.1,r.epos]),mul_comm]
      exact mul_le_mul_of_nonneg_right c.2 k.le
    have gl := gate_diff x y
    -- Both horizontal increments are positive, so their difference costs one speed bound.
    have non : 0 ≤ inc (y,z) (r.exactFlow p (y,z)) := by
      have s : Solves 0 r.k (fun t _ => r.η*base r.w (path r.w r.η p r.k (y,z) t).1
          (path r.w r.η p r.k (y,z) t).2) (fun t => (path r.w r.η p r.k (y,z) t).1) :=
        fun _ h => flight_x a.law h
      have e := s.lower (g := fun _ => y) (g' := fun _ => 0)
        (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt) (by rw [a.start])
        (fun _ ht _ => mul_pos r.epos (base_pos r.w _ (tube_band (a.stays _ (Ico_subset_Icc_self ht)))))
      exact sub_nonneg.mpr (e _ (right_mem_Icc.mpr k.le))
    have non' : 0 ≤ inc (y,z) (r.discrete p (y,z)) := by
      simp only [inc,discrete,add_sub_cancel_left]
      exact mul_nonneg k.le (by linarith [c.1,r.epos])
    have j : |inc (y,z) (r.exactFlow p (y,z))| ≤ 24/10^7*r.k := b
    have e : |inc (y,z) (r.discrete p (y,z))-inc (y,z) (r.exactFlow p (y,z))| ≤
        24/10^7*r.k := by
      rw [abs_sub_le_iff]
      constructor <;> linarith only [(abs_le.mp m).2,(abs_le.mp j).2,non,non']
    exact (mul_le_mul gl e (abs_nonneg _) (by positivity)).trans (by linarith only [u])
  · have g : |(r.discrete p (y,z)).2-(r.exactFlow p (y,z)).2| ≤
        r.k*capSpeed y+r.k*capSpeed y := by
      rw [abs_sub_comm] at f
      exact (abs_sub_le ..).trans (add_le_add d f)
    unfold capSpeed at g
    split at g
    next h =>
      exact (mul_le_mul (gate_left (hx.trans h) h) g (abs_nonneg _) (by positivity)).trans
        (by linarith only [u])
    next =>
      exact (mul_le_mul (gate_diff x y) g (abs_nonneg _) (by positivity)).trans
        (by linarith only [u])

theorem mix_window (hp : p ∈ pBox) (hx : x ∈ window) (hy : y ∈ window) (hz : z ∈ tube)
    (le : x ≤ y) :
    |inc (x,z) (r.mix p (x,z)) - inc (y,z) (r.mix p (y,z))| ≤ r.k*(1/1000*|x-y|) ∧
    |(r.mix p (x,z)).2 - (r.mix p (y,z)).2| ≤ r.k*(22*|x-y|) := by
  have a := arrive_on r.w r.slow hp hp r.step (X := (x,z)) (Y := (y,z)) hz hz hx hy
  obtain ⟨ah,av⟩ := a
  simp only [sub_self,abs_zero,mul_zero,add_zero,zero_add] at ah av
  have b := r.discrete_x_diff hp (window_arc hx) (window_arc hy) hz
  have c := r.mix_cost hp le hy hz
  have k := mul_nonneg r.kpos.le (abs_nonneg (x-y))
  rw [r.mix_inc,r.mix_inc,r.mix_snd,r.mix_snd]
  constructor
  · have m := affine_vary (gate_mem x) ah (b.1.trans
      (show r.k*(24/10^6*|x-y|) ≤ r.k*(5/10000*|x-y|) by linarith only [k])) c.1
    exact m.trans_eq (by ring)
  · have m := affine_vary (gate_mem x) (av.trans
      (show r.k*(2*|x-y|) ≤ r.k*(3*|x-y|) by linarith only [k])) b.2 c.2
    exact m.trans_eq (by ring)

end Setup

end Circle

end
end RKPilot.Physical.Finite

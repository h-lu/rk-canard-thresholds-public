module
public import RKPilot.Finite.CarryLocal

/-! Quadratic comparison between the periodic map inlet and the independently selected flow inlet. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace Circle
variable {r : Setup} {x : ℝ}

theorem periodic_cont (r : Setup) (hp : p ∈ pBox) : Continuous (periodic r.w r.η p) :=
  repeat_continuous (incident_spec r.w r.slow hp).1.sol (incident_spec r.w r.slow hp).1.periodic
    (end_rate _ _ _)

theorem periodic_projection (r : Setup) (hp : p ∈ pBox) :
    ContinuousOn (r.proj p (periodic r.w r.η p)) fullTurn := by
  let g := periodic r.w r.η p
  let F := fun t : ℝ => (r.params p,t,g t)
  have v : Continuous F := continuous_const.prodMk (continuous_id.prodMk (periodic_cont r hp))
  have z (t : ℝ) : g t ∈ tube := inside_tube (repeat_inside _ r.slow hp t)
  have c : ContinuousOn (fun t => (combined r.w (F t)).1) fullTurn := fun t _ =>
    ((r.combined_smooth hp (X := (t,g t)) (z t)).continuousAt.comp (f := F) (v.continuousAt (x := t))).fst.continuousWithinAt
  refine c.congr (fun y hy => ?_)
  have e : y ∈ patch := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  change (r.advance p (y,g y)).1 = (combined r.w (r.params p,y,g y)).1
  rw [r.combined_eq hp (X := (y,g y)) (z y),r.advance_patch hp e (z y)]

theorem periodic_defect (m : Two r) (hp : p ∈ pBox) (hx : x ∈ fullTurn) :
    let g := periodic r.w r.η p
    |r.out p g x - g (r.proj p g x)| ≤ 19/1000*10^18*r.k^3 := by
  let Z := periodic r.w r.η p
  let X := (x,Z x)
  have z : X.2 ∈ tube := inside_tube (repeat_inside _ r.slow hp x)
  have y : X.1 ∈ patch := ⟨by change -101/100 ≤ x; linarith only [hx.1],
    by change x ≤ 101/100; linarith only [hx.2]⟩
  change |(r.advance p X).2 - Z (r.advance p X).1| ≤ _
  rw [r.advance_patch hp y z]
  by_cases t : gate x = 0
  · obtain ⟨g,_,_,_,e⟩ := turn_path r.w r.slow hp r.step hx
    change r.exactFlow p X = (g r.k,Z (g r.k)) at e
    rw [r.mix_inactive p (show gate X.1 = 0 from t),e]
    simp only [sub_self,abs_zero]
    have := r.kpos
    positivity
  have v := gate_window t
  obtain ⟨g,h,e⟩ := period_ride r hp v
  have u := local_cubic m hp (window_arc v) h
  let Y := r.discrete p X
  let B := r.mix p X
  have a : 0 ≤ gate x := (gate_mem x).1
  have b := (gate_mem x).2
  have eq : r.exactFlow p X = (g r.k,Z (g r.k)) := e
  have s : |B.2-Z (g r.k)| ≤ 10^14*r.k^3 := by
    have j : B.2 - Z (g r.k) = gate x*(Y.2-Z (g r.k)) := by
      simp only [B,Y,Setup.mix,eq,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
      change _ + gate x*_ - _ = _
      ring
    rw [j,abs_mul,abs_of_nonneg a]
    exact (mul_le_of_le_one_left (abs_nonneg _) b).trans u.2
  have l : |B.1-g r.k| ≤ 10^7*r.k^3 := by
    have j : B.1-g r.k = gate x*(Y.1-g r.k) := by
      simp only [B,Y,Setup.mix,eq,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
      change _ + gate x*_ - _ = _
      ring
    rw [j,abs_mul,abs_of_nonneg a]
    exact (mul_le_of_le_one_left (abs_nonneg _) b).trans u.1
  have j := h.travel (right_mem_Icc.mpr r.kpos.le)
  have q := discrete_dist r hp (window_arc v) (z := Z x) z
  have on : driftArc x ⊆ Circle.sheet := Icc_subset_Icc (by linarith only [hx.1])
    (by linarith only [hx.2])
  have k : B.1 ∈ driftArc x := by
    have j' : B.1 = (1-gate x)*(g r.k) + gate x*Y.1 := by
      simp only [B,Y,Setup.mix,eq,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
      change _ + gate x*_ = _
      ring
    rw [j']
    exact (convex_Icc ..) j q (sub_nonneg.mpr b) a (sub_add_cancel ..)
  have i : |Z B.1 - Z (g r.k)| ≤ 10^8*|B.1-g r.k| := turn_lip r.w r.slow hp (on k) (on j)
  refine (abs_sub_le B.2 (Z (g r.k)) (Z B.1)).trans ?_
  rw [abs_sub_comm (Z (g r.k))]
  linarith only [s,l,i,pow_pos r.kpos 3]

theorem inlet_bound (m : Two r) (hp : p ∈ pBox) (x : ℝ) :
    |periodic r.w r.η p x-r.inlet p x| ≤ 10^18*r.k^2 :=
  inlet_residual r hp (repeat_per _) (periodic_cont r hp).continuousOn (periodic_projection r hp)
    (fun t _ => inside_tube (repeat_inside _ r.slow hp t)) (fun _ h => periodic_defect m hp h) x

end Carry

end
end RKPilot.Physical.Finite

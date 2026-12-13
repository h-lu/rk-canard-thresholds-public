module
public import RKPilot.Finite.CarryOrigin

/-! Transport of the quadratic inlet estimate to the outer edge of the central interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace Trace.Higher Circle
variable {r : Setup} {q v : ℝ} {n : ℕ}

theorem attack_step (r : Setup) (hp : p ∈ pBox) (hq : q ∈ pBox) (i : D ∈ arc)
    (u : z ∈ inside) :
    |r.travel q D z-r.travel p D z| ≤ r.η*r.k*r.η*|q-p| ∧
      |r.rise q D z-r.rise p D z| ≤ r.k*r.η*|q-p| := by
  by_cases g : q = p
  · simp [g]
  let a := r.source hp (Setup.wide i) u
  let b := r.source hq (Setup.wide i) u
  let c : RK.Chord r.w r.T r.η r.k := ⟨a,b,q-p,sub_ne_zero.mpr g⟩
  have h : c.Attack := ⟨by change (D-D)/_ = _; simp,
    by change (z-z)/_ = _; simp,div_self (sub_ne_zero.mpr g)⟩
  have fe : b.Fi-a.Fi = c.Fi*(q-p) := by rw [c.Fi_eq,div_mul_cancel₀ _ c.ne]
  have ze : b.Znext-a.Znext = r.k*c.V*(q-p) := by
    rw [← zero_add (r.k*c.V),← h.ver,← c.next_eq,div_mul_cancel₀ _ c.ne]
  constructor
  · have j : r.travel q D z-r.travel p D z = -(r.η*r.k)*(b.Fi-a.Fi) := by
      change D-r.η*r.k*b.Fi-(D-r.η*r.k*a.Fi) = _
      ring
    rw [j,fe,← mul_assoc,abs_mul,abs_mul,abs_neg,abs_of_pos (mul_pos r.epos r.kpos)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.Fi_mem
      (mul_pos r.epos r.kpos).le) (abs_nonneg _)
  have e : |c.V| ≤ r.η := by
    have d := h.V_mem
    have u : |r.w.sign| = 1 := by cases r.w <;> norm_num [Wing.sign]
    have l : |r.w.sign*c.V| ≤ r.η := (abs_of_nonneg
      (le_trans (by have := r.epos; positivity) d.1)).trans_le
      (d.2.trans (by linarith only [r.epos]))
    rwa [abs_mul,u,one_mul] at l
  rw [← r.source_next hq (Setup.wide i) u,← r.source_next hp (Setup.wide i) u]
  change |b.Znext-a.Znext| ≤ _
  rw [ze,abs_mul,abs_mul,abs_of_pos r.kpos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e r.kpos.le) (abs_nonneg _)

theorem tilt_cost (r : Setup) (hp : p ∈ pBox) (hq : q ∈ pBox) (i : D ∈ arc)
    (a : v ∈ inside) (b : z ∈ inside) :
    |r.rise q D z-r.rise p D v| + 3*|r.travel q D z-r.travel p D v| ≤
      (1+r.k*(7*r.η-11/10*D))*|z-v| + r.k*|q-p| := by
  let s := r.source hq (Setup.wide i) a
  let u := r.source hq (Setup.wide i) b
  have e : s.Close := i.2
  obtain ⟨f,t,ht,d⟩ := e.vert_factor (t := u) rfl rfl
  have v₁ : |r.rise q D z-r.rise q D v| ≤ (1+r.k*(4*r.η-11/10*D))*|z-v| := by
    rw [← r.source_next hq (Setup.wide i) b,← r.source_next hq (Setup.wide i) a]
    change |u.Znext-s.Znext| ≤ _
    rw [d,abs_mul,abs_of_nonneg (show 0 ≤ t by linarith only [ht.1,r.step.2])]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  have v₂ : |r.travel q D z-r.travel q D v| ≤ r.η*r.k*|z-v| := by
    have j : r.travel q D z-r.travel q D v = -(r.η*r.k)*(u.Fi-s.Fi) := by
      change D-r.η*r.k*u.Fi-(D-r.η*r.k*s.Fi) = _
      ring
    rw [j,abs_mul,abs_neg,abs_of_pos (mul_pos r.epos r.kpos)]
    exact mul_le_mul_of_nonneg_left (f.trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)))
      (mul_pos r.epos r.kpos).le
  obtain ⟨l,j⟩ := attack_step r hp hq i a
  have m : 3*r.η^2+r.η ≤ 1 := by
    linarith only [r.slow.2,pow_le_pow_left₀ r.epos.le r.slow.2 2]
  linarith only [l,j,v₁,v₂,
    mul_le_mul_of_nonneg_right m (mul_nonneg r.kpos.le (abs_nonneg (q-p))),
    abs_sub_le (r.rise q D z) (r.rise q D v) (r.rise p D v),
    abs_sub_le (r.travel q D z) (r.travel q D v) (r.travel p D v)]

theorem propagated (t : Two r) (m : Match r.η p)
    (h : |q-p| ≤ r.k^2) (a : r.Reach q n D z) (l : tip-3/10^6 ≤ D) :
    |z-origin r.w r.η p D| ≤ 10^20*r.k^2 := by
  induction a with
  | seed _ hq i =>
    exact (inlet_start t m hq h i).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  | @step n x y u v ih =>
    have s := reach_link u v
    have i := l.trans s.fall.le
    have e : tip-3/10^6 ≤ x := i
    · have b := origin_mem r.w m u.loc
      let g := origin r.w r.η p
      have r₀ := flow_residual t m u.loc e
      have d := tilt_cost r m.param u.param u.loc b u.high
      have n := r.raw_progress m.param (Setup.wide u.loc) b
      have j : r.travel p x (g x) ∈ arc :=
        ⟨le_trans (by unfold tip at e; linarith only [e]) n.2.2,n.2.1.le.trans u.loc.2⟩
      have k : 0 ≤ 1+r.k*(7*r.η-11/10*x) := by
        have z : 0 ≤ r.k*(7*r.η) := by have := r.epos; have := r.kpos; positivity
        linarith only [z,mul_le_mul r.step.2 u.loc.2 u.loc.1 (by norm_num)]
      have y₀ : 7*r.η-11/10*x ≤ -(1/50) := by unfold tip at e; linarith only [r.slow.2,e]
      have h₀ := mul_le_mul_of_nonneg_left (ih i) k
      have u' := origin_lip r.w m j s.end_arc
      rw [abs_sub_comm (r.travel p x _)] at u'
      have w₁ := abs_sub_le (r.rise q x y) (r.rise p x (g x)) (g (r.travel q x y))
      have w₂ := abs_sub_le (r.rise p x (g x)) (g (r.travel p x (g x))) (g (r.travel q x y))
      unfold g at *
      linarith only [d,r₀,h₀,u',w₁,w₂,pow_pos r.kpos 3,mul_le_mul_of_nonneg_left h r.kpos.le,
        mul_le_mul_of_nonneg_left y₀ (pow_pos r.kpos 3).le]


theorem collar_bound (t : Two r) (m : Match r.η p) (hq : q ∈ pBox) (h : |q-p| ≤ r.k^2)
    (i : D ∈ collar) : |r.sheet q D-origin r.w r.η p D| ≤ 10^20*r.k^2 := by
  obtain ⟨_,a⟩ := r.covered hq
  exact propagated t m h (a _ (central_sub (collar_sub i))) i.1

end Carry

end
end RKPilot.Physical.Finite

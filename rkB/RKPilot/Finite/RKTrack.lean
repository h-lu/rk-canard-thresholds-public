module
public import RKPilot.Finite.RKPad

/-! An invariant neighborhood of the actual incoming graph through its final positive-U steps, with both signed tests. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

structure Track (w : Wing) (η p k D z : ℝ) : Prop where
  loc : D ∈ Icc 0 (1/20)
  high : z ∈ inside
  near : |z - test w η k D| ≤ radiusD D
  sign : ∀ σ : ℝ, |σ| = 1 → 1/2000 ≤ σ*(w.sign*(p-pCenter)) →
    -pad D < σ*(z-test w η k D)

variable {w : Wing} {T : Method} {η p k D z : ℝ}

theorem track_init (w : Wing) (he : η ∈ Ioo 0 (1/500000)) (p : ℝ) (hk : k ∈ stepRange)
    (hd : D ∈ Icc (418/10000) (1/20)) (hz : z ∈ inside) : Track w η p k D z := by
  have m : test w η k D ∈ box (17/100) (24/100) :=
    near_target (start_near w ⟨by linarith [hd.1],hd.2⟩) he ⟨hk.1.le,hk.2⟩
  norm_num [box,IntervalRat.mem_def] at m
  have g : |z-test w η k D| < pad D := by
    apply lt_trans _ (pad_init hd.1)
    rw [abs_lt]
    constructor <;> linarith [m.1,m.2,hz.1,hz.2]
  refine ⟨⟨by linarith [hd.1],hd.2⟩,hz,g.le.trans (radius_ge D),?_⟩
  intro σ h _
  have v : |σ*(z-test w η k D)| < pad D := by rw [abs_mul,h,one_mul]; exact g
  exact (abs_lt.mp v).1

namespace Zone
variable {r : Zone w T η k}

def Safe (r : Zone w T η k) := Track w η r.p k r.D r.z

theorem Safe.close (h : r.Safe) : r.Close := h.loc.2
theorem Safe.high' (h : r.Safe) : 45/1000 ≤ r.z := by linarith [h.high.1]
theorem Safe.speed (h : r.Safe) : r.Fi ∈ Icc 0 (44/100) := by
  have a := r.Fi_mem
  norm_num [box,IntervalRat.mem_def] at a
  exact ⟨le_trans (by norm_num) (r.Fi_pos h.high'),by linarith [a.2]⟩

theorem Safe.gap (h : r.Safe) : |r.before| ≤ radiusD r.D := h.near

theorem Safe.near_speed (h : r.Safe) (hd : r.D ≤ 1/1000) : 1/10 ≤ r.Fi := by
  have a := h.gap.trans (near_radius r.loc.1 hd)
  have b : r.before ∈ box (-36/10^6) (36/10^6) := by
    have e := abs_le.mp a
    norm_num [box,IntervalRat.mem_def] at e ⊢; exact e
  have c := h.close.coef_box
  have l := h.close.l_box
  have p := h.close.P_box
  have s := h.close.B_box
  have y := r.η_mem
  have f := r.tab.avg_box r.remF_mem
  have g : r.Fi ∈ box (1/10) (16/100) := by
    have eq : r.P*r.z-r.l = r.P*(r.before+η*RK.coef k r.U) := by
      rw [before,target,← r.hP,Zone.h]; ring
    rw [r.Fi_eq,eq]; flow_bound
  exact le_trans (by norm_num [box]) g.1

theorem Safe.radius_next (h : r.Safe) (hk : 0 < k) (hd : 0 ≤ r.Dnext) :
    |r.after| ≤ radiusD r.Dnext := by
  obtain ⟨s,hs,e⟩ := r.z_weight h.close h.high'
  rw [e,add_comm]
  refine (abs_add_le ..).trans (le_trans ?_ (radius_step h.loc r.slow hk h.speed h.near_speed
    (d := r.Dnext) rfl hd))
  rw [abs_mul,abs_of_nonneg hs.1]
  exact add_le_add (mul_le_mul hs.2 h.gap (abs_nonneg _) (hs.1.trans hs.2))
    (r.tested_ok h.close).residual_abs

theorem Safe.sign_next (h : r.Safe) (hk : 0 < k) (hd : 0 ≤ r.Dnext) (σ : ℝ)
    (ha : |σ| = 1) (hb : 1/2000 ≤ σ*(w.sign*(r.p-pCenter))) :
    -pad r.Dnext < σ*r.after := by
  obtain ⟨s,hs,e⟩ := r.z_weight h.close h.high'
  have g : -pad r.D < σ*r.before := h.sign σ ha hb
  have v := pad_step h.loc r.slow hk h.speed (d := r.Dnext) rfl hd
  have t := (r.tested_ok h.close).signed ha hb
  have n : 0 ≤ pad r.D := by unfold pad; positivity
  rw [e]
  linarith only [t,v,mul_le_mul_of_nonneg_right hs.2 n,mul_le_mul_of_nonneg_left g.le hs.1]

theorem Safe.inside_next (h : r.Safe) (hk : 0 < k) (hd : 0 ≤ r.Dnext) : r.Znext ∈ inside := by
  rcases le_total r.D (1/1000) with a|a
  · have u := h.radius_next hk hd
    have m := near_radius hd ((r.progress hk h.high').2.1.le.trans a)
    have q := abs_le.mp (u.trans m)
    have t := near_target (h.close.next_U h.high') r.slow r.step
    norm_num [box,IntervalRat.mem_def] at t
    unfold after at q
    constructor <;> linarith [q.1,q.2,t.1,t.2]
  · let L := 2*r.D*r.P*r.B
    have d : r.D ∈ box (1/1000) (1/20) := by
      norm_num [box,IntervalRat.mem_def]; exact ⟨a,h.loc.2⟩
    have p := h.close.P_box
    have b := h.close.B_box
    have m := r.remZ_mem
    have y := r.η_mem
    have t := h.close.h_box
    have l : L ∈ box (1/1000) (7/100) := by unfold L; flow_bound
    have e : η*r.remZ ∈ box (-12/10^6) (12/10^6) := by flow_bound
    norm_num [box,IntervalRat.mem_def] at l e t
    have non : 0 ≤ 1-k*L := by
      linarith [mul_le_mul_of_nonneg_left l.2 hk.le,r.step.2]
    have eq : r.Znext = (1-k*L)*r.z + k*(L*r.h+η*r.remZ) := by
      rw [r.next_eq,s]; unfold L; ring
    have lo : L*(6/100) ≤ L*r.h+η*r.remZ := by
      linarith only [e.1,mul_le_mul l.1 (show 11/100 ≤ r.h-6/100 by linarith [t.1])
        (by norm_num) (by linarith [l.1])]
    have hi : L*r.h+η*r.remZ ≤ L*(54/100) := by
      linarith only [e.2,mul_le_mul l.1 (show 30/100 ≤ 54/100-r.h by linarith [t.2])
        (by norm_num) (by linarith [l.1])]
    rw [eq]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h.high.1 non,mul_le_mul_of_nonneg_left lo hk.le]
    · linarith only [mul_le_mul_of_nonneg_left h.high.2 non,mul_le_mul_of_nonneg_left hi hk.le]

theorem Safe.advance (h : r.Safe) (hk : 0 < k) (hd : 0 ≤ r.Dnext) :
    Track w η r.p k r.Dnext r.Znext :=
  ⟨⟨hd,(r.progress hk h.high').2.1.le.trans h.loc.2⟩,h.inside_next hk hd,
    h.radius_next hk hd,h.sign_next hk hd⟩

end Zone

end RK
end
end RKPilot.Physical.Finite

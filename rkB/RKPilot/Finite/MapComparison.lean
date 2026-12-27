module
public import RKPilot.Finite.MapAttack

/-! Strict signed dependence of the first-hit height on the physical attack coordinate, and continuity across the entire box. -/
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

variable {D d : ℝ} {n m : ℕ}

theorem landing_drift (hp : p ∈ pBox) (hd : D ∈ corridor) :
    D-r.landing p D ≤ r.k*(1/10^6) := by
  have h := r.sheet_track hp hd
  let a := r.source hp (wide hd) h.high
  have s : a.Safe := h
  have f := mul_le_mul r.slow.2 s.speed.2 s.speed.1 (by norm_num)
  change D-(D-r.η*r.k*a.Fi) ≤ _
  linarith only [mul_le_mul_of_nonneg_left f r.kpos.le,r.kpos]

theorem change_entry (hp : p ∈ pBox) (hq : q ∈ pBox) (lt : p < q) (h : D ∈ entranceBand)
    (n : ℕ) :
    floorSlope D*(r.η*(q-p)) ≤ r.changeAt p q D ∧
      |r.changeAt p q D| ≤ (18*2^n-1)*(r.η*(q-p)) := by
  have u := r.inlet_lip hq hp (angle D)
  rw [abs_of_pos (sub_pos.mpr lt)] at u
  have a : |r.changeAt p q D| ≤ 17*(r.η*(q-p)) := by
    rw [r.change_abs,r.sheet_entry hp h,r.sheet_entry hq h,← mul_assoc]; exact u
  have non := mul_nonneg r.epos.le (sub_nonneg.mpr lt.le)
  have b : floorSlope D ≤ -17 := by unfold floorSlope; linarith [h.1]
  have c : 17 ≤ (18:ℝ)*2^n-1 := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right b non,(abs_le.mp a).1],
    a.trans (mul_le_mul_of_nonneg_right c non)⟩

variable {r}

theorem Reach.change_bounds (h : r.Reach p n D z) (hq : q ∈ pBox) (lt : p < q) :
    floorSlope D*(r.η*(q-p)) ≤ r.changeAt p q D ∧
      |r.changeAt p q D| ≤ (18*2^n-1)*(r.η*(q-p)) := by
  induction n generalizing D z with
  | zero =>
    cases h with
    | seed _ hp ha => exact r.change_entry hp hq lt ha 0
  | succ n ih =>
    rcases le_or_gt D (48/1000) with l|l
    · obtain ⟨d,v,prev,a,_⟩ := h.pre l
      have e : r.landing p d = D := by rwa [landing,prev.sheet_eq]
      have t := r.transfer h.param hq lt prev.loc ⟨h.loc.1,l⟩ e
      have g := r.landing_drift h.param prev.loc
      rw [e] at g
      have non := mul_nonneg r.epos.le (sub_nonneg.mpr lt.le)
      have b := ih prev
      refine ⟨t.lower r.step prev.loc.1 g non b.1,?_⟩
      rw [pow_succ]
      linarith only [t.upper_abs r.step prev.loc.1 non,b.2]
    exact r.change_entry h.param hq lt ⟨by linarith,h.loc.2⟩ _

variable (r)

theorem sheet_increasing (hp : p ∈ pBox) (hq : q ∈ pBox) (lt : p < q)
    (hd : D ∈ corridor) :
    floorSlope D*(r.η*(q-p)) ≤ r.w.sign*(r.sheet q D-r.sheet p D) := by
  obtain ⟨_,h⟩ := r.covered hp
  exact ((h _ hd).change_bounds hq lt).1

theorem terminal_increasing (hp : p ∈ pBox) (hq : q ∈ pBox) (lt : p < q) :
    5/100*(r.η*(q-p)) ≤ r.w.sign*(r.terminal q-r.terminal p) := by
  have e := r.sheet_increasing hp hq lt (D := 0) (by constructor <;> norm_num)
  simpa only [terminal,floorSlope,mul_zero,sub_zero] using e

theorem sheet_lipschitz :
    ∃ M : ℝ≥0, ∀ D ∈ corridor, LipschitzOnWith M (fun p => r.sheet p D) pBox := by
  obtain ⟨n,hn⟩ := exists_nat_gt (42/1000/r.drift)
  rw [div_lt_iff₀ r.drift_pos] at hn
  have pos : 0 ≤ (18:ℝ)*2^n-1 := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  let M : ℝ≥0 := ⟨(18*2^n-1)*r.η,mul_nonneg pos r.epos.le⟩
  refine ⟨M,fun D hd => ?_⟩
  have e (p q : ℝ) (hp : p ∈ pBox) (hq : q ∈ pBox) (lt : p < q) :
      dist (r.sheet q D) (r.sheet p D) ≤ M*dist q p := by
    have h := r.cover hp n hd (by linarith [hd.1])
    have b := (h.change_bounds hq lt).2
    rw [r.change_abs,← mul_assoc] at b
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr lt)]; exact b
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  rcases lt_trichotomy p q with l|rfl|l
  · rw [dist_comm,dist_comm p q]; exact e p q hp hq l
  · simp
  exact e q p hq hp l

theorem terminal_cont : ContinuousOn r.terminal pBox := by
  obtain ⟨_,h⟩ := r.sheet_lipschitz
  exact (h 0 (by constructor <;> norm_num)).continuousOn

theorem terminal_face (hp : p ∈ pBox) (σ : ℝ) (hs : |σ| = 1)
    (h : 1/2000 ≤ σ*(r.w.sign*(p-pCenter))) :
    0 < σ*(r.terminal p - RK.target r.η r.k u) := by
  have e := (r.sheet_track hp (D := 0) (by constructor <;> norm_num)).sign σ hs h
  simpa [RK.pad,RK.test,RK.startU,terminal] using e

end Setup

end Circle

end
end RKPilot.Physical.Finite

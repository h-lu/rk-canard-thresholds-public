module
public import RKPilot.Finite.MapSource

/-! Finite incoming iterates after entering the last corridor. The depth is an upper bound, allowing different choices of source. -/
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

/-- At most n original steps from the common plateau, stopping before leaving
the incoming side. The coordinate D is physical distance to the section. -/
inductive Reach (p : ℝ) : ℕ → ℝ → ℝ → Prop
  | seed (n : ℕ) {D : ℝ} (hp : p ∈ pBox) (h : D ∈ entranceBand) :
      Reach p n D (r.entry p D)
  | step {n : ℕ} {D z : ℝ} (prev : Reach p n D z) (h : 0 ≤ r.travel p D z) :
      Reach p (n+1) (r.travel p D z) (r.rise p D z)

variable {r}

theorem wide {D : ℝ} (h : D ∈ corridor) : D ∈ Icc 0 (2055/10000) :=
  ⟨h.1,by linarith [h.2]⟩

theorem track_step (hp : p ∈ pBox) (h : RK.Track r.w r.η p r.k D z)
    (hn : 0 ≤ r.travel p D z) : RK.Track r.w r.η p r.k (r.travel p D z) (r.rise p D z) := by
  have s : (r.source hp (wide h.loc) h.high).Safe := h
  rw [← r.source_next hp (wide h.loc) h.high]
  exact s.advance r.kpos hn

theorem track_compare (hp : p ∈ pBox) (h : RK.Track r.w r.η p r.k D z)
    (l : RK.Track r.w r.η p r.k d v) (hd : d ≤ D) (hz : |z-v| ≤ RK.cap D*(D-d)) :
    98/100*(D-d) ≤ r.travel p D z-r.travel p d v ∧
    (0 ≤ r.travel p D z →
      |r.rise p D z-r.rise p d v| ≤ RK.cap (r.travel p D z)*(r.travel p D z-r.travel p d v)) := by
  have s : (r.source hp (wide h.loc) h.high).Safe := h
  have t : (r.source hp (wide l.loc) l.high).Safe := l
  rw [← r.source_next hp (wide h.loc) h.high,← r.source_next hp (wide l.loc) l.high]
  exact s.two_point t rfl hd hz r.slow r.step

namespace Reach

theorem param (h : r.Reach p n D z) : p ∈ pBox := by
  induction h with
  | seed _ hp _ => exact hp
  | step _ _ ih => exact ih

theorem track (h : r.Reach p n D z) : RK.Track r.w r.η p r.k D z := by
  induction h with
  | seed _ hp hd =>
    exact RK.track_init _ ⟨r.epos,r.slow_lt⟩ _ r.step (Ioc_subset_Icc_self hd) (r.entry_high hp _)
  | step prev hn ih => exact track_step prev.param ih hn

theorem loc (h : r.Reach p n D z) : D ∈ corridor := h.track.loc
theorem high (h : r.Reach p n D z) : z ∈ inside := h.track.high
theorem progress (h : r.Reach p n D z) :
    r.travel p D z ≤ D-r.drift ∧ r.travel p D z < D ∧ D-3/10^6 ≤ r.travel p D z :=
  r.raw_progress h.param (wide h.loc) h.high

theorem later (h : r.Reach p n D z) : r.Reach p (n+1) D z := by
  induction h with
  | seed _ hp hd => exact .seed _ hp hd
  | step _ hn ih => exact .step ih hn

theorem extend (h : r.Reach p n D z) (l : n ≤ m) : r.Reach p m D z := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.later

theorem on_entry (h : r.Reach p n D z) (hd : 418/10000 < D) : z = r.entry p D := by
  induction h with
  | seed => rfl
  | @step n D z prev _ ih =>
    have he := hd.trans prev.progress.2.1
    rw [ih he]
    exact r.entry_step prev.param (entranceBand_sub ⟨he,prev.loc.2⟩)

theorem pre (h : r.Reach p (n+1) D z) (hd : D ≤ 48/1000) :
    ∃ x y, r.Reach p n x y ∧ r.travel p x y = D ∧ r.rise p x y = z := by
  cases h with
  | seed _ hp ha =>
    obtain ⟨d,b,e⟩ := r.entry_pre hp ha hd
    exact ⟨_,_,.seed n hp b,e,(r.entry_step hp (entranceBand_sub b)).trans (congrArg _ e)⟩
  | step prev _ => exact ⟨_,_,prev,rfl,rfl⟩

theorem large (h : r.Reach p n D z) (g : r.Reach p n d v) (hd : d ≤ D)
    (a : 418/10000 < d ∨ 48/1000 < D) : |z-v| ≤ RK.cap D*(D-d) := by
  by_cases l : 418/10000 < d
  · rw [h.on_entry (l.trans_le hd),g.on_entry l]
    have e := (r.inlet_spec h.param).cone (angle D) (angle d)
    have t : |angle D-angle d| = (D-d)/width := by
      rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ angle d-angle D by unfold angle width; linarith)]
      unfold angle width; ring
    rw [t] at e
    refine e.trans ?_
    have m := mul_le_mul_of_nonneg_right (RK.cap_entry (l.le.trans hd)) (sub_nonneg.mpr hd)
    unfold width at m ⊢
    linarith only [m]
  · have m := a.resolve_left l
    have t : 500 ≤ RK.cap D := by
      linarith only [RK.cap_lower h.loc.1,pow_le_pow_left₀ (by norm_num) m.le 2]
    have b := mul_le_mul t (show 6/1000 ≤ D-d by linarith) (by norm_num)
      (RK.cap_pos h.loc.1).le
    rw [abs_le]
    constructor <;> linarith only [h.high.1,h.high.2,g.high.1,g.high.2,b]

theorem cone (h : r.Reach p n D z) (g : r.Reach p n d v) (hd : d ≤ D) :
    |z-v| ≤ RK.cap D*(D-d) := by
  induction n generalizing D d z v with
  | zero =>
    apply h.large g hd
    cases g with
    | seed _ _ a => exact Or.inl a.1
  | succ n ih =>
    rcases le_or_gt D (48/1000) with l|l
    · obtain ⟨x,y,a,rfl,rfl⟩ := h.pre l
      obtain ⟨u,w,b,rfl,rfl⟩ := g.pre (hd.trans l)
      have m : u ≤ x := by
        by_contra! lt
        have e := (track_compare h.param b.track a.track lt.le (ih b a lt.le)).1
        linarith
      exact (track_compare h.param a.track b.track m (ih a b m)).2 h.loc.1
    exact h.large g hd (Or.inr l)

theorem unique (h : r.Reach p n D z) (g : r.Reach p m D v) : z = v := by
  have t := (h.extend (le_max_left n m)).cone (g.extend (le_max_right n m)) le_rfl
  rwa [sub_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at t

end Reach

end Setup

end Circle

end
end RKPilot.Physical.Finite

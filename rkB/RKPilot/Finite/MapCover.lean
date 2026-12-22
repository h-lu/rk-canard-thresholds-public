module
public import RKPilot.Finite.MapReach

/-! Coverage of the closed final corridor by finite raw orbits, with ordered projection and Lipschitz dependence on position. -/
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

def sheet (p D : ℝ) := Classical.epsilon (fun z => ∃ n, r.Reach p n D z)
def landing (p D : ℝ) := r.travel p D (r.sheet p D)

variable {r}

theorem Reach.sheet_eq (h : r.Reach p n D z) : r.sheet p D = z := by
  obtain ⟨_,e⟩ := Classical.epsilon_spec
    (p := fun v => ∃ m, r.Reach p m D v) ⟨_,n,h⟩
  exact e.unique h

theorem Reach.advance_bound (h : r.Reach p n D z) (g : r.Reach p n d v) (hd : d ≤ D) :
    98/100*(D-d) ≤ r.travel p D z-r.travel p d v ∧
      r.travel p D z-r.travel p d v ≤ 102/100*(D-d) := by
  have hz := h.cone g hd
  refine ⟨(track_compare h.param h.track g.track hd hz).1,?_⟩
  let a := r.source h.param (wide h.loc) h.high
  let b := r.source g.param (wide g.loc) g.high
  have s : a.Safe := h.track
  have t : b.Safe := g.track
  have m : |a.Fi-b.Fi| ≤ (12+76/100*RK.cap D)*(D-d) :=
    (s.close.on_graph t rfl hd hz).1
  have c := (RK.compression_mem h.loc a.slow r.step).1
  unfold RK.compression at c
  change D-r.η*r.k*a.Fi - (d-r.η*r.k*b.Fi) ≤ _
  linarith only [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_left (abs_le.mp m).1 (mul_pos r.epos r.kpos).le]

variable (r)

theorem landing_cont {s : Set ℝ} (h : ∀ D ∈ s, r.Reach p n D (r.sheet p D)) :
    ContinuousOn (r.landing p) s := by
  suffices LipschitzOnWith 2 (r.landing p) s from this.continuousOn
  have q (D d : ℝ) (hD : D ∈ s) (hd : d ∈ s) (e : d ≤ D) :
      dist (r.landing p D) (r.landing p d) ≤ ↑(2:ℝ≥0)*dist D d := by
    have m := (h D hD).advance_bound (h d hd) e
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr e),abs_le]
    norm_num [landing]
    constructor <;> linarith [m.1,m.2]
  refine LipschitzOnWith.of_dist_le_mul fun D hD d hd => ?_
  rcases le_total d D with e|e
  · exact q D d hD hd e
  · rw [dist_comm,dist_comm D d]; exact q d D hd hD e

theorem cover (hp : p ∈ pBox) (n : ℕ) (h : D ∈ corridor)
    (l : 42/1000-n*r.drift ≤ D) : r.Reach p n D (r.sheet p D) := by
  induction n generalizing D with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_zero] at l
    have e : r.Reach p 0 D (r.entry p D) := .seed _ hp ⟨by linarith,h.2⟩
    rwa [e.sheet_eq]
  | succ n ih =>
    rcases lt_or_ge (418/10000) D with g|g
    · have e : r.Reach p (n+1) D (r.entry p D) := .seed _ hp ⟨g,h.2⟩
      rwa [e.sheet_eq]
    let a := max 0 (42/1000-n*r.drift)
    have a0 : 0 ≤ a := le_max_left _ _
    have b : a ≤ 44/1000 :=
      max_le (by norm_num) (by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) r.drift_pos.le])
    have c (d : ℝ) (hd : d ∈ Icc a (44/1000)) : r.Reach p n d (r.sheet p d) :=
      ih ⟨a0.trans hd.1,by linarith [hd.2]⟩ ((le_max_right _ _).trans hd.1)
    have e : r.landing p a ≤ D := by
      refine (c a ⟨le_rfl,b⟩).progress.1.trans ?_
      rw [sub_le_iff_le_add]
      refine max_le (add_nonneg h.1 r.drift_pos.le) ?_
      rw [Nat.cast_succ] at l
      linarith
    have f : D ≤ r.landing p (44/1000) :=
      le_trans (by linarith : D ≤ 44/1000-3/10^6) (c _ ⟨b,le_rfl⟩).progress.2.2
    obtain ⟨d,hd,eq⟩ := intermediate_value_Icc b (r.landing_cont c) ⟨e,f⟩
    have s := (c d hd).step (show 0 ≤ r.landing p d by rw [eq]; exact h.1)
    unfold landing at eq
    rw [eq] at s
    rwa [s.sheet_eq]

theorem covered (hp : p ∈ pBox) : ∃ n, ∀ D ∈ corridor, r.Reach p n D (r.sheet p D) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (42/1000/r.drift)
  rw [div_lt_iff₀ r.drift_pos] at hn
  exact ⟨n,fun D h => r.cover hp n h (by linarith [h.1])⟩

theorem sheet_track (hp : p ∈ pBox) (hd : D ∈ corridor) :
    RK.Track r.w r.η p r.k D (r.sheet p D) := by
  obtain ⟨_,h⟩ := r.covered hp
  exact (h D hd).track

theorem sheet_entry (hp : p ∈ pBox) (hd : D ∈ entranceBand) :
    r.sheet p D = r.entry p D :=
  (Reach.seed (r := r) 0 hp hd).sheet_eq

theorem sheet_slope (hp : p ∈ pBox) (h : D ∈ corridor) (l : d ∈ corridor) (hd : d ≤ D) :
    |r.sheet p D-r.sheet p d| ≤ RK.cap D*(D-d) := by
  obtain ⟨_,g⟩ := r.covered hp
  exact (g _ h).cone (g _ l) hd

theorem landing_bound (hp : p ∈ pBox) (h : D ∈ corridor) (l : d ∈ corridor) (hd : d ≤ D) :
    98/100*(D-d) ≤ r.landing p D-r.landing p d ∧
      r.landing p D-r.landing p d ≤ 102/100*(D-d) := by
  obtain ⟨_,g⟩ := r.covered hp
  exact (g _ h).advance_bound (g _ l) hd

theorem landing_pre (hp : p ∈ pBox) (h : D ∈ Icc 0 (48/1000)) :
    ∃ d ∈ corridor, r.landing p d = D := by
  obtain ⟨_,g⟩ := r.covered hp
  obtain ⟨d,z,t,a,_⟩ := (g D ⟨h.1,by linarith [h.2]⟩).later.pre h.2
  exact ⟨d,t.loc,by rwa [landing,t.sheet_eq]⟩

theorem sheet_step (hp : p ∈ pBox) (h : D ∈ corridor) (hd : 0 ≤ r.landing p D) :
    r.sheet p (r.landing p D) = r.rise p D (r.sheet p D) := by
  obtain ⟨_,g⟩ := r.covered hp
  exact ((g _ h).step hd).sheet_eq

end Setup

end Circle

end
end RKPilot.Physical.Finite

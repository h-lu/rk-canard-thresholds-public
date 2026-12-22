module
public import RKPilot.Finite.MapCover
public import RKPilot.Finite.FlowReading

/-! Identification of all finite first hits for the physical map. The initial step is checked both in the circle lift and in the original chart. -/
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

def Segment (p : ℝ) (Y : Plane) : Prop :=
  ∃ ξ, overlap ξ ∧ ∃ n : ℕ, ∃ X : ℕ → Plane,
    X 0 = r.origin p (ξ,r.inlet p ξ) ∧ X n = Y ∧
      ∀ i < n, originalStep r.T r.w r.η (r.attackAt p) r.k (X i) (X (i+1)) ∧
        0 < r.w.sign*((X i).1-u)

theorem start_circle (hp : p ∈ pBox) (hx : overlap x)
    (h : originalStep r.T r.w r.η (r.attackAt p) r.k (r.origin p (x,r.inlet p x)) Y) :
    circleStep r.T r.w r.η (r.attackAt p) r.k (x,r.mapGraph p x)
      (inChart r.w r.η (r.attackAt p) Y) := by
  have a := inside_tube ((r.inlet_spec hp).strip x)
  have b := (r.original hp (X := (x,r.inlet p x)) (window_arc (overlap_window hx)) a _).mp h
  rw [b,r.origin_chart hp]
  refine (r.circle hp (X := (x,r.inlet p x)) a _).mpr ?_
  rw [r.overlap_step p hx]

variable {r}

theorem Segment.append (h : r.Segment p X) (e : originalStep r.T r.w r.η
    (r.attackAt p) r.k X Y) (a : 0 < r.w.sign*(X.1-u)) : r.Segment p Y := by
  obtain ⟨ξ,hξ,n,f,g,eq,s⟩ := h
  let F := fun i => if i ≤ n then f i else Y
  refine ⟨ξ,hξ,n+1,F,by simpa [F] using g,by simp [F],?_⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with b|rfl
  · simpa [F,b.le,Nat.succ_le_of_lt b] using s i b
  · simpa [F,eq] using And.intro e a

theorem Reach.segment (h : r.Reach p n D z) : r.Segment p (r.point p D z) := by
  induction h with
  | @seed n D _ t =>
    exact ⟨angle D,wide_plateau (entranceBand_sub t),0,fun _ => r.point p D (r.entry p D),
      r.point_eq ..,rfl,by simp⟩
  | @step n D z prev he ih =>
    exact ih.append ((r.raw_step prev.param (wide prev.loc) prev.high _).mpr rfl)
      ((r.distance p D z).symm ▸ (he.trans_lt prev.progress.2.1))

variable (r)

theorem segment_reading (hp : p ∈ pBox) (h : r.Segment p (u,v)) :
    mapReading r.T r.w r.η (r.attackAt p) r.k v := by
  obtain ⟨x,hx,n,f,g,eq,s⟩ := h
  have hn : 0 < n := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,g] at eq
    have t := r.distance p (distU x) (r.inlet p x)
    change r.w.sign*((r.origin p (x,r.inlet p x)).1-u) = distU x at t
    rw [eq] at t
    simp only [sub_self,mul_zero] at t
    linarith [(overlap_dist hx).1]
  refine ⟨_,r.map_graph hp,x,hx,n,hn,f,?_,eq,?_,s⟩
  · rw [g,r.origin_eq hp]; rfl
  · exact r.start_circle hp hx (by rw [← g]; exact (s 0 hn).1)

def Visited (p : ℝ) (X : Plane) : Prop :=
  (∃ D ∈ Ioo (1/20) (1938/10000), X = r.point p D (r.entry p D)) ∨
   ∃ D ∈ corridor, X = r.point p D (r.sheet p D)

theorem visit_entry (hp : p ∈ pBox) (hd : D ∈ Ioo (418/10000) (1938/10000)) :
    r.Visited p (r.point p D (r.entry p D)) := by
  rcases le_or_gt D (1/20) with b|b
  · exact Or.inr ⟨D,⟨by linarith [hd.1],b⟩,by rw [r.sheet_entry hp ⟨hd.1,b⟩]⟩
  exact Or.inl ⟨D,⟨b,hd.2⟩,rfl⟩

theorem visit_next (hp : p ∈ pBox) (h : r.Visited p X)
    (e : originalStep r.T r.w r.η (r.attackAt p) r.k X Y) (a : 0 ≤ r.w.sign*(Y.1-u)) :
    r.Visited p Y := by
  rcases h with ⟨D,hd,rfl⟩|⟨D,hd,rfl⟩
  · have m : D ∈ Icc 0 (2055/10000) := ⟨by linarith [hd.1],by linarith [hd.2]⟩
    have v := r.entry_high hp D
    have b := r.raw_progress hp m v
    have c : D ∈ Ioo (418/10000) (1938/10000) := ⟨by linarith [hd.1],hd.2⟩
    rw [(r.raw_step hp m v _).mp e,r.entry_step hp c]
    exact r.visit_entry hp ⟨by linarith [hd.1,b.2.2],b.2.1.trans hd.2⟩
  have v := (r.sheet_track hp hd).high
  rw [(r.raw_step hp (wide hd) v _).mp e] at a ⊢
  rw [r.distance] at a
  exact Or.inr ⟨_,⟨a,(r.raw_progress hp (wide hd) v).2.1.le.trans hd.2⟩,
    congrArg _ (r.sheet_step hp hd a).symm⟩

theorem segment_visit (hp : p ∈ pBox) (h : r.Segment p (u,v)) : r.Visited p (u,v) := by
  obtain ⟨x,hx,n,f,g,eq,s⟩ := h
  have a (i : ℕ) (hi : i ≤ n) : 0 ≤ r.w.sign*((f i).1-u) := by
    rcases hi.eq_or_lt with rfl|l
    · simp [eq]
    exact (s i l).2.le
  have aux (i : ℕ) (hi : i ≤ n) : r.Visited p (f i) := by
    induction i with
    | zero =>
      rw [g]
      have t := r.visit_entry hp (overlap_dist hx)
      rw [entry,angle_dist] at t
      exact t
    | succ i ih =>
      exact r.visit_next hp (ih (by omega)) (s i hi).1 (a _ hi)
  rw [← eq]; exact aux n le_rfl

def terminal (p : ℝ) := r.sheet p 0
def mapHeight (p : ℝ) := physicalV r.η p u (r.terminal p)

theorem terminal_point (p : ℝ) : r.point p 0 (r.terminal p) = (u,r.mapHeight p) := by
  simp [point,RK.atSource,RK.startU,mapHeight,physicalV]

theorem reading_iff (hp : p ∈ pBox) (v : ℝ) :
    mapReading r.T r.w r.η (r.attackAt p) r.k v ↔ v = r.mapHeight p := by
  constructor
  · rintro ⟨f,hf,x,hx,n,_,X,g,e,_,s⟩
    rw [r.map_graph_unique hp hf] at g
    have a : r.Segment p (u,v) :=
      ⟨x,hx,n,X,by rw [g,r.origin_eq hp]; rfl,e,s⟩
    rcases r.segment_visit hp a with ⟨D,hd,t⟩|⟨D,_,t⟩
    · have b := r.distance p D (r.entry p D)
      rw [← t] at b
      simp only [sub_self,mul_zero] at b
      linarith [hd.1]
    have b := r.distance p D (r.sheet p D)
    rw [← t] at b
    simp only [sub_self,mul_zero] at b
    rw [← b] at t
    exact congrArg Prod.snd (t.trans (r.terminal_point p))
  · rintro rfl
    apply r.segment_reading hp
    rw [← r.terminal_point]
    obtain ⟨_,h⟩ := r.covered hp
    exact (h 0 (by constructor <;> norm_num)).segment

theorem reading_unique (hp : p ∈ pBox) :
    ∃! v, mapReading r.T r.w r.η (r.attackAt p) r.k v :=
  ⟨_,(r.reading_iff hp _).mpr rfl,fun v => (r.reading_iff hp v).mp⟩

end Setup

end Circle

end
end RKPilot.Physical.Finite

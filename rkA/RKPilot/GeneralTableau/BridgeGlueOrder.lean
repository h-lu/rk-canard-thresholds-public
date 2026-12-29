module
public import RKPilot.GeneralTableau.BridgeDetuningSeam
import all RKPilot.GeneralTableau.OverlapOrbit

/-! The finite stack of actual fundamental-arc images has only endpoint
identifications. This is the value gluing needed before taking a common
target or following an outward stopped chain. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
noncomputable section

/-- The order information for a finite stack of oriented graph images.
The seams identify physical points, not only their projected abscissae. -/
structure ArcStack (p : ℕ → ℝ → Plane) (lo a : ℝ) (N : ℕ) : Prop where
  length : lo < a
  ordered : ∀ i ≤ N+1, StrictMonoOn (fun t => (p i t).1) (Icc lo a)
  seam : ∀ i ≤ N, p (i+1) a = p i lo

namespace ArcStack
variable {p : ℕ → ℝ → Plane} {lo a : ℝ} {N : ℕ} (s : ArcStack p lo a N)
include s

theorem left_mem : lo ∈ Icc lo a := ⟨le_rfl,s.length.le⟩
theorem right_mem : a ∈ Icc lo a := ⟨s.length.le,le_rfl⟩

theorem drop {i t} (hi : i ≤ N) (ht : t ∈ Icc lo a) :
    (p (i+1) t).1 < (p i t).1 := by
  have upper := (s.ordered (i+1) (by omega)).monotoneOn ht s.right_mem ht.2
  have seam := congrArg Prod.fst (s.seam i hi)
  rcases eq_or_lt_of_le ht.1 with e|e
  · subst t
    exact ((s.ordered (i+1) (by omega)) s.left_mem s.right_mem s.length).trans_eq seam
  · exact (upper.trans_eq seam).trans_lt ((s.ordered i (by omega)) s.left_mem ht e)

theorem earlier {i j t} (ij : i ≤ j) (hj : j ≤ N+1) (ht : t ∈ Icc lo a) :
    (p j t).1 ≤ (p i t).1 := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih => exact (s.drop (by omega) ht).le.trans (ih (by omega))

/-- Distinct image intervals can touch only at one adjacent endpoint. -/
theorem separated {i j t v} (ij : i < j) (hj : j ≤ N+1)
    (ht : t ∈ Icc lo a) (hv : v ∈ Icc lo a) :
    (p j v).1 ≤ (p i t).1 := by
  calc
    (p j v).1 ≤ (p j a).1 := (s.ordered j hj).monotoneOn hv s.right_mem hv.2
    _ ≤ (p (i+1) a).1 := s.earlier (by omega) hj s.right_mem
    _ = (p i lo).1 := congrArg Prod.fst (s.seam i (by omega))
    _ ≤ (p i t).1 := (s.ordered i (by omega)).monotoneOn s.left_mem ht ht.1

theorem adjacent_of_eq {i j t v} (ij : i < j) (hj : j ≤ N+1)
    (ht : t ∈ Icc lo a) (hv : v ∈ Icc lo a) (eq : (p j v).1 = (p i t).1) :
    j = i+1 ∧ t = lo ∧ v = a := by
  have ji : i+1 ≤ j := by omega
  have mono := s.earlier ji hj s.right_mem
  have seam := congrArg Prod.fst (s.seam i (by omega))
  have vl := (s.ordered j hj).monotoneOn hv s.right_mem hv.2
  have tl := (s.ordered i (by omega)).monotoneOn s.left_mem ht ht.1
  have ja : j = i+1 := by
    by_contra ne
    have d := s.drop (i := i+1) (by omega) s.right_mem
    have k := s.earlier (i := i+2) (j := j) (by omega) hj s.right_mem
    linarith only [d,k,vl,seam,tl,eq]
  subst j
  refine ⟨rfl,?_,?_⟩
  · apply (s.ordered i (by omega)).injOn ht s.left_mem
    linarith only [mono,seam,vl,tl,eq]
  · apply (s.ordered (i+1) hj).injOn hv s.right_mem
    linarith only [mono,seam,vl,tl,eq]

/-- All representations of a projected target give the same full point. -/
theorem fibre {i j t v} (hi : i ≤ N+1) (hj : j ≤ N+1) (ht : t ∈ Icc lo a)
    (hv : v ∈ Icc lo a) (eq : (p i t).1 = (p j v).1) : p i t = p j v := by
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨rfl,rfl,rfl⟩ := s.adjacent_of_eq h hj ht hv eq.symm
    exact (s.seam i (by omega)).symm
  · subst j
    rw [(s.ordered i hi).injOn ht hv eq]
  · obtain ⟨rfl,rfl,rfl⟩ := s.adjacent_of_eq h hi hv ht eq
    exact s.seam j (by omega)

end ArcStack

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {d r h C ℓ : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
  {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}

theorem SectionFamily.stack (f : SectionFamily T J φ U w d r h C S e a N y) (rp : 0 < r)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    ArcStack (fun i t => phaseImage T J φ w d r h S i (t,L)) (3*U.δ/4) (a L) (N L) where
  length := f.length_pos L hl
  ordered i hi _ ht _ hv tv := (div_lt_div_iff_of_pos_right rp).mp ((f.arc L hl).ordered i hi ht hv tv)
  seam i hi := congrArg (fun p : Plane => (radius w p,p.2)) ((f.arc L hl).seam i hi)

theorem launch_radius (t L : ℝ) :
    (phaseImage T J φ w d r h S 0 (t,L)).1 = t := radius_base w L t

theorem launch_height (t L : ℝ) :
    (phaseImage T J φ w d r h S 0 (t,L)).2 = φ (outward w*t)+r^2*S (base w L t) := rfl

/-- The launch endpoint stays in the physical overlap. Only the proven
forward collar drift and strict base order are needed for this conclusion. -/
theorem SectionFamily.launch_band (f : SectionFamily T J φ U w d r h C S e a N y)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid)
    (small : U.driftHi*h*r^2 < U.δ/8) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    a L ∈ Ioo (3*U.δ/4) (7*U.δ/8) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := c
  refine ⟨f.length_pos L hl,?_⟩
  have dp := valid.1
  have b0 := in_collar (U := U) w dp (u := 3*U.δ/4)
    (show 3*U.δ/4 ∈ Icc (U.δ/2) U.δ by constructor <;> linarith) hl
  have b1 := in_collar (U := U) w dp (u := 7*U.δ/8)
    (show 7*U.δ/8 ∈ Icc (U.δ/2) U.δ by constructor <;> linarith) hl
  cases w with
  | attracting =>
    have drift := (g.drift _ b1).2
    change (e (base .attracting L (7*U.δ/8))).1-(-1)*(7*U.δ/8) ≤ _ at drift
    apply (f.order L hl).lt_iff_lt.mp
    rw [f.endpoint L hl]
    change 3*U.δ/4 < -1*(e (base .attracting L (7*U.δ/8))).1
    linarith only [drift,small]
  | repelling =>
    have drift := (g.drift _ b0).2
    change (e.symm (base .repelling L (3*U.δ/4))).1-1*(3*U.δ/4) ≤ _ at drift
    have eq := (predecessor_inward (w := .repelling) (show CollarChoice T J φ U .repelling d r h ℓ S e from
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩) (a L,L)).1
    change predecessor .repelling e (inward .repelling e L (a L),L) = a L at eq
    rw [f.endpoint L hl] at eq
    change 1*(e.symm (base .repelling L (3*U.δ/4))).1 = a L at eq
    linarith only [drift,eq,small]

/-- Read the retained graph at a fixed outward target and detuning. -/
def ArcReading (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h : ℝ) (S : Plane → ℝ) (a : ℝ → ℝ) (N : ℝ → ℕ) (b : Plane) (v : ℝ) : Prop :=
  ∃ i ≤ N b.2+1, ∃ t ∈ Icc (3*U.δ/4) (a b.2),
    phaseImage T J φ w d r h S i (t,b.2) = (b.1,v)

/-- The height is a function of the target, even at a seam. -/
theorem SectionFamily.reading_unique (f : SectionFamily T J φ U w d r h C S e a N y)
    (rp : 0 < r) {b : Plane} (hl : b.2 ∈ Icc U.Llo U.Lhi) {v v' : ℝ}
    (hv : ArcReading T J φ U w d r h S a N b v) (hv' : ArcReading T J φ U w d r h S a N b v') :
    v = v' := by
  obtain ⟨i,hi,t,ht,eq⟩ := hv
  obtain ⟨j,hj,s,hs,eq'⟩ := hv'
  have same := (f.stack rp hl).fibre hi hj ht hs
    ((congrArg Prod.fst eq).trans (congrArg Prod.fst eq').symm)
  exact congrArg Prod.snd (eq.symm.trans (same.trans eq'))

/-- Every retained point whose target still lies on the physical collar is
the actual collar point, not another graph with the same tangent jet. -/
theorem SectionFamily.overlap_point (f : SectionFamily T J φ U w d r h C S e a N y)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid) (rp : 0 < r)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (cap : a L ≤ U.δ)
    {t : ℝ} (ht : t ∈ Icc (3*U.δ/4) (a L)) {i : ℕ} (hi : i ≤ N L+1)
    (outer : U.δ/2 ≤ (phaseImage T J φ w d r h S i (t,L)).1) :
    let p := point T J φ w d r h S i (t,L)
    p = collarGraphPoint φ (r^2) S (p.1,L) := by
  let p := fun i => point T J φ w d r h S i (t,L)
  let u := fun j => radius w (p j)
  have st := f.stack rp hl
  have start : u 0 = t := radius_base w L t
  have band (j) (hj : j ≤ i) : u j ∈ Icc (U.δ/2) U.δ := by
    refine ⟨outer.trans (st.earlier hj hi ht),?_⟩
    have prev := st.earlier (i := 0) (j := j) (by omega) (hj.trans hi) ht
    change u j ≤ u 0 at prev
    exact (prev.trans_eq start).trans (ht.2.trans cap)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := c
  have step (j) (hj : j < i) (ih : p j = collarGraphPoint φ (r^2) S ((p j).1,L)) :
      p (j+1) = collarGraphPoint φ (r^2) S ((p (j+1)).1,L) := by
    let z := ((p j).1,L)
    have same : base w L (u j) = z := by
      ext <;> cases w <;> simp [u,z,base,OverlapOrbit.radius,outward]
    have inside := g.location.chart.fixed.normal.2.1 (same ▸ in_collar w valid.1 (band j hj.le) hl)
    have law := g.location.endpoint z inside
    have hit := ((f.arc L hl).edge j (by omega) t ht _).mpr rfl
    change branch (oriented T w) _ _ _ _ (p j) (p (j+1)) at hit
    rw [ih] at hit
    have dest := (law.2.1 _).mp hit
    have hx := congrArg (fun v : Plane => v.1) dest
    have px : ((p (j+1)).1,L) = e z := Prod.ext hx law.1.symm
    exact dest.trans (congrArg (collarGraphPoint φ (r^2) S) px.symm)
  have all (j : ℕ) (hj : j ≤ i) : p j = collarGraphPoint φ (r^2) S ((p j).1,L) := by
    induction j with
    | zero => exact rfl
    | succ j ih => exact step j (by omega) (ih (by omega))
  exact all i le_rfl

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

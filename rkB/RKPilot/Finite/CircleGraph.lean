module
public import RKPilot.Finite.CircleProjection

/-! A contracting graph transform on the complete period-two covering line. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

open scoped BoundedContinuousFunction

private def graphs := {f : ℝ →ᵇ ℝ | Admissible f}
private abbrev Graph := ↥graphs

private theorem graphs_closed : IsClosed graphs := by
  have ev (x : ℝ) := (BoundedContinuousFunction.lipschitz_eval_const (β:=ℝ) x).continuous
  have allClosed {P : ℝ → (ℝ →ᵇ ℝ) → Prop} (hc : ∀ x, IsClosed {e | P x e}) :
      IsClosed {e | ∀ x, P x e} := by rw [ofPred_forall]; exact isClosed_iInter hc
  have eq : graphs = {e : ℝ →ᵇ ℝ | ∀ x, e (x+2) = e x} ∩
    ({e : ℝ →ᵇ ℝ | ∀ x, e x ∈ inside} ∩ {e : ℝ →ᵇ ℝ | slope e}) := by
    ext e
    exact ⟨fun h => ⟨h.per,h.strip,h.cone⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [eq]
  exact IsClosed.inter (allClosed (fun x : ℝ => isClosed_eq (ev (x+2)) (ev x)))
    (IsClosed.inter (allClosed (fun x : ℝ => isClosed_Icc.preimage (ev x)))
      (allClosed (fun x : ℝ => allClosed (fun y : ℝ =>
        isClosed_le ((ev x).sub (ev y)).abs continuous_const))))

private instance : CompleteSpace Graph := graphs_closed.isComplete.completeSpace_coe
private instance : Nonempty Graph := ⟨⟨BoundedContinuousFunction.const ℝ (15/100),
  fun _ => rfl,fun _ => by change (15/100:ℝ) ∈ inside; norm_num [inside],
  fun x y => by change |(15/100:ℝ)-15/100| ≤ _; simp⟩⟩

private def toGraph (f : ℝ → ℝ) (h : Admissible f) : Graph :=
  ⟨BoundedContinuousFunction.mkOfBound ⟨f,h.cone.lip.continuous⟩ 1 (fun x y => by
    change |f x-f y| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(h.strip x).1,(h.strip x).2,(h.strip y).1,(h.strip y).2]),h⟩

namespace Setup
variable (r : Setup) {p q x y z v : ℝ} {g : ℝ → ℝ}

structure Invariant (p : ℝ) (g : ℝ → ℝ) : Prop extends Admissible g where
  image : ∀ x, r.out p g x = g (r.proj p g x)

theorem regraph_compare (hp : p ∈ pBox) (hq : q ∈ pBox) (hg : Admissible g)
    {f : ℝ → ℝ} (hf : slope f) (eq : ∀ x, r.out q g x = f (r.proj q g x))
    (x : ℝ) (hz : z ∈ tube) :
    |(r.advance p (x,z)).2 - f (r.advance p (x,z)).1| ≤
      r.shrink*|z-g x| + 32/100*r.k*r.η*|p-q| := by
  have a := r.transverse hp hq x hz (inside_tube (hg.strip x))
  have b := hf (r.proj q g x) (r.advance p (x,z)).1
  rw [← eq,abs_sub_comm (r.proj q g x)] at b
  refine (abs_sub_le _ (r.out q g x) _).trans ?_
  unfold proj out at *
  linarith only [a,b]

private def regraph (hp : p ∈ pBox) (hg : Admissible g) :=
  r.out p g ∘ (Equiv.ofBijective (r.proj p g) (r.proj_bijective hp hg)).symm

private theorem regraph_at (hp : p ∈ pBox) (hg : Admissible g) (x : ℝ) :
    r.out p g x = r.regraph hp hg (r.proj p g x) := by
  let e := Equiv.ofBijective (r.proj p g) (r.proj_bijective hp hg)
  change r.out p g x = r.out p g (e.symm (e x))
  rw [Equiv.symm_apply_apply]

private theorem regraph_admissible (hp : p ∈ pBox) (hg : Admissible g) :
    Admissible (r.regraph hp hg) := by
  have onto := (r.proj_bijective hp hg).surjective
  constructor
  · intro t
    obtain ⟨x,rfl⟩ := onto t
    rw [← (r.proj_period p hg x).1,← r.regraph_at,← r.regraph_at,(r.proj_period p hg x).2]
  · intro t
    obtain ⟨x,rfl⟩ := onto t
    rw [← r.regraph_at]
    exact r.advance_keeps hp (X := (x,g x)) (hg.strip x)
  · intro s t
    obtain ⟨x,rfl⟩ := onto s
    obtain ⟨y,rfl⟩ := onto t
    rw [← r.regraph_at,← r.regraph_at]
    exact (r.along_graph hp hg x y).2

private def transform (hp : p ∈ pBox) (e : Graph) : Graph :=
  toGraph (r.regraph hp (g := e.val) e.2) (r.regraph_admissible hp e.2)

theorem invariant_exists (hp : p ∈ pBox) : ∃ g, r.Invariant p g := by
  let T := r.transform hp
  let c : ℝ≥0 := ⟨r.shrink,r.shrink_pos.le⟩
  have h : ContractingWith c T := by
    refine ⟨r.shrink_lt,LipschitzWith.of_dist_le_mul fun e f => ?_⟩
    change dist (T e).val (T f).val ≤ r.shrink*dist e.val f.val
    apply (BoundedContinuousFunction.dist_le (mul_nonneg r.shrink_pos.le dist_nonneg)).mpr
    intro t
    have pe : Admissible e.val := e.2
    have pf : Admissible f.val := f.2
    obtain ⟨x,rfl⟩ := (r.proj_bijective hp pe).surjective t
    have g := r.regraph_compare hp hp pf (r.regraph_admissible hp pf).cone
      (r.regraph_at hp pf) x (inside_tube (pe.strip x))
    simp only [sub_self,abs_zero,mul_zero,add_zero] at g
    change |r.regraph hp pe (r.proj p e.val x) -
      r.regraph hp pf (r.proj p e.val x)| ≤ _
    rw [← r.regraph_at]
    exact g.trans (mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.dist_coe_le_dist (f := e.val) (g := f.val) x) r.shrink_pos.le)
  let e := h.fixedPoint T
  have fix : T e = e := h.fixedPoint_isFixedPt
  exact ⟨e.val,e.2,fun x => (r.regraph_at hp (g := e.val) e.2 x).trans
    (congrArg (fun t : Graph => t.val (r.proj p e.val x)) fix)⟩

def inlet (p : ℝ) := Classical.epsilon (r.Invariant p)
theorem inlet_spec (hp : p ∈ pBox) : r.Invariant p (r.inlet p) :=
  Classical.epsilon_spec (r.invariant_exists hp)

end Setup

end Circle

end
end RKPilot.Physical.Finite

module
public import RKPilot.GeneralTableau.DotMatchedShiftedProjection
import all RKPilot.GeneralTableau.BridgeDetuningSelection
import Mathlib.Tactic.Choose

/-! Physical section family with no global unshifted collar premise. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open AdmissionJets BridgeDetuning
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r h L : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}


structure ShiftedSection (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d r h K C : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane)
    (a : ℝ → ℝ) (N : ℝ → ℕ) (y : ℝ → ℝ) : Prop where
  family : SectionFamily T J φ U w d r h C S e a N y
  launch : ∀ L ∈ Icc U.Llo U.Lhi, a L ∈ Ioc (3*U.δ/4) (7*U.δ/8)
  positive : ∀ L ∈ Icc U.Llo U.Lhi, 0 < N L
  retained : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3*U.δ/4) (a L),
    ∃ m, N L ≤ m ∧ Retained T J φ U w d r h L K (point T J φ w d r h S 0 (t,L)) m
  domain : ∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N L, ∀ t ∈ Icc (3*U.δ/4) (a L),
    EdgeDomain J φ U w (r^2) L (point T J φ w d r h S i (t,L)) (point T J φ w d r h S (i+1) (t,L))

/-- The jet and projection budgets are for this one family of trajectories.
The common count applies to the closed arc at L and can vary with L. -/
theorem shifted_section_family {A E K M W B σ : ℝ}
    (raw : RawJets T J φ U w d r h A E)
    (ref : InnerReference.Bounds J φ U.δ M)
    (uδ : 0 < U.δ) (d1 : U.δ ≤ 1) (smallR : r ≤ U.δ/8)
    (W0 : 0 ≤ W) (cap : M*(1+W)+1 ≤ A) (wr : ∀ L ∈ Icc U.Llo U.Lhi, |L| ≤ W)
    (Mp : 0 ≤ M) (kp : 0 ≤ K) (ep : 1 ≤ E)
    (rp : 0 < r) (hp : 0 < h) (hs : h ≤ 1/6) (small : 18*E*h ≤ 1/4)
    (kr : K*r ≤ 1) (stop : 3*(h*r^2) ≤ U.δ/8)
    (regular : ∀ x, |x| < 2*U.δ → ContDiffAt ℝ 2 φ x)
    (sp : 0 < σ) (bp : 0 < B) (joint : boundedJointJet 7 B S)
    (patches : ∀ L ∈ Icc U.Llo U.Lhi, PhysicalOverlap T J φ U w (r^2) h σ L S e)
    (retained : ∀ L ∈ Icc U.Llo U.Lhi, ArcRetention T J φ U w d r h L K S e) :
    let Z := projectionConstant E (M*(1+W)) K
    let Btan := 8*Z+4+B
    let gain := 16*(2*Z+1)
    let C := Z*(1+Btan+gain)+Btan+3*gain+Z
    Z*r*(1+Btan+gain)^2 ≤ 1 →
      ∃ a N y, ShiftedSection T J φ U w d r h K C S e a N y := by
  classical
  intro Z Btan gain C tiny
  have zp : 0 ≤ Z := by
    dsimp only [Z,projectionConstant]
    have : 0 ≤ E := zero_le_one.trans ep
    positivity
  have mesh : h*r ≤ 1/2 := by
    have r1 : r ≤ 1 := by linarith only [smallR,d1]
    exact (mul_le_of_le_one_right hp.le r1).trans (hs.trans (by norm_num))
  have arcs (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :
      ∃ a N y, inward w e L a=3*U.δ/4 ∧ a∈Ioc (3*U.δ/4) (7*U.δ/8) ∧
        0 < N ∧ SectionArc T J φ U w d r h L C S a N ∧
        (∃ i≤N+1, ∃ t∈Icc (3*U.δ/4) a, point T J φ w d r h S i (t,L)=(0,y)) ∧
        (∀ t∈Icc (3*U.δ/4) a, ∃ m, N≤m ∧ Retained T J φ U w d r h L K
          (point T J φ w d r h S 0 (t,L)) m) ∧
        ∀ i≤N, ∀ t∈Icc (3*U.δ/4) a, EdgeDomain J φ U w (r^2) L
          (point T J φ w d r h S i (t,L)) (point T J φ w d r h S (i+1) (t,L)) := by
    have patch := patches L hl
    have ret := retained L hl
    obtain ⟨center,cells⟩ := reached_projection raw ref d1 smallR cap (wr L hl) Mp kp ep
      rp hp hs small kr hl
    obtain ⟨b,hb,eb,N,nz,sec⟩ := shifted_section_of_interval rp hp uδ sp zp
      (by dsimp [Btan]; linarith only [zp,bp]) (by dsimp [Btan]; linarith only [bp])
      (le_refl gain) (by dsimp [Btan]; linarith only [zp])
      tiny mesh stop joint patch ret center cells
    have bmax : b≤7*U.δ/8 := by linarith only [hb.2,stop]
    obtain ⟨y,hy,_⟩ := sec.sectionValue
    have domains := retained_domains rp hp uδ (by linarith only [stop,uδ]) regular patch.ordered eb bmax ret sec
    refine ⟨b,N,y,eb,⟨by linarith only [hb.1,mul_pos hp (sq_pos_of_pos rp)],bmax⟩,nz,sec,hy,?_,domains⟩
    intro t ht
    obtain ⟨a,_,ea,cert⟩ := ret
    have eq := patch.ordered.injective (ea.trans eb.symm)
    subst a
    obtain ⟨m,_,kept,_⟩ := cert t ht
    refine ⟨m,?_,kept⟩
    by_contra! fail
    have pos := sec.positive (m+1) (by omega) t ht
    exact (not_lt_of_ge kept.crossing.2) (div_pos pos rp)
  choose! a N y endpoint launch positive arc value kept domain using arcs
  exact ⟨a,N,y,⟨endpoint,fun L hl => (launch L hl).1,fun L hl => (patches L hl).ordered,
    arc,value⟩,launch,positive,kept,domain⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

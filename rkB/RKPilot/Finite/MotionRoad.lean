module
public import RKPilot.Finite.MotionBudget

/-! Restrictions of the selected readings to a smooth one-parameter family. Only actual admitted setups are used. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

structure Road (w : Wing) where
  setup : ℝ → Setup
  p : ℝ → ℝ
  valid : ∀ t, p t ∈ pBox
  wing : ∀ t, (setup t).w = w
  smooth : ContDiffAt ℝ 2 (fun t => (setup t).params (p t)) 0

abbrev run := Ioo (0:ℝ) (1/20)
theorem run_sub : run ⊆ corridor := Ioo_subset_Icc_self

theorem full_inner (h : x ∈ fullTurn) : patch ∈ 𝓝 x :=
  Icc_mem_nhds (by linarith [h.1]) (by linarith [h.2])

theorem tube_inner (h : z ∈ inside) : tube ∈ 𝓝 z :=
  Icc_mem_nhds (by linarith [h.1]) (by linarith [h.2])

namespace Road
variable (r : Road w)

abbrev start := r.setup 0
def input (a : Domain) : Source := ((r.setup a.1.1).params (r.p a.1.1),a.1.2,a.2)
def fetch (a : Plane) : Query := ((r.setup a.1).params (r.p a.1),a.2)
def incident (a : Plane) := (r.setup a.1).inlet (r.p a.1) a.2
def inner (a : Plane) := (r.setup a.1).sheet (r.p a.1) a.2
def outerStep (a : Domain) := (r.setup a.1.1).advance (r.p a.1.1) (a.1.2,a.2)
def raw (a : Domain) := ((r.setup a.1.1).travel (r.p a.1.1) a.1.2 a.2,
  (r.setup a.1.1).rise (r.p a.1.1) a.1.2 a.2)
def wrap (x : ℝ) := r.start.proj (r.p 0) (r.start.inlet (r.p 0)) x
def arrive (x : ℝ) := r.start.landing (r.p 0) x

theorem fetch_smooth (x : ℝ) : ContDiffAt ℝ 2 r.fetch (base x) :=
  (r.smooth.comp (base x) contDiffAt_fst).prodMk contDiffAt_snd

theorem input_smooth (x z : ℝ) : ContDiffAt ℝ 2 r.input (base x,z) :=
  (r.smooth.comp (base x,z) (by fun_prop : ContDiffAt ℝ 2 (fun a : Domain => a.1.1) (base x,z))).prodMk
    (by fun_prop : ContDiffAt ℝ 2 (fun a : Domain => (a.1.2,a.2)) (base x,z))

theorem represents (a : Plane) :
    Models r.start.w (r.fetch a).1 (r.setup a.1) (r.p a.1) :=
  ⟨(r.wing _).trans (r.wing _).symm,r.valid _,rfl⟩

theorem inlet (x : ℝ) : ContDiffAt ℝ 2 r.incident (base x) := by
  obtain ⟨g,c,e⟩ := r.start.inlet_germ (r.valid 0) x
  have h := r.fetch_smooth x
  apply (c.comp (base x) h).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually e] with t ht
  exact (ht _ _ (r.represents t)).symm

theorem inner_germ (h : x ∈ corridor) :
    ∃ g : Surface, ContDiffAt ℝ 2 g (base x) ∧
      ∀ᶠ a in 𝓝 (base x), a.2 ∈ corridor → g a = r.inner a := by
  obtain ⟨_,b⟩ := r.start.covered (r.valid 0)
  obtain ⟨g,c,e⟩ := (b x h).smooth
  have i := r.fetch_smooth x
  refine ⟨g ∘ r.fetch,c.comp (base x) i,?_⟩
  filter_upwards [i.continuousAt.eventually e] with a ha
  exact ha _ _ (r.represents a)

theorem sheet (h : x ∈ run) : ContDiffAt ℝ 2 r.inner (base x) := by
  obtain ⟨g,c,e⟩ := r.inner_germ (run_sub h)
  apply c.congr_of_eventuallyEq
  have v : ∀ᶠ a in 𝓝 (base x), a.2 ∈ run := continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds h)
  filter_upwards [e,v] with a ha va
  exact (ha (run_sub va)).symm

theorem outer_eq (hx : x ∈ fullTurn) (hz : z ∈ inside) :
    r.outerStep =ᶠ[𝓝 (base x,z)] combined w ∘ r.input := by
  have c : Continuous (fun a : Domain => a.1.2) := by fun_prop
  filter_upwards [c.continuousAt.preimage_mem_nhds (x := (base x,z)) (full_inner hx),
    continuous_snd.continuousAt.preimage_mem_nhds (x := (base x,z)) (tube_inner hz)] with a ha hd
  dsimp only [outerStep,Function.comp_apply,input]
  have b := (r.setup a.1.1).combined_eq (r.valid a.1.1) (X := (a.1.2,a.2)) hd
  rw [r.wing] at b
  exact ((r.setup a.1.1).advance_patch (r.valid a.1.1) (X := (a.1.2,a.2)) ha hd).trans b.symm

theorem outer_smooth (hx : x ∈ fullTurn) (hz : z ∈ inside) :
    ContDiffAt ℝ 2 r.outerStep (base x,z) := by
  have b := r.start.combined_smooth (r.valid 0) (X := (x,z)) (inside_tube hz)
  rw [show r.start.w = w from r.wing 0] at b
  exact (b.comp (base x,z) (r.input_smooth x z)).congr_of_eventuallyEq (r.outer_eq hx hz)

theorem raw_eq : r.raw = rawStep w ∘ r.input := by
  funext a
  change rawStep (r.setup a.1.1).w (r.input a) = rawStep w (r.input a)
  rw [r.wing]

theorem raw_smooth (hx : x ∈ corridor) (hz : z ∈ inside) :
    ContDiffAt ℝ 2 r.raw (base x,z) := by
  have e := rawStep_smooth (r.start.source (r.valid 0) (Setup.wide hx) hz).dom
  change ContDiffAt ℝ 2 (rawStep r.start.w) (r.input (base x,z)) at e
  rw [show r.start.w = w from r.wing 0] at e
  rw [r.raw_eq]
  exact e.comp _ (r.input_smooth x z)

end Road

end Motion

end
end RKPilot.Physical.Finite

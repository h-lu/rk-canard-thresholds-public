module
public import RKPilot.Finite.FlowTerminal
public import RKPilot.Finite.MapRegular

/-! Regularity of both physical matches in a common neighborhood of each admissible point. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {y L k : ℝ} {T : Method}
open scoped Matrix.Norms.Elementwise

theorem flow_split_germ (hy : y ∈ yRange) (hl : L ∈ Ioo (3/8-radius y) (3/8+radius y)) :
    ∃ f : Plane → ℝ, ContDiffAt ℝ 2 f (y,L) ∧
      ∀ᶠ q in 𝓝 (y,L), ∀ h : q.1 ∈ yRange, f q = (flowSection h).split q.2 := by
  obtain ⟨g,c,h⟩ := Shooting.split_germ (slow_mem hy) (capture_map hy (Ioo_subset_Icc_self hl))
  let a := fun q : Plane => (eta q.1,cp*q.2)
  have d : ContDiff ℝ 2 a := by unfold a eta; fun_prop
  refine ⟨g ∘ a,c.comp (y,L) d.contDiffAt,?_⟩
  filter_upwards [d.continuous.continuousAt.eventually h,window_near hl] with q e w
  exact fun hy' => e (slow_mem hy') (capture_map hy' w)

theorem flow_root_germ (hy : y ∈ yRange) :
    ∃ g : ℝ → ℝ, g y = Lf y ∧ ContDiffAt ℝ 2 g y ∧
      ∀ᶠ x in 𝓝 y, x ∈ yRange → g x = Lf x := by
  have hi := selected_flow_interior hy
  obtain ⟨f,c,h⟩ := flow_split_germ hy hi
  have e : f (y,Lf y) = 0 := (h.self_of_nhds hy).trans
    (((flowSection hy).match_iff hy).mp (selected_flow_match hy)).2
  obtain ⟨s,neg,d⟩ := (flowSection hy).slope (Lf y) (Ioo_subset_Icc_self hi)
  have v : HasDerivAt (fun t => f (y,t)) s (Lf y) := by
    apply (d.hasDerivAt (Icc_mem_nhds hi.1 hi.2)).congr_of_eventuallyEq
    have a : Continuous (fun t : ℝ => (y,t)) := by fun_prop
    filter_upwards [a.continuousAt.eventually h] with t ht
    exact ht hy
  obtain ⟨g,b,cg,m,_⟩ := local_root (by decide) c e (by rw [v.deriv]; exact neg.ne)
  have a : ContinuousAt (fun x => (x,g x)) y := continuousAt_id.prodMk cg.continuousAt
  have u := window_near hi
  rw [← b] at h u
  refine ⟨g,b,cg,?_⟩
  filter_upwards [a.eventually h,a.eventually u,m] with x hx xu xm
  intro hy'
  have root := ((flowSection hy').match_iff hy').mpr ⟨xu,(hx hy').symm.trans xm⟩
  exact (flow_realization _ hy').1.unique root (selected_flow_match hy')

def physicalValue (x : TestPoint) := displacement x.1 x.2.1 x.2.2
def valid (x : TestPoint) := Model x.1 x.2.1 x.2.2

theorem Model.displacement_germ (M : Model T y k) :
    ∃ f : TestPoint → ℝ, ContDiffAt ℝ 2 f (position T y k) ∧
      ∀ᶠ x in 𝓝 (position T y k), valid x → f x = physicalValue x := by
  obtain ⟨g,_,cg,hg⟩ := M.smooth_root
  obtain ⟨a,_,ca,ha⟩ := flow_root_germ M.arg
  have c : ContDiff ℝ 2 (fun x : TestPoint => x.2.1) := by fun_prop
  have e : ContDiff ℝ 2 (fun x : TestPoint => eta x.2.1 * cp) := by unfold eta; fun_prop
  refine ⟨fun x => eta x.2.1*cp*(g x-a x.2.1),
    e.contDiffAt.mul (cg.sub (ca.comp _ c.contDiffAt)),?_⟩
  filter_upwards [hg,c.continuous.continuousAt.eventually ha] with x h l
  intro N
  rw [h N,l N.arg]
  rfl

theorem lifted_smooth :
    ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ => lift p.1.1 p.1.2 p.2) := by
  apply ContDiff.prodMk _ contDiff_const
  change ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ => fun i j => tableau p.1.1 p.1.2 p.2 i j)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  unfold tableau
  fun_prop

abbrev Inputs := (ℝ × ℝ) × (ℝ × (ℝ × ℝ))
def input (x : Inputs) : TestPoint := (lift x.1.1 x.1.2 x.2.1,x.2.2)
def domain : Set Inputs := (qRange ×ˢ dRange) ×ˢ (tRange ×ˢ (yRange ×ˢ stepRange))

theorem input_smooth : ContDiff ℝ 2 input := by
  have a : ContDiff ℝ 2 (fun x : Inputs => (x.1,x.2.1)) := by fun_prop
  exact (lifted_smooth.comp a).prodMk (contDiff_snd.comp contDiff_snd)

theorem input_valid {x : Inputs} (h : x ∈ domain) : valid (input x) :=
  Model.lifted h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2

/-- The joint C² assertion for the physical displacement, on all five faces
of the parameter product and for every strictly positive admitted step. -/
theorem physical_section_regularity : sectionRegularity := by
  change ContDiffOn ℝ 2 (physicalValue ∘ input) domain
  intro x hx
  obtain ⟨f,c,h⟩ := Model.displacement_germ (input_valid hx)
  refine (c.comp x input_smooth.contDiffAt).contDiffWithinAt.congr_of_eventuallyEq ?_
    (h.self_of_nhds (input_valid hx)).symm
  filter_upwards [(input_smooth.continuous.continuousAt.eventually h).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with y e hy
  exact (e (input_valid hy)).symm

end
end RKPilot.Physical.Finite

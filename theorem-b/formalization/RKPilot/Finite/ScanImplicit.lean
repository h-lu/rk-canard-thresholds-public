module
public import RKPilot.Finite.ScanContact

/-! Local implicit solution agrees with the global stationary selection on the admissible quadrant. Only the two solved variables have to be interior. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z : ℝ}

abbrev base := qRange ×ˢ yRange
def solution (t : ℝ) (a : Plane) := selected a.1 t a.2
def meeting (q t y : ℝ) : Point := ((q,y),selected q t y)

variable {G : Point → Plane} {f : Plane → Plane}

structure Branch (q t y : ℝ) (G : Point → Plane) (f : Plane → Plane) : Prop where
  columns : Columns t (meeting q t y) G
  value : f (q,y) = selected q t y
  smooth : ContDiffAt ℝ 1 f (q,y)
  solves : ∀ᶠ a in 𝓝 (q,y), G (a,f a) = 0
  selected_eq : ∀ᶠ a in 𝓝 (q,y), a ∈ base → f a = solution t a

theorem Region.branch (r : Region t) (hq : q ∈ qRange) (hy : y ∈ yRange) :
    ∃ G f, Branch q t y G f := by
  have m := (r.data q hq y hy).chosen
  have b : meeting q t y ∈ box := m.mem
  obtain ⟨G,h⟩ := columns r.moment b
  have e : G ((q,y),selected q t y) = 0 := h.value.trans m.zero
  have d : Planar.det (fderiv ℝ G (meeting q t y) ed) (fderiv ℝ G (meeting q t y) ez) ≠ 0 := by
    rw [h.d_chain,h.d_slope]; exact m.regular_zero
  obtain ⟨f,v,c,s,_⟩ := Planar.local_zero (p := (q,y)) (x := selected q t y) h.smooth e d
  refine ⟨G,f,h,v,c,s,?_⟩
  have u : selected q t y ∈ dOpen ×ˢ central := ⟨m.chain_mem,m.max.1⟩
  have a : ContinuousAt (fun p => (p,f p)) (q,y) := continuousAt_id.prodMk c.continuousAt
  have law := h.agrees
  unfold meeting at law
  rw [← v] at u law
  filter_upwards [s,a.eventually law,c.continuousAt.eventually
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds u)] with p sp lp hp
  intro i
  have n := r.data p.1 i.1 p.2 i.2
  have hd : (f p).1 ∈ dRange := Ioo_subset_Icc_self hp.1
  have hz : (f p).2 ∈ core := Ioo_subset_Icc_self hp.2
  exact n.chosen.isolate hd hz ((lp (n.mem hd hz)).symm.trans sp)

namespace Branch
variable (a : Branch q t y G f)
include a

theorem equation {s : ℝ} {i : ℝ → Plane} {v : Plane} (e : i s = (q,y))
    (d : HasDerivAt i v s) :
    fderiv ℝ G (meeting q t y) (v,fderiv ℝ f (q,y) v) = 0 := by
  have h := a.columns.diff
  have b := a.smooth.differentiableAt (by decide)
  have df : HasDerivAt (fun u => f (i u)) (fderiv ℝ f (q,y) v) s := by
    rw [← e] at b ⊢
    exact b.hasFDerivAt.comp_hasDerivAt s d
  let path := fun u => (i u,f (i u))
  have l : path s = meeting q t y := by unfold path; rw [e,a.value]; rfl
  rw [← l] at h ⊢
  have w := h.comp_hasDerivAt s (d.prodMk df)
  have n := a.solves
  rw [← e] at n
  have k : HasDerivAt (fun _ : ℝ => (0:Plane)) (fderiv ℝ G (path s) (v,fderiv ℝ f (q,y) v)) s :=
    w.congr_of_eventuallyEq ((d.continuousAt.eventually n).mono fun _ he => he.symm)
  exact k.unique (hasDerivAt_const s _)

theorem gain_rate :
    ∃ v : Plane, HasDerivWithinAt (fun u => selected u t y) v qRange q ∧
      gain t (meeting q t y) + v.1 • chain t (meeting q t y) + v.2 • slope t (meeting q t y) = 0 := by
  have b : HasDerivAt (fun u => (u,y)) (1,0) q := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d := (a.smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q b
  refine ⟨_,d.hasDerivWithinAt.congr_of_eventuallyEq ?_ a.value.symm,?_⟩
  · filter_upwards [(b.continuousAt.eventually a.selected_eq).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with p hp h
    exact (hp ⟨h,a.columns.valid.2.1⟩).symm
  have e := a.equation (i := fun u => (u,y)) (s := q) rfl b
  rw [a.columns.evaluate] at e
  simpa using e

theorem slow_rate :
    ∃ v : Plane, HasDerivWithinAt (fun u => selected q t u) v yRange y ∧
      slow t (meeting q t y) + v.1 • chain t (meeting q t y) + v.2 • slope t (meeting q t y) = 0 := by
  have b : HasDerivAt (fun u => (q,u)) (0,1) y := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have d := (a.smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt y b
  refine ⟨_,d.hasDerivWithinAt.congr_of_eventuallyEq ?_ a.value.symm,?_⟩
  · filter_upwards [(b.continuousAt.eventually a.selected_eq).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with p hp h
    exact (hp ⟨a.columns.valid.1,h⟩).symm
  have e := a.equation (i := fun u => (q,u)) (s := y) rfl b
  rw [a.columns.evaluate] at e
  simpa using e

end Branch

end Scan

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.ScanRegular

/-! Identification of four derivative columns on the admitted sides of the normalized parameter box. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

def gain (t : ℝ) (x : Point) :=
  derivWithin (fun q => system t ((q,x.1.2),x.2)) qRange x.1.1
def slow (t : ℝ) (x : Point) :=
  derivWithin (fun y => system t ((x.1.1,y),x.2)) yRange x.1.2
def chain (t : ℝ) (x : Point) :=
  derivWithin (fun d => system t (x.1,d,x.2.2)) dRange x.2.1
def slope (t : ℝ) (x : Point) :=
  (deriv (normalized x.1.1 x.2.1 t x.1.2) x.2.2,
    deriv (deriv (normalized x.1.1 x.2.1 t x.1.2)) x.2.2)

structure Columns (t : ℝ) (x : Point) (g : Point → Plane) : Prop where
  valid : x ∈ box
  smooth : ContDiffAt ℝ 1 g x
  agrees : represents (system t) g x

variable {x : Point} {g : Point → Plane}

theorem columns (ht : t ∈ tRange) (h : x ∈ box) : ∃ g, Columns t x g := by
  obtain ⟨g,c,e⟩ := system_germ ht h
  exact ⟨g,h,c,e⟩

namespace Columns

variable (h : Columns t x g)
include h

theorem value : g x = system t x := h.agrees.self_of_nhds h.valid

theorem diff : HasFDerivAt g (fderiv ℝ g x) x :=
  (h.smooth.differentiableAt (by decide)).hasFDerivAt

theorem along {i : ℝ → Point} {a : ℝ} {s : Set ℝ} {v : Point}
    (e : i a = x) (d : HasDerivAt i v a) (b : ∀ᶠ r in 𝓝[s] a, i r ∈ box) :
    HasDerivWithinAt (fun u => system t (i u)) (fderiv ℝ g x v) s a := by
  subst x
  have u := h.diff.comp_hasDerivAt a d
  apply u.hasDerivWithinAt.congr_of_eventuallyEq _ h.value.symm
  filter_upwards [b,(d.continuousAt.eventually h.agrees).filter_mono nhdsWithin_le_nhds]
    with z hz e
  exact (e hz).symm

theorem d_gain : fderiv ℝ g x eq₁ = gain t x := by
  have a : HasDerivAt (fun q => ((q,x.1.2),x.2)) eq₁ x.1.1 :=
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  apply Eq.symm
  apply HasDerivWithinAt.derivWithin _ (unique_gain h.valid.1)
  apply h.along rfl a
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ⟨hu,h.valid.2⟩

theorem d_chain : fderiv ℝ g x ed = chain t x := by
  have a : HasDerivAt (fun d => (x.1,d,x.2.2)) ed x.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have b := h.valid
  apply Eq.symm
  apply HasDerivWithinAt.derivWithin _ (unique_chain b.2.2.1)
  apply h.along rfl a
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ⟨b.1,b.2.1,hu,b.2.2.2⟩

theorem d_slow : fderiv ℝ g x ey = slow t x := by
  have a : HasDerivAt (fun y => ((x.1.1,y),x.2)) ey x.1.2 :=
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
  have b := h.valid
  have c : Continuous (fun y : ℝ => 80*y) := by fun_prop
  apply Eq.symm
  apply HasDerivWithinAt.derivWithin _ (unique_y b.2.1)
  apply h.along rfl a
  filter_upwards [self_mem_nhdsWithin,
    (continuousAt_const.eventually_lt c.continuousAt b.2.2.2.2).filter_mono nhdsWithin_le_nhds]
    with u hu j
  exact ⟨b.1,hu,b.2.2.1,b.2.2.2.1,j⟩

theorem d_slope : fderiv ℝ g x ez = slope t x := by
  have a : HasDerivAt (fun z => (x.1,x.2.1,z)) ez x.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have b := h.valid
  have c := h.along (s := univ) rfl a (by
    rw [nhdsWithin_univ]
    filter_upwards [isOpen_Ioo.mem_nhds b.2.2.2] with z hz
    exact ⟨b.1,b.2.1,b.2.2.1,hz⟩)
  have d := c.hasDerivAt (univ_mem)
  exact Prod.ext (first_deriv d).deriv.symm (second_deriv d).deriv.symm

theorem evaluate (v : Point) :
    fderiv ℝ g x v =
      v.1.1 • gain t x + v.1.2 • slow t x + v.2.1 • chain t x + v.2.2 • slope t x := by
  rw [← h.d_gain,← h.d_slow,← h.d_chain,← h.d_slope,← map_smul,← map_smul,← map_smul,
    ← map_smul,← map_add,← map_add,← map_add]
  congr 1
  ext <;> simp [eq₁,ey,ed,ez]

end Columns

end Scan

end
end RKPilot.Physical.Finite

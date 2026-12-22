module
public import RKPilot.Finite.StepScale

/-! The true normalized function in the coordinates (q,y,d,z), with fixed centered moment. The derivative in z is ordinary throughout the interior step band. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

abbrev Point := Plane × Plane
def pt (q d y z : ℝ) : Point := ((q,y),d,z)
def box : Set Point := {x | x.1.1 ∈ qRange ∧ x.1.2 ∈ yRange ∧ x.2.1 ∈ dRange ∧
  x.2.2 ∈ Ioo 0 (80*x.1.2)}
def F (t : ℝ) (x : Point) := normalized x.1.1 x.2.1 t x.1.2 x.2.2
def system (t : ℝ) (x : Point) : Plane :=
  (F t x,deriv (normalized x.1.1 x.2.1 t x.1.2) x.2.2)
def step (x : Point) := kStep x.1.2 x.2.2
def place (t : ℝ) (x : Point) : TestPoint := position (lift x.1.1 x.2.1 t) x.1.2 (step x)
def scale (x : Point) := physicalFactor x.1.2 (step x)

variable {x : Point}

theorem in_box (hq : q ∈ qRange) (hd : d ∈ dRange) (hy : y ∈ yRange)
    (hz : z ∈ Icc (1/4) 4) : pt q d y z ∈ box := ⟨hq,hy,hd,band_step hy hz⟩

theorem here (ht : t ∈ tRange) (h : x ∈ box) : valid (place t x) :=
  Model.lifted h.1 h.2.2.1 ht h.2.1 (k_valid h.2.1 (Ioo_subset_Ioc_self h.2.2.2))

theorem scale_positive (h : x ∈ box) : 0 < scale x :=
  physicalFactor_pos (argument_pos h.2.1) (k_valid h.2.1 (Ioo_subset_Ioc_self h.2.2.2)).1

theorem step_smooth (h : x ∈ box) : ContDiffAt ℝ 2 step x := by
  unfold step kStep
  fun_prop (disch := exact (argument_pos h.2.1).ne')

theorem place_smooth (t : ℝ) (h : x ∈ box) : ContDiffAt ℝ 2 (place t) x := by
  have a : ContDiff ℝ 2 (fun x : Point => ((x.1.1,x.2.1),t)) := by fun_prop
  exact (lifted_smooth.comp a).contDiffAt.prodMk
    ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk (step_smooth h))

theorem scale_smooth (h : x ∈ box) : ContDiffAt ℝ 2 scale x := by
  have b : ContDiff ℝ 2 (fun p : Plane => physicalFactor p.1 p.2) := by
    unfold physicalFactor normalizedFactor eta
    fun_prop
  exact b.contDiffAt.comp x ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk (step_smooth h))

def represents {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : Point → E) (x : Point) :=
  ∀ᶠ v in 𝓝 x, v ∈ box → g v = f v

theorem value_germ (ht : t ∈ tRange) (h : x ∈ box) :
    ∃ f : Point → ℝ, ContDiffAt ℝ 2 f x ∧ represents (F t) f x := by
  obtain ⟨g,c,hg⟩ := Model.displacement_germ (here ht h)
  have a := place_smooth t h
  refine ⟨fun v => g (place t v)/scale v,(c.comp x a).div (scale_smooth h) (scale_positive h).ne',?_⟩
  unfold represents
  filter_upwards [a.continuousAt.eventually hg] with v hv
  intro b
  rw [hv (here ht b),div_eq_iff (scale_positive b).ne',mul_comm]
  exact value_eq _ _ _ (argument_pos b.2.1) b.2.2.2.1

theorem step_agrees {f : Point → ℝ} (h : x ∈ box) (e : represents (F t) f x) :
    normalized x.1.1 x.2.1 t x.1.2 =ᶠ[𝓝 x.2.2] fun z => f (x.1,x.2.1,z) := by
  have a : Continuous (fun z : ℝ => (x.1,x.2.1,z)) := by fun_prop
  filter_upwards [a.continuousAt.eventually e,isOpen_Ioo.mem_nhds h.2.2.2] with z hz i
  exact (hz ⟨h.1,h.2.1,h.2.2.1,i⟩).symm

set_option maxHeartbeats 800000 in
theorem smooth_z (ht : t ∈ tRange) (h : pt q d y z ∈ box) :
    ContDiffAt ℝ 2 (normalized q d t y) z := by
  unfold pt at h
  obtain ⟨f,c,hf⟩ := value_germ ht h
  have c' : ContDiffAt ℝ 2 (fun v => f ((q,y),d,v)) z :=
    c.comp z (by fun_prop : ContDiffAt ℝ 2 (fun v => ((q,y),d,v)) z)
  have b := step_agrees h hf
  dsimp only at b
  exact c'.congr_of_eventuallyEq b

def ez : Point := ((0,0),0,1)
def ed : Point := ((0,0),1,0)
def ey : Point := ((0,1),0,0)
def eq₁ : Point := ((1,0),0,0)
def bundle (f : Point → ℝ) (x : Point) : Plane := (f x, fderiv ℝ f x ez)

theorem bundle_eq {f : Point → ℝ} (h : x ∈ box) (c : ContDiffAt ℝ 2 f x)
    (e : represents (F t) f x) : bundle f x = system t x := by
  have a : HasDerivAt (fun z : ℝ => (x.1,x.2.1,z)) ez x.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have d := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x.2.2 a
  exact Prod.ext (e.self_of_nhds h) (d.congr_of_eventuallyEq (step_agrees h e)).deriv.symm

theorem system_germ (ht : t ∈ tRange) (h : x ∈ box) :
    ∃ g : Point → Plane, ContDiffAt ℝ 1 g x ∧ represents (system t) g x := by
  obtain ⟨f,c,hf⟩ := value_germ ht h
  refine ⟨bundle f,(c.of_le (by decide)).prodMk
    ((c.fderiv_right (by decide)).clm_apply contDiffAt_const),?_⟩
  unfold represents at *
  filter_upwards [c.eventually (by decide),eventually_eventually_nhds.mpr hf] with v cv ev
  exact fun b => bundle_eq b cv ev

theorem F_continuous (ht : t ∈ tRange) : ContinuousOn (F t) box := by
  intro v hv
  obtain ⟨_,c,e⟩ := value_germ ht hv
  apply c.continuousAt.continuousWithinAt.congr_of_eventuallyEq _ (e.self_of_nhds hv).symm
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx h
  exact (hx h).symm

end Scan

end
end RKPilot.Physical.Finite

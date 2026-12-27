module
public import RKPilot.Finite.PhysicalColumns

/-! Curvature and fixed-step slow derivative in physical units at a stationary equality. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

variable {x : Point} {g : Point → Plane}

theorem at_peak (z0 : system t x = 0) : (slope t x).1 = 0 := congrArg Prod.snd z0

theorem along_step (ht : t ∈ tRange) (h : x ∈ box) (z0 : system t x = 0) :
    stepCurvature (lift x.1.1 x.2.1 t) x.1.2 (step x) =
      gamma x * (x.1.2/e * (slope t x).2) := by
  obtain ⟨g,c⟩ := columns ht h
  let a := x.1.2/e
  have hy := argument_pos h.2.1
  have i := inverse_z hy x.2.2
  let w := fun v : ℝ => (x.1,x.2.1,zStep x.1.2 v)
  have b : w (step x) = x := by unfold w step; rw [i]
  have d' : HasDerivAt w (a • ez) (step x) := by
    have u := (hasDerivAt_const (step x) x.1).prodMk
      ((hasDerivAt_const _ x.2.1).prodMk (z_deriv x.1.2 (step x)))
    exact u.congr_deriv (by ext <;> simp [ez,a])
  have pos : ∀ᶠ r in 𝓝[stepRange] (step x), w r ∈ box := by
    have o : zStep x.1.2 (step x) ∈ Ioo 0 (80*x.1.2) := i.symm ▸ h.2.2.2
    filter_upwards [((z_deriv x.1.2 (step x)).continuousAt.eventually
      (isOpen_Ioo.mem_nhds o)).filter_mono nhdsWithin_le_nhds] with r hr
    exact ⟨h.1,h.2.1,h.2.2.1,hr⟩
  have u := second_within (c.physical ht z0 b d' pos)
  rw [map_smul,c.d_slope] at u
  have eq : (fun r => (physicalPair t (w r)).2) =
      stepSlope (lift x.1.1 x.2.1 t) x.1.2 := by
    ext v
    exact congrArg Prod.snd (physical_at t x.1.1 x.2.1 hy v)
  rw [eq] at u
  have m := u.derivWithin (unique_step (k_valid h.2.1 (Ioo_subset_Ioc_self h.2.2.2)))
  unfold stepCurvature
  rw [m]
  simp only [convertPair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,at_peak z0,mul_zero,zero_add]
  rfl

def slowInterval := Icc (eta yMin) (eta yMax)

theorem slow_range {r : ℝ} (h : r ∈ slowInterval) : 2^19*r ∈ yRange := by
  have a : yMin/2^19 ≤ r := h.1
  have b : r ≤ yMax/2^19 := h.2
  constructor <;> linarith only [a,b]

theorem eta_inv (y : ℝ) : 2^19 * eta y = y := by unfold eta; ring

theorem slow_unique (hy : y ∈ yRange) :
    UniqueDiffWithinAt ℝ slowInterval (eta y) := by
  have d : StrictMono eta := fun _ _ a => div_lt_div_of_pos_right a (by norm_num)
  exact uniqueDiffOn_Icc (d (show yMin < yMax by norm_num [yMin,yMax])) _
    ⟨d.monotone hy.1,d.monotone hy.2⟩

theorem along_slow (ht : t ∈ tRange) (h : x ∈ box) (z0 : system t x = 0) :
    derivWithin (fun r => Φ x.1.1 x.2.1 t r (step x)) slowInterval (eta x.1.2) =
      scale x * (2^19 * (slow t x).1) := by
  obtain ⟨g,c⟩ := columns ht h
  let a := eta x.1.2
  let u := fun r : ℝ => 2^19*r
  let w := fun r => pt x.1.1 x.2.1 (u r) (zStep (u r) (step x))
  have e : u a = x.1.2 := eta_inv _
  have b : w a = x := by
    unfold w pt step
    rw [e,inverse_z (argument_pos h.2.1)]
  let v := (2:ℝ)^19 * step x / Physical.e
  have du : HasDerivAt u (2^19) a := by simpa only [mul_one] using! (hasDerivAt_id' a).const_mul (2^19)
  have dz : HasDerivAt (fun r => zStep (u r) (step x)) v a := (du.mul_const _).div_const _
  have dw : HasDerivAt w ((0,2^19),0,v) a :=
    ((hasDerivAt_const a _).prodMk du).prodMk ((hasDerivAt_const a _).prodMk dz)
  have m : ∀ᶠ r in 𝓝[slowInterval] a, w r ∈ box := by
    have j : (w a).2.2 ∈ Ioo 0 (80*(w a).1.2) := by rw [b]; exact h.2.2.2
    have s : ContinuousAt (fun v => 80*(w v).1.2) a :=
      continuousAt_const.mul dw.continuousAt.fst.snd
    filter_upwards [self_mem_nhdsWithin,
      (continuousAt_const.eventually_lt dz.continuousAt j.1).filter_mono nhdsWithin_le_nhds,
      (dz.continuousAt.eventually_lt s j.2).filter_mono nhdsWithin_le_nhds] with r hr o l
    exact ⟨h.1,slow_range hr,h.2.2.1,o,l⟩
  have r := first_within (c.physical ht z0 b dw m)
  have eq (t' : ℝ) (ht' : w t' ∈ box) :
      Φ x.1.1 x.2.1 t t' (step x) = (physicalPair t (w t')).1 :=
    (congrArg Prod.fst (physical_at t x.1.1 x.2.1 (y := u t') (argument_pos ht'.2.1) (step x))).symm
  have law := r.congr_of_eventuallyEq (f₁ := fun t' => Φ x.1.1 x.2.1 t t' (step x))
    (m.mono eq) (eq a (by rwa [b]))
  rw [law.derivWithin (slow_unique h.2.1),c.evaluate]
  simp [convertPair,at_peak z0]

end Scan

end
end RKPilot.Physical.Finite

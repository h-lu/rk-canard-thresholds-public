module
public import RKPilot.Finite.ScanColumns

/-! The value and the step derivative transform by a lower triangular matrix. Its entries include the derivative of the physical factor. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

variable {x : Point} {g : Point → Plane}

def beta (x : Point) := physicalFactor x.1.2 1 * (2 * step x)
def gamma (x : Point) := scale x * (x.1.2/e)
def convertPair (x : Point) (v : Plane) : Plane :=
  (scale x * v.1, beta x * v.1 + gamma x * v.2)
def physicalPair (t : ℝ) (x : Point) := readings t x.1.2 (step x) (x.2.1,x.1.1)

theorem gamma_pos (h : x ∈ box) : 0 < gamma x :=
  mul_pos (scale_positive h) (div_pos (argument_pos h.2.1) e_pos)

theorem convert_zero {v : Plane} (h : x ∈ box) : convertPair x v = 0 ↔ v = 0 := by
  constructor
  · intro z
    have a : scale x * v.1 = 0 := congrArg Prod.fst z
    have b : beta x * v.1 + gamma x * v.2 = 0 := congrArg Prod.snd z
    have c := (mul_eq_zero.mp a).resolve_left (scale_positive h).ne'
    rw [c,mul_zero,zero_add] at b
    exact Prod.ext c ((mul_eq_zero.mp b).resolve_left (gamma_pos h).ne')
  rintro rfl
  exact Prod.ext (by simp [convertPair]) (by simp [convertPair])

theorem factor_deriv (y k : ℝ) :
    HasDerivAt (physicalFactor y) (physicalFactor y 1 * (2*k)) k := by
  have a : physicalFactor y = fun v => physicalFactor y 1 * v^2 := by
    ext v; unfold physicalFactor normalizedFactor; ring
  have b : HasDerivAt (fun v : ℝ => v^2) (2*k) k := by
    simpa using! (hasDerivAt_id' k).pow 2
  have c := b.const_mul (physicalFactor y 1)
  exact (show HasDerivAt _ _ _ from c).congr_of_eventuallyEq (Eventually.of_forall (congrFun a))

theorem physical_slope (hy : y ∈ yRange) (hk : k ∈ stepRange)
    (c : DifferentiableAt ℝ (normalized q d t y) (zStep y k)) :
    stepSlope (lift q d t) y k =
      physicalFactor y 1 * (2*k) * normalized q d t y (zStep y k) +
        (physicalFactor y k * (y/e))*deriv (normalized q d t y) (zStep y k) := by
  have a := (factor_deriv y k).mul (c.hasDerivAt.comp k (z_deriv y k))
  simp only [Function.comp_apply] at a
  apply step_eq_slope hk
  convert a.congr_of_eventuallyEq (f₁ := displacement (lift q d t) y) ?_ using 1
  · ring
  filter_upwards [lt_mem_nhds hk.1] with v hv
  exact physical_normalization (argument_pos hy) hv

theorem physical_eq (ht : t ∈ tRange) (h : x ∈ box) :
    physicalPair t x = convertPair x (system t x) := by
  have hy := h.2.1
  have hk := k_valid hy (Ioo_subset_Ioc_self h.2.2.2)
  have i := inverse_z (argument_pos hy) x.2.2
  have a := (smooth_z (q := x.1.1) (d := x.2.1) (y := x.1.2) (z := x.2.2) ht h
    ).differentiableAt (by decide)
  have b := physical_slope hy hk (i.symm ▸ a : DifferentiableAt ℝ
    (normalized x.1.1 x.2.1 t x.1.2) (zStep x.1.2 (kStep x.1.2 x.2.2)))
  rw [i] at b
  exact Prod.ext (value_eq _ _ _ (argument_pos hy) h.2.2.2.1) b

theorem stationary_iff (ht : t ∈ tRange) (h : pt q d y z ∈ box) :
    stationary (lift q d t) y (kStep y z) ↔ system t (pt q d y z) = 0 := by
  have m := Model.stationary_iff (here ht h)
  change stationary (lift q d t) y (kStep y z) ↔ physicalPair t (pt q d y z) = 0 at m
  rw [m,physical_eq ht h,convert_zero h]

theorem physical_at (t q d : ℝ) (hy : 0 < y) (k : ℝ) :
    physicalPair t (pt q d y (zStep y k)) = readings t y k (d,q) := by
  change readings t y (kStep y (zStep y k)) (d,q) = _
  rw [inverse_step hy]

end Scan

end
end RKPilot.Physical.Finite

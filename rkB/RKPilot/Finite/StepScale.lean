module
public import RKPilot.Finite.Endpoints
public import RKPilot.Finite.MethodRetune

/-! Conversion between positive physical steps and the increasing normalized step coordinate. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

theorem e_pos : 0 < e := by norm_num [e]

theorem inverse_step (hy : 0 < y) (k : ℝ) : kStep y (zStep y k) = k := by
  unfold kStep zStep e
  field_simp

theorem inverse_z (hy : 0 < y) (z : ℝ) : zStep y (kStep y z) = z := by
  unfold kStep zStep e
  field_simp

theorem z_eq (y k : ℝ) : zStep y k = (y/e)*k := by unfold zStep; ring

theorem z_inc (hy : 0 < y) : StrictMono (zStep y) := by
  intro k l h
  rw [z_eq,z_eq]
  exact mul_lt_mul_of_pos_left h (div_pos hy e_pos)

theorem k_inc (hy : 0 < y) : StrictMono (kStep y) :=
  fun _ _ h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h e_pos) hy

theorem z_deriv (y k : ℝ) : HasDerivAt (zStep y) (y/e) k := by
  rw [funext (z_eq y)]
  simpa only [mul_one] using (hasDerivAt_id' k).const_mul (y/e)

theorem z_top (y : ℝ) : zStep y (5/2) = 80*y := by unfold zStep e; ring

theorem k_valid (hy : y ∈ yRange) (hz : z ∈ Ioc 0 (80*y)) : kStep y z ∈ stepRange := by
  rw [(normalized_domain (k := kStep y z) hy).2,inverse_z (argument_pos hy)]
  exact hz

theorem k_interior (hy : y ∈ yRange) (hz : z ∈ Ioo 0 (80*y)) :
    kStep y z ∈ Ioo 0 (5/2) := by
  have m := argument_pos hy
  exact ⟨(k_valid hy (Ioo_subset_Ioc_self hz)).1,
    (z_inc m).lt_iff_lt.mp (by rw [inverse_z m,z_top]; exact hz.2)⟩

theorem inner_top (hy : y ∈ yRange) : 4 < 80*y := by
  have h : 1/2 ≤ y := hy.1
  linarith

theorem band_step (hy : y ∈ yRange) (hz : z ∈ Icc (1/4) 4) : z ∈ Ioo 0 (80*y) :=
  ⟨lt_of_lt_of_le (by norm_num) hz.1,hz.2.trans_lt (inner_top hy)⟩

theorem core_band (hz : z ∈ Icc (1:ℝ) (5/2)) : z ∈ Icc (1/4) 4 :=
  Icc_subset_Icc (by norm_num) (by norm_num) hz

theorem value_eq (q d t : ℝ) (hy : 0 < y) (hz : 0 < z) :
    displacement (lift q d t) y (kStep y z) =
      physicalFactor y (kStep y z) * normalized q d t y z := by
  have h : 0 < kStep y z := div_pos (mul_pos e_pos hz) hy
  rw [physical_normalization hy h,inverse_z hy]

theorem zero_iff (q d t : ℝ) (hy : y ∈ yRange) :
    k ∈ stepZeros (lift q d t) y (5/2) ↔
      IsStepRoot (normalized q d t y) (80*y) (zStep y k) := by
  have m := (normalized_domain (k := k) hy).2
  exact ⟨fun ⟨h,a⟩ => ⟨m.mp h,(physical_zero_iff (argument_pos hy) h.1).mp a⟩,
    fun ⟨h,a⟩ => ⟨m.mpr h,(physical_zero_iff (argument_pos hy) (m.mpr h).1).mpr a⟩⟩

theorem zeros_at (q d t : ℝ) (hy : y ∈ yRange) :
    kStep y z ∈ stepZeros (lift q d t) y (5/2) ↔
      IsStepRoot (normalized q d t y) (80*y) z := by
  rw [zero_iff q d t hy,inverse_z (argument_pos hy)]

theorem no_zeros (hy : y ∈ yRange)
    (h : ∀ z, ¬ IsStepRoot (normalized q d t y) (80*y) z) :
    stepZeros (lift q d t) y (5/2) = ∅ :=
  eq_empty_of_forall_notMem fun k a => h (zStep y k) ((zero_iff q d t hy).mp a)

theorem one_zero (hy : y ∈ yRange)
    (h : OneQuadratic (normalized q d t y) (80*y) z) :
    stepZeros (lift q d t) y (5/2) = {kStep y z} := by
  ext k
  rw [zero_iff q d t hy,h.2.2.2,mem_singleton_iff]
  have a := argument_pos hy
  exact ⟨fun e => by rw [← inverse_step a k,e],fun e => by rw [e,inverse_z a]⟩

theorem step_eq_slope (hk : k ∈ stepRange) {A : Method} {s : ℝ}
    (d : HasDerivAt (displacement A y) s k) : stepSlope A y k = s :=
  d.hasDerivWithinAt.derivWithin (unique_step hk)

theorem crossing (hy : y ∈ yRange) (hz : IsStepRoot (normalized q d t y) (80*y) z)
    (df : DifferentiableAt ℝ (normalized q d t y) z) :
    stepSlope (lift q d t) y (kStep y z) =
      physicalFactor y (kStep y z) * (deriv (normalized q d t y) z * (y/e)) := by
  have a := argument_pos hy
  have b := k_valid hy hz.1
  have h := df.hasDerivAt
  have v := hz.2
  rw [← inverse_z a z] at v
  have d' : HasDerivAt (normalized q d t y) (deriv (normalized q d t y) z)
      (zStep y (kStep y z)) := by rw [inverse_z a]; exact h
  exact step_eq_slope b (crossing_at_root a b.1 v d').1

end Scan

end
end RKPilot.Physical.Finite

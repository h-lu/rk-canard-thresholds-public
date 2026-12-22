module
public import RKPilot.Finite.PhysicalSigns

/-! Root lists, stationary points and crossing signs in physical units, with no endpoint extension at zero. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

theorem two_zeros (hy : y ∈ yRange)
    (h : TwoSimple (normalized q d t y) (80*y)) : pair (lift q d t) y := by
  obtain ⟨l,r,_,lt,_,u,v,w⟩ := h
  have a := argument_pos hy
  have b := div_pos a e_pos
  have hl := (w l).mpr (Or.inl rfl)
  have hr := (w r).mpr (Or.inr rfl)
  refine ⟨kStep y l,kStep y r,k_inc a lt,?_,?_,?_⟩
  · ext k
    rw [zero_iff q d t hy,w,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro (e|e)
      · exact Or.inl (by rw [← inverse_step a k,e])
      exact Or.inr (by rw [← inverse_step a k,e])
    rintro (rfl|rfl)
    · exact Or.inl (inverse_z a l)
    exact Or.inr (inverse_z a r)
  · rw [crossing hy hl (differentiableAt_of_deriv_ne_zero u.ne')]
    exact mul_pos (physicalFactor_pos a (k_valid hy hl.1).1) (mul_pos u b)
  rw [crossing hy hr (differentiableAt_of_deriv_ne_zero v.ne)]
  exact mul_neg_of_pos_of_neg (physicalFactor_pos a (k_valid hy hr.1).1)
    (mul_neg_of_neg_of_pos v b)

theorem pair_not_stationary {A : Method} (h : pair A y) (s : stationary A y k) : False := by
  obtain ⟨l,r,_,z,a,b⟩ := h
  have f : k ∈ stepZeros A y (5/2) := ⟨s.1,s.2.1⟩
  have d : stepSlope A y k = 0 := s.2.2.derivWithin (unique_step s.1)
  rw [z,mem_insert_iff,mem_singleton_iff] at f
  rcases f with rfl|rfl
  · exact a.ne' d
  exact b.ne d

theorem stationary_zero {A : Method} (s : stationary A y k) : k ∈ stepZeros A y (5/2) :=
  ⟨s.1,s.2.1⟩

theorem quadratic_zero (a : OneQuadratic (normalized q d t y) (80*y) z) :
    system t (pt q d y z) = 0 :=
  Prod.ext ((a.2.2.2 z).mpr rfl).2 a.2.1.deriv

theorem curvature_neg {x : Point} (ht : t ∈ tRange) (h : x ∈ box) (zero : system t x = 0)
    (cur : (slope t x).2 < 0) :
    stepCurvature (lift x.1.1 x.2.1 t) x.1.2 (step x) < 0 := by
  rw [along_step ht h zero]
  exact mul_neg_of_pos_of_neg (gamma_pos h)
    (mul_neg_of_pos_of_neg (div_pos (argument_pos h.2.1) e_pos) cur)

theorem signed_contact (ht : t ∈ tRange) (h : pt q d y z ∈ box)
    (zero : system t (pt q d y z) = 0) (cur : (slope t (pt q d y z)).2 < 0)
    (s : (slow t (pt q d y z)).1 < 0)
    (a : Planar.det (chain t (pt q d y z)) (gain t (pt q d y z)) ≠ 0) :
    signed q d t y (kStep y z) := by
  refine ⟨(stationary_iff ht h).mpr zero,curvature_neg ht h zero cur,?_,?_⟩
  · exact (along_slow ht h zero).trans_lt (mul_neg_of_pos_of_neg (scale_positive h)
      (mul_neg_of_pos_of_neg (by norm_num) s))
  show jac q d t y (kStep y z) ≠ 0
  exact (jacobian ht h zero).trans_ne (mul_ne_zero (mul_pos (scale_positive h) (gamma_pos h)).ne' a)

end Scan

end
end RKPilot.Physical.Finite

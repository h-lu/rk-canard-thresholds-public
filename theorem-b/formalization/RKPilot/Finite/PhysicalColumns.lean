module
public import RKPilot.Finite.PhysicalScale

/-! Transport of first derivatives of the two equations at any stationary zero, including derivatives at parameter faces. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

variable {x : Point} {g : Point → Plane}

theorem beta_smooth (h : x ∈ box) : ContDiffAt ℝ 2 beta x := by
  have b : ContDiff ℝ 2 (fun x : Point => physicalFactor x.1.2 1) := by
    unfold physicalFactor normalizedFactor eta
    fun_prop
  exact b.contDiffAt.mul (contDiffAt_const.mul (step_smooth h))

theorem gamma_smooth (h : x ∈ box) : ContDiffAt ℝ 2 gamma x :=
  (scale_smooth h).mul ((contDiffAt_snd.comp _ contDiffAt_fst).div_const e)

theorem first_within {f : ℝ → Plane} {v : Plane} {u : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt f v s u) : HasDerivWithinAt (fun x => (f x).1) v.1 s u :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u h

theorem second_within {f : ℝ → Plane} {v : Plane} {u : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt f v s u) : HasDerivWithinAt (fun x => (f x).2) v.2 s u :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u h

theorem Columns.physical (h : Columns t x g) (ht : t ∈ tRange) (z : system t x = 0)
    {a : ℝ} {s : Set ℝ} {i : ℝ → Point} {v : Point} (e : i a = x) (d : HasDerivAt i v a)
    (b : ∀ᶠ r in 𝓝[s] a, i r ∈ box) :
    HasDerivWithinAt (fun r => physicalPair t (i r)) (convertPair x (fderiv ℝ g x v)) s a := by
  subst x
  have law := h.along rfl d b
  have c {f : Point → ℝ} (a' : ContDiffAt ℝ 2 f (i a)) :=
    ((a'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt a d).hasDerivWithinAt (s := s)
  have p := first_within law
  have q := second_within law
  have f := ((c (scale_smooth h.valid)).mul p).prodMk
    (((c (beta_smooth h.valid)).mul p).add ((c (gamma_smooth h.valid)).mul q))
  simp only [z,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add] at f
  apply f.congr_of_eventuallyEq _ (physical_eq ht h.valid)
  filter_upwards [b] with r hr
  exact physical_eq ht hr

theorem Columns.control_d (h : Columns t x g) (ht : t ∈ tRange) (z0 : system t x = 0) :
    HasDerivWithinAt (fun d => readings t x.1.2 (step x) (d,x.1.1))
      (convertPair x (chain t x)) dRange x.2.1 := by
  rw [← h.d_chain]
  have a : HasDerivAt (fun d => (x.1,d,x.2.2)) ed x.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  apply h.physical ht z0 rfl a
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ⟨h.valid.1,h.valid.2.1,hu,h.valid.2.2.2⟩

theorem Columns.control_q (h : Columns t x g) (ht : t ∈ tRange) (z0 : system t x = 0) :
    HasDerivWithinAt (fun q => readings t x.1.2 (step x) (x.2.1,q))
      (convertPair x (gain t x)) qRange x.1.1 := by
  rw [← h.d_gain]
  have a : HasDerivAt (fun q => ((q,x.1.2),x.2)) eq₁ x.1.1 :=
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  apply h.physical ht z0 rfl a
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ⟨hu,h.valid.2⟩

def jac (q d t y k : ℝ) :=
  let u := fun d q => displacement (lift q d t) y k
  let v := fun d q => stepSlope (lift q d t) y k
  derivWithin (u · q) dRange d * derivWithin (v d) qRange q -
    derivWithin (u d) qRange q * derivWithin (v · q) dRange d

theorem jacobian (ht : t ∈ tRange) (h : x ∈ box) (z0 : system t x = 0) :
    jac x.1.1 x.2.1 t x.1.2 (step x) =
      scale x * gamma x * Planar.det (chain t x) (gain t x) := by
  obtain ⟨_,c⟩ := columns ht h
  have a := c.control_d ht z0
  have b := c.control_q ht z0
  have i := unique_chain h.2.2.1
  have j := unique_gain h.1
  have eq : jac x.1.1 x.2.1 t x.1.2 (step x) =
      Planar.det (convertPair x (chain t x)) (convertPair x (gain t x)) := by
    unfold Planar.det
    rw [← (first_within a).derivWithin i,← (second_within a).derivWithin i,
      ← (first_within b).derivWithin j,← (second_within b).derivWithin j]
    rfl
  rw [eq]
  unfold Planar.det convertPair
  ring

end Scan

end
end RKPilot.Physical.Finite

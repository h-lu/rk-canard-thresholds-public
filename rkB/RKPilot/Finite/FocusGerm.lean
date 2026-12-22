module
public import RKPilot.Finite.FocusRegion
public import RKPilot.Finite.MotionJet
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Two-jet readback for a smooth representative near each face of the physical box. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

open Scan Motion
open scoped Matrix.Norms.Elementwise
variable {q d t y z : ℝ} {x v : Point} {f : Point → ℝ}

set_option maxHeartbeats 1500000 in
theorem main_smooth (t : ℝ) (a : 0 < x.1.2) : ContDiffAt ℝ 2 (main t) x := by
  unfold main principal expansion
  fun_prop (disch := positivity)

theorem gradient (c : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (bundle f) x :=
  (c.of_le (by decide)).prodMk ((c.fderiv_right (by decide)).clm_apply contDiffAt_const)

theorem read_column (c : ContDiffAt ℝ 2 f x) (v : Point) :
    fderiv ℝ (bundle f) x v = (lin f x v, fderiv ℝ (fderiv ℝ f) x v ez) := by
  have b := c.fderiv_right (m := 1) (by decide)
  have a := (c.differentiableAt (by decide)).hasFDerivAt.prodMk
    ((b.differentiableAt (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const ez x))
  unfold bundle
  rw [a.fderiv]
  simp [lin]

theorem polarization (c : ContDiffAt ℝ 2 f x) (v : Point) :
    2*(fderiv ℝ (bundle f) x v).2 = quad f x (v+ez) - quad f x v - quad f x ez := by
  rw [read_column c]
  have e := (c.isSymmSndFDerivAt (by simp)).eq ez v
  simp only [quad,map_add,add_apply,e]
  ring

theorem true_columns (b : x ∈ Scan.box) (c : ContDiffAt ℝ 2 f x)
    (h : represents (Scan.F t) f x) : Columns t x (bundle f) := by
  refine ⟨b,gradient c,?_⟩
  unfold represents at *
  filter_upwards [c.eventually (by decide),eventually_eventually_nhds.mpr h] with v cv ev
  exact fun a => bundle_eq a cv ev

theorem column_sub {g : Point → ℝ} (c : ContDiffAt ℝ 2 f x) (d : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (bundle (f-g)) x = fderiv ℝ (bundle f) x - fderiv ℝ (bundle g) x := by
  have j : bundle (f-g) =ᶠ[𝓝 x] bundle f - bundle g := by
    filter_upwards [c.eventually (by decide),d.eventually (by decide)] with t a b
    refine Prod.ext rfl ?_
    exact congrArg (fun l : Point →L[ℝ] ℝ => l ez)
      (fderiv_sub (a.differentiableAt (by decide)) (b.differentiableAt (by decide)))
  rw [j.fderiv_eq]
  exact fderiv_sub ((gradient c).differentiableAt (by decide))
    ((gradient d).differentiableAt (by decide))

theorem main_step (t : ℝ) (a : 0 < x.1.2) :
    fderiv ℝ (main t) x ez = 4*x.1.1-2*x.2.2+dz x.1.1 x.2.1 t x.1.2 x.2.2 := by
  have c := main_smooth t a
  have b : HasDerivAt (fun z : ℝ => (x.1,x.2.1,z)) ez x.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have k := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x.2.2 b
  exact k.unique (step_partial x.1.1 x.2.1 t x.1.2 x.2.2)

theorem main_column {i : ℝ → Point} {r m n : ℝ} (a : 0 < (i r).1.2)
    (v : Point) (b : HasDerivAt i v r)
    (u : HasDerivAt (fun w => main t (i w)) m r)
    (l : HasDerivAt (fun w => 4*(i w).1.1-2*(i w).2.2+
      dz (i w).1.1 (i w).2.1 t (i w).1.2 (i w).2.2) n r) :
    fderiv ℝ (bundle (main t)) (i r) v = (m,n) := by
  have c := gradient (main_smooth t a)
  have k := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r b
  apply k.unique
  refine (u.prodMk l).congr_of_eventuallyEq ?_
  filter_upwards [b.continuousAt.fst.snd.eventually (lt_mem_nhds a)] with z hz
  exact Prod.ext rfl (main_step t (x := i z) hz)

theorem main_q (t : ℝ) (a : 0 < x.1.2) :
    fderiv ℝ (bundle (main t)) x eq₁ = (4*x.2.2+dq x.1.2 x.2.2,4+dzq x.1.2) := by
  have b : HasDerivAt (fun q : ℝ => ((q,x.1.2),x.2)) eq₁ x.1.1 :=
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  exact main_column (t := t) a eq₁ b
    (gain_partial x.1.1 x.2.1 t x.1.2 x.2.2) (step_gain x.1.1 x.2.1 t x.1.2 x.2.2)

theorem main_d (t : ℝ) (a : 0 < x.1.2) :
    fderiv ℝ (bundle (main t)) x ed = (-3+dd t x.1.2 x.2.2,dzd t x.1.2) := by
  have b : HasDerivAt (fun d : ℝ => (x.1,d,x.2.2)) ed x.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact main_column (t := t) a ed b
    (chain_partial x.1.1 x.2.1 t x.1.2 x.2.2) (step_chain x.1.1 x.2.1 t x.1.2 x.2.2)

theorem main_z (t : ℝ) (a : 0 < x.1.2) :
    fderiv ℝ (bundle (main t)) x ez =
    (4*x.1.1-2*x.2.2+dz x.1.1 x.2.1 t x.1.2 x.2.2,-2+dzz t x.1.2 x.2.2) := by
  have b : HasDerivAt (fun z : ℝ => (x.1,x.2.1,z)) ez x.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  exact main_column (t := t) a ez b
    (step_partial x.1.1 x.2.1 t x.1.2 x.2.2) (step_step x.1.1 x.2.1 t x.1.2 x.2.2)

theorem main_y (t : ℝ) (a : 0 < x.1.2) :
    (fderiv ℝ (bundle (main t)) x ey).1 = log_y x.1.1 x.2.1 t x.1.2 x.2.2/x.1.2 := by
  rw [read_column (main_smooth t a)]
  have b : HasDerivAt (fun y : ℝ => ((x.1.1,y),x.2)) ey x.1.2 :=
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
  have k := ((main_smooth t a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x.1.2 b
  exact k.unique (slow_partial x.1.1 x.2.1 t x.2.2 a)

end Focus

end Inner

end
end RKPilot.Physical.Finite

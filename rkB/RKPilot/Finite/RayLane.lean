module
public import RKPilot.Finite.FocusRead
public import RKPilot.Finite.FocusPositive

/-! Physical straight lines in normalized variables, extended to valid setups without changing their germ. -/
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

open Motion Scan
attribute [local irreducible] Data.trial surface
open scoped Matrix.Norms.Elementwise

structure Ray (t : ℝ) (x v : Point) : Prop extends Line t x v where
  inside : x ∈ bulk

namespace Ray
variable {x v : Point} {t : ℝ} {w : Wing} (l : Ray t x v)

def point (x v : Point) (r : ℝ) := x+r • v
def keep (x v : Point) (r : ℝ) : Point := by
  classical
  exact if point x v r ∈ Scan.box then point x v r else x

def duration (x v : Point) (r : ℝ) := Scan.step (point x v r)
def P (t : ℝ) (x v : Point) (r : ℝ) :=
  let a := point x v r
  offer a.1.1 a.2.1 t a.1.2 (duration x v r)
def S (t : ℝ) (x v : Point) (w : Wing) : Motion.Surface := fun r =>
  let a := point x v r.1
  surface w a.1.1 a.2.1 t a.1.2 (duration x v r.1) r.2

@[simp] theorem point_zero (x v : Point) : point x v 0 = x := by simp [point]
@[simp] theorem keep_zero (x v : Point) : keep x v 0 = x := by simp [keep]
@[simp] theorem duration_zero (x v : Point) : duration x v 0 = step x := by simp [duration]
@[simp] theorem P_zero (t : ℝ) (x v : Point) :
    P t x v 0 = offer x.1.1 x.2.1 t x.1.2 (step x) := by simp [P]
@[simp] theorem S_zero (t : ℝ) (x v : Point) (w : Wing) (D : ℝ) :
    S t x v w (Motion.base D) = surface w x.1.1 x.2.1 t x.1.2 (step x) D := by simp [S,Motion.base]

theorem common (t : ℝ) (x v : Point) :
    Road.trace (S t x v .repelling) =ᶠ[𝓝 0] Road.trace (S t x v .attracting) :=
  Eventually.of_forall fun _ => contact ..

include l

theorem near : keep x v =ᶠ[𝓝 0] point x v := by
  have c : ContinuousAt (point x v) 0 := by unfold point; fun_prop
  have j : Scan.box ∈ 𝓝 (point x v 0) := by rw [point_zero]; exact bulk_open l.inside
  filter_upwards [c.eventually j] with r hr
  exact ite_eq_left hr

theorem box (r : ℝ) : keep x v r ∈ Scan.box := by
  unfold keep
  split
  · assumption
  exact bulk_box l.inside

theorem model : Model (Physical.lift x.1.1 x.2.1 t) x.1.2 (step x) :=
  here l.valid.moment_mem (bulk_box l.inside)
theorem positive : 0 < x.1.2 := argument_pos l.valid.arg
theorem band_k : step x ∈ Icc (1/160) (1/4) := by
  refine ⟨?_,small_step l.valid.arg l.band.2⟩
  rw [step,kStep,le_div_iff₀ l.positive]
  unfold e
  linarith only [l.band.1,show x.1.2 ≤ 10201/10000 from l.valid.arg.2]
theorem legal : step x ∈ Icc 0 (5/2) := Ioc_subset_Icc_self l.model.step

omit l in
theorem point_smooth (x v : Point) : ContDiffAt ℝ 2 (point x v) 0 := by unfold point; fun_prop

theorem stay_smooth : ContDiffAt ℝ 2 (keep x v) 0 :=
  (point_smooth x v).congr_of_eventuallyEq l.near

theorem k_smooth : ContDiffAt ℝ 2 (duration x v) 0 := by
  have j : ContDiffAt ℝ 2 step (point x v 0) := by rw [point_zero]; exact step_smooth (bulk_box l.inside)
  exact j.comp 0 (point_smooth x v)

theorem trial_smooth (w : Wing) (D : ℝ) : ContDiffAt ℝ 2 (S t x v w) (Motion.base D) := by
  have c := (point_smooth x v).comp (Motion.base D) (contDiffAt_fst (𝕜 := ℝ) (n := 2))
  have g := (real_smooth w t c.fst.fst c.snd.fst c.fst.snd
    (l.k_smooth.comp (Motion.base D) (contDiffAt_fst (𝕜 := ℝ) (n := 2))) contDiffAt_snd
    (show 0 < (point x v 0).1.2 from by simpa using l.positive)).1
  exact g

theorem P_smooth : ContDiffAt ℝ 2 (P t x v) 0 := by
  have c := (point_smooth x v)
  exact (real_smooth .repelling t c.fst.fst c.snd.fst c.fst.snd l.k_smooth
    (contDiffAt_const (c := 0)) (by simpa using l.positive)).2

def lane (l : Ray t x v) : Lane where
  site r := place t (keep x v r)
  model r := here l.valid.moment_mem (l.box r)
  smooth := by
    have c : ContDiffAt ℝ 2 (place t) (keep x v 0) :=
      place_smooth t (l.box 0)
    exact c.comp 0 l.stay_smooth

theorem chosen : l.lane.chosen =ᶠ[𝓝 0] fun r =>
    cp*Lh (Physical.lift (point x v r).1.1 (point x v r).2.1 t) (point x v r).1.2 (duration x v r) := by
  filter_upwards [l.near] with r hr
  simp only [Lane.chosen,lane,place,position,hr,duration]
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite

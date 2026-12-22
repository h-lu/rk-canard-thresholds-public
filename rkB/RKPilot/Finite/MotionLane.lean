module
public import RKPilot.Finite.MotionTerminal
public import RKPilot.Finite.FlowRegular

/-! A variable physical model and a common representative of the two-section difference in the scaled attack coordinate. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

structure Lane where
  site : ℝ → TestPoint
  model : ∀ t, Model (site t).1 (site t).2.1 (site t).2.2
  smooth : ContDiffAt ℝ 2 site 0

namespace Lane
variable (l : Lane)

def chosen (t : ℝ) := cp*Lh (l.site t).1 (l.site t).2.1 (l.site t).2.2
abbrev seed : Plane := (0,l.chosen 0)
def data (a : Plane) : Circle.Params :=
  ((l.site a.1).1,eta (l.site a.1).2.1,a.2,(l.site a.1).2.2)
def gap (p : ℝ → ℝ) (t : ℝ) := (l.model t).split (p t)

theorem smooth_root : ContDiffAt ℝ 2 l.chosen 0 := by
  obtain ⟨g,_,d,e⟩ := (l.model 0).smooth_root
  refine (contDiffAt_const (c := cp) |>.mul (d.comp (f := l.site) 0 l.smooth)).congr_of_eventuallyEq ?_
  filter_upwards [l.smooth.continuousAt.eventually e] with t h
  exact congrArg (cp * ·) (h (l.model t)).symm

theorem room (t : ℝ) : l.chosen t ∈ interior pBox := by
  rw [pBox,interior_Icc]
  have h := (l.model t).arg
  have a := capture_map h (left_mem_Icc.mpr (window_order h))
  have b := capture_map h (right_mem_Icc.mpr (window_order h))
  have i := (l.model t).interior
  exact ⟨a.1.trans_lt (mul_lt_mul_of_pos_left i.1 scale_pos),
    (mul_lt_mul_of_pos_left i.2 scale_pos).trans_le b.2⟩

theorem data_smooth (p : ℝ) : ContDiffAt ℝ 2 l.data (0,p) := by
  have a := l.smooth.comp ((0:ℝ),p) (contDiffAt_fst (F := ℝ))
  have b : ContDiff ℝ 2 eta := by unfold eta; fun_prop
  exact a.fst.prodMk ((b.contDiffAt.comp _ a.snd.fst).prodMk (contDiffAt_snd.prodMk a.snd.snd))

structure Germ (l : Lane) (g : Plane → ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 g l.seed
  agrees : ∀ᶠ a in 𝓝 l.seed, g a = (l.model a.1).split a.2

theorem local_gap : ∃ g, l.Germ g := by
  have b := interior_subset (l.room 0)
  obtain ⟨f,c,e⟩ := ((l.model 0).setup .repelling).terminal_germ b
  obtain ⟨g,d,u⟩ := ((l.model 0).setup .attracting).terminal_germ b
  have h := l.data_smooth (l.chosen 0)
  refine ⟨fun a => f (l.data a)-g (l.data a),(c.comp (f := l.data) l.seed h).sub (d.comp (f := l.data) l.seed h),?_⟩
  have m : ∀ᶠ a in 𝓝 l.seed, a.2 ∈ pBox :=
    continuous_snd.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (l.room 0))
  filter_upwards [m,h.continuousAt.eventually e,h.continuousAt.eventually u] with a ha ef eg
  exact congrArg₂ (· - ·) (ef _ _ (((l.model a.1).setup .repelling).models ha))
    (eg _ _ (((l.model a.1).setup .attracting).models ha))

variable {l} {g : Plane → ℝ} (a : l.Germ g)
include a

theorem Germ.divisor : 1/10^8 ≤ |lin g l.seed (0,1)| := by
  let h := fun p : ℝ => ((0:ℝ),p)
  have d : HasDerivAt h (0,1) (l.chosen 0) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have v := (a.smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ d
  have b : deriv (g ∘ h) (l.chosen 0) ≤ -(1/10)*eta (l.site 0).2.1 := by
    apply slope_upper v.differentiableAt
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp (l.room 0)),
      (d.continuousAt.eventually a.agrees).filter_mono nhdsWithin_le_nhds] with p hp i eq
    change g (h p) - g l.seed ≤ _
    rw [eq,a.agrees.self_of_nhds]
    exact (l.model 0).compare (interior_subset (l.room 0)) i hp
  rw [v.deriv] at b
  unfold lin
  linarith only [b,(slow_mem (l.model 0).arg).1,neg_abs_le (fderiv ℝ g l.seed (0,1))]

theorem Germ.jet {p : ℝ → ℝ} {b c : ℝ} (e : Jet p (l.chosen 0) b c) :
    Jet (l.gap p) (g l.seed) (lin g l.seed (1,b))
      (quad g l.seed (1,b) + lin g l.seed (0,c)) := by
  have j : Jet (fun t : ℝ => t) 0 1 0 := by simpa using Jet.line (0:ℝ) 1
  have h := j.pair e
  apply (h.push a.smooth).congr
  filter_upwards [h.first.continuousAt.eventually (show ∀ᶠ u in 𝓝 ((0:ℝ),p 0),
    g u = (l.model u.1).split u.2 by rw [e.value]; exact a.agrees)] with t ht
  exact ht.symm

theorem Germ.selected : Jet (fun _ => (0:ℝ)) (g l.seed)
    (lin g l.seed (1,deriv l.chosen 0))
    (quad g l.seed (1,deriv l.chosen 0)+lin g l.seed (0,deriv (deriv l.chosen) 0)) :=
  (a.jet (Jet.of_smooth l.smooth_root)).congr
    (Eventually.of_forall fun t => (l.model t).selected_zero.symm)

omit a in
theorem lin_delta (g : Plane → ℝ) (s : Plane) (x u v : ℝ) :
    lin g s (x,u)-lin g s (x,v) = (u-v)*lin g s (0,1) := by
  unfold lin
  rw [← map_sub,show ((x,u):Plane)-(x,v) = (u-v) • ((0,1):Plane) by ext <;> simp,
    map_smul, smul_eq_mul]

omit a in
theorem div_estimate {c d x : ℝ} (h : 1/10^8 ≤ |c|) (e : d = (x:ℝ)*c) :
    |x| ≤ 10^8*|d| := by
  rw [e,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg x)]

theorem Germ.estimate_first {p : ℝ → ℝ} {b c : ℝ} (e : Jet p (l.chosen 0) b c) :
    |deriv l.chosen 0-b| ≤ 10^8*|deriv (l.gap p) 0| := by
  rw [← abs_neg (deriv _ 0)]
  apply div_estimate a.divisor
  rw [(a.jet e).first.deriv,← lin_delta g l.seed 1,
    (a.selected.unique (Jet.const _)).2.1,zero_sub]

theorem Germ.estimate_second {p : ℝ → ℝ} {c : ℝ}
    (e : Jet p (l.chosen 0) (deriv l.chosen 0) c) :
    |deriv (deriv l.chosen) 0-c| ≤ 10^8*|deriv (deriv (l.gap p)) 0| := by
  rw [← abs_neg (deriv _ 0)]
  apply div_estimate a.divisor
  rw [(a.jet e).second.deriv,← lin_delta g l.seed 0]
  linarith only [(a.selected.unique (Jet.const _)).2.2]

end Lane

end Motion

end
end RKPilot.Physical.Finite

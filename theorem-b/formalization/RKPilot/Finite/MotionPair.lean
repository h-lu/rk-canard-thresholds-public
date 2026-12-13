module
public import RKPilot.Finite.MotionLane

/-! Subtract two local trial surfaces with equal section values and transfer jets to the simple matched attack. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

namespace Lane

open Road
variable {l : Lane} {p : ℝ → ℝ} {S : Wing → Surface}

structure Path (p : ℝ → ℝ) : Prop where
  inside : ∀ t, p t ∈ pBox
  smooth : ContDiffAt ℝ 2 p 0

def road (l : Lane) (h : Path p) (w : Wing) : Road w where
  setup t := (l.model t).setup w
  p := p
  valid := h.inside
  wing _ := rfl
  smooth := by
    have b : ContDiff ℝ 2 eta := by unfold eta; fun_prop
    exact l.smooth.fst.prodMk ((b.contDiffAt.comp _ l.smooth.snd.fst).prodMk
      (h.smooth.prodMk l.smooth.snd.snd))

structure Match (l : Lane) (h : Path p) (S : Wing → Surface) : Prop where
  profile : ∀ w, (l.road h w).Profile (S w)
  common : trace (S .repelling) =ᶠ[𝓝 0] trace (S .attracting)

namespace Match
variable {h : Path p} (m : l.Match h S)
include m

theorem error_smooth (w : Wing) :
    ContDiffAt ℝ 2 ((l.road h w).difference (S w)) 0 :=
  (l.road h w).boundary_smooth.sub
    (trace_jets ((m.profile w).smooth 0 zero_core)).smooth

theorem gap_jet :
    let q w := (l.road h w).difference (S w)
    Jet (l.gap p) (q .repelling 0 - q .attracting 0)
      (deriv (q .repelling) 0-deriv (q .attracting) 0)
      (deriv (deriv (q .repelling)) 0-deriv (deriv (q .attracting)) 0) := by
  apply ((Jet.of_smooth (m.error_smooth .repelling)).sub
    (Jet.of_smooth (m.error_smooth .attracting))).congr
  filter_upwards [m.common] with t ht
  simp only [difference,ht,sub_sub_sub_cancel_right]
  rfl

theorem first {b c : ℝ} (e : Jet p (l.chosen 0) b c)
    (d : ∀ w, (l.road h w).Tangent (S w) fineTol) :
    |deriv l.chosen 0-b| ≤ 2/10^110 := by
  obtain ⟨_,a⟩ := l.local_gap
  refine (a.estimate_first e).trans ?_
  rw [m.gap_jet.first.deriv]
  have i (w : Wing) := (m.profile w).transfer_first le_rfl (d w)
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (i _) (i _)))
    (by positivity)).trans (by norm_num [fineTol,scale])

theorem second {c : ℝ} (e : Jet p (l.chosen 0) (deriv l.chosen 0) c)
    (d : ∀ w, (l.road h w).Tangent (S w) coarseTol)
    (v : ∀ w, (l.road h w).Curvature (S w)) :
    |deriv (deriv l.chosen) 0-c| ≤ 2/10^36 := by
  obtain ⟨_,a⟩ := l.local_gap
  refine (a.estimate_second e).trans ?_
  rw [m.gap_jet.second.deriv]
  have i (w : Wing) := (m.profile w).transfer_second (d w) (v w)
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (i _) (i _)))
    (by positivity)).trans (by norm_num [bendTol,scale])

end Match

end Lane

end Motion

end
end RKPilot.Physical.Finite

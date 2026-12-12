module
public import RKPilot.Finite.MotionCompress

/-! Extrema of the inlet derivatives over a single fundamental period. Both extrema may be taken at a projected source. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

theorem base_cont : Continuous base := by unfold base; fun_prop

theorem compact_size {c : ℝ} (h : 1 ≤ c) : IsCompact {u | size c u ≤ 1} := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (fullTurn ×ˢ fullTurn)).of_isClosed_subset ?_ ?_
  · exact isClosed_le (by unfold size; fun_prop) continuous_const
  intro u hu
  have v := (norm_le h u).trans hu
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at v
  exact v

theorem quad_cont {Z : Surface} {u : Plane} (h : ContDiffAt ℝ 2 Z (base x)) :
    ContinuousAt (fun a : ℝ × Plane => quad Z (base a.1) a.2) (x,u) := by
  have c := (h.fderiv_right (m := 1) (by decide)).continuousAt_fderiv one_ne_zero
  have e : ContinuousAt (fun a : ℝ × Plane => base a.1) (x,u) :=
    (base_cont.comp continuous_fst).continuousAt
  exact ((c.comp (f := fun a : ℝ × Plane => base a.1) e).clm_apply
    continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt

namespace Road
variable (r : Road w)

theorem wrap_period (x : ℝ) : r.wrap (x+2) = r.wrap x+2 :=
  (r.start.proj_period (r.p 0) (r.start.inlet_spec (r.valid 0)).toAdmissible x).1

theorem phases (x : ℝ) (u : Plane) :
    lin r.incident (base (phase x)) u = lin r.incident (base x) u ∧
    quad r.incident (base (phase x)) u = quad r.incident (base x) u := by
  have h : (fun t : ℝ => r.incident (base (phase x)+t • u)) =ᶠ[𝓝 0]
      (fun t : ℝ => r.incident (base x+t • u)) := by
    apply Eventually.of_forall
    intro t
    simp only [incident,base,Prod.fst_add,Prod.snd_add,plane_fst,plane_snd,zero_add]
    have p := ((r.setup (t*u.1)).inlet_spec (r.valid (t*u.1))).per
    have a := periodic_phase p (x+t*u.2+(phase x-x))
    rw [phase_move,periodic_phase p,show x+t*u.2+(phase x-x) = phase x+t*u.2 by ring] at a
    exact a.symm
  exact ((Jet.along (r.inlet (phase x)) u).unique ((Jet.along (r.inlet x) u).congr h)).2

theorem pre (y : ℝ) : ∃ x ∈ fullTurn, phase (r.wrap x) = phase y := by
  obtain ⟨a,e⟩ := (r.start.proj_bijective (r.valid 0)
    (r.start.inlet_spec (r.valid 0)).toAdmissible).surjective y
  have v : Function.Periodic (fun t => phase (r.wrap t)) 2 :=
    fun t => by dsimp only; rw [r.wrap_period,phase_two]
  exact ⟨phase a,Ico_subset_Icc_self (phase_in _),(periodic_phase v a).trans (congrArg phase e)⟩

theorem param_max :
    ∃ x ∈ fullTurn, ∀ z, |param r.incident z| ≤ |param r.incident (r.wrap x)| := by
  have c : ContinuousOn (fun t => |param r.incident t|) fullTurn := by
    intro t _
    have i := (r.inlet t).continuousAt_fderiv (by decide)
    exact ((i.comp (f := base) base_cont.continuousAt).clm_apply continuousAt_const).abs.continuousWithinAt
  obtain ⟨y,_,h⟩ := isCompact_Icc.exists_isMaxOn
    (show fullTurn.Nonempty from ⟨0,by constructor <;> norm_num⟩) c
  obtain ⟨x,hx,d⟩ := r.pre y
  refine ⟨x,hx,fun z => ?_⟩
  unfold param
  rw [← (r.phases z horizontal).1,← (r.phases (r.wrap x) horizontal).1,d,(r.phases y horizontal).1]
  exact h (Ico_subset_Icc_self (phase_in z))

theorem second_max {c : ℝ} (hc : 1 ≤ c) :
    ∃ x ∈ fullTurn, ∃ u, size c u ≤ 1 ∧
      ∀ z, Second r.incident z c |quad r.incident (base (r.wrap x)) u| := by
  have v : ContinuousOn (fun a : ℝ × Plane => |quad r.incident (base a.1) a.2|)
      (fullTurn ×ˢ {u | size c u ≤ 1}) :=
    fun a _ => (quad_cont (r.inlet a.1)).abs.continuousWithinAt
  have ne : (fullTurn ×ˢ {u | size c u ≤ 1}).Nonempty :=
    ⟨(0,0),⟨by constructor <;> norm_num,by simp [size]⟩⟩
  obtain ⟨⟨y,u⟩,⟨_,hu⟩,g⟩ := (isCompact_Icc.prod (compact_size hc)).exists_isMaxOn ne v
  obtain ⟨x,hx,d⟩ := r.pre y
  refine ⟨x,hx,u,hu,fun z => second_from_unit (by linarith) (fun p hp => ?_)⟩
  rw [← (r.phases z p).2,← (r.phases (r.wrap x) u).2,d,(r.phases y u).2]
  exact g (show (phase z,p) ∈ fullTurn ×ˢ {u | size c u ≤ 1} from
    ⟨Ico_subset_Icc_self (phase_in z),hp⟩)

end Road

end Motion

end
end RKPilot.Physical.Finite

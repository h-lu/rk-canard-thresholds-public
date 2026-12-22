module
public import RKPilot.Finite.FlowContinuation
public import RKPilot.Finite.FlowBracket

/-! Construct true first passage for any overlap source and identify every witness of the frozen predicate. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {w : Wing} {η p x ξ z V : ℝ}

def physicalV (η p U z : ℝ) := (prey U + η*z) / chartAttack η p
def flowHeight (w : Wing) (η p : ℝ) := physicalV η p u (finalExcess w η p)
def progress (w : Wing) (η x z : ℝ) := η * response (sourceU w x) * z / width

theorem progress_pos (he : η ∈ slowBox) (hu : 0 < sourceU w x) (hz : z ∈ lastBand) :
    0 < progress w η x z := div_pos (mul_pos
      (mul_pos (slow_pos he) (div_pos hu (add_pos (by norm_num [b]) hu)))
      (last_height hz)) (by norm_num [width])

theorem rate_identity (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hu : 0 < sourceU w x) (hz : z ∈ lastBand) :
    let dx := progress w η x z
    let du := -(w.sign*width) * dx
    let dz := rawRate w η p x z * dx
    (du,(2*(u-sourceU w x)*du + η*dz) / chartAttack η p) =
      w.sign • field η (chartAttack η p) (sourceU w x,physicalV η p (sourceU w x) z) := by
  have ha := a_pos he hp
  have ep := slow_pos he
  have zp := last_height hz
  have wp : 0 < width := by norm_num [width]
  have hh : w.sign * (u-sourceU w x) = -distU x := by
    rw [source_eq,sub_add_cancel_left,mul_neg,← mul_assoc,sign_sq,one_mul]
  have ht := tilt_eq w η p x hu
  simp only [field,physicalV,progress,Prod.smul_mk,smul_eq_mul,rawRate,rawNumer]
  congr 1
  · field_simp
    ring
  · field_simp
    linear_combination (norm := ring) (prey (sourceU w x) + η * z) * ht -
      2 * response (sourceU w x) * z * hh

theorem physical_arc (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : overlap ξ) :
    ∃ T > (0:ℝ), ∃ γ,
      flight (fun X => w.sign • field η (chartAttack η p) X) T γ ∧
      γ 0 = physicalPoint w η (chartAttack η p) (ξ,flowGraph w η p ξ) ∧
      γ T = (u,flowHeight w η p) ∧
      (∀ τ ∈ Icc 0 T, 0 < (γ τ).1) ∧
      ∀ τ ∈ Ico 0 T, 0 < w.sign*((γ τ).1-u) := by
  obtain ⟨v,hv,mv,av,bv,up⟩ := full_spatial w he hp hx
  have ha := a_pos he hp
  have c : ContinuousOn (fun t => progress w η t (v t)) (Icc ξ 0) := by
    have hr : ContinuousOn (fun t => response (sourceU w t)) (Icc ξ 0) :=
      (cont_source w).continuousOn.div (continuousOn_const.add (cont_source w).continuousOn)
        fun t ht => (add_pos (show 0 < b by norm_num [b]) (up t ht)).ne'
    exact ((continuousOn_const.mul hr).mul hv.cont).div_const _
  have neg : ξ < 0 := by linarith [hx.2]
  obtain ⟨T,ht,g,g0,gT,gm,gl,gd⟩ := time_change neg c
    (fun t h => progress_pos he (up t h) (mv h))
  let γ := fun t => (sourceU w (g t),physicalV η p (sourceU w (g t)) (v (g t)))
  refine ⟨T,ht,γ,⟨ht.le,?_⟩,?_,?_,fun t h => up _ (gm h),?_⟩
  · intro t h
    have du := ((source_deriv w (g t)).comp t (gd t h))
    have dz := (hv (g t) (gm h)).comp t (gd t h).hasDerivWithinAt gm
    have df := ((prey_deriv _).comp t du).hasDerivWithinAt (s:=Icc 0 T)
    have dV := (df.add (dz.const_mul η)).div_const (chartAttack η p)
    dsimp only [γ]
    rw [← rate_identity he hp (up _ (gm h)) (mv (gm h))]
    exact du.hasDerivWithinAt.prodMk dV
  · have ph : phase ξ = ξ := phase_on ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simp only [γ,physicalV,g0,av,physicalPoint,flowGraph,ph]
    congr 1
    ring
  · simp only [γ,gT,bv,sourceU,mul_zero,sub_zero,flowHeight,finalExcess]
  · intro t h
    change 0 < w.sign * (sourceU w (g t) - u)
    rw [source_eq,add_sub_cancel_left,← mul_assoc,sign_sq,one_mul,distU]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num [width]) (gl t h))

theorem flow_reading_iff (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (V : ℝ) :
    flowReading w η (chartAttack η p) V ↔ V = flowHeight w η p := by
  constructor
  · rintro ⟨v,hv,ξ,hx,T,_,γ,hγ,ini,fin,pos,before⟩
    have eq := (flow_inlet_unique w he hp).unique hv (flow_graph w he hp)
    subst v
    obtain ⟨S,_,σ,hs,is,es,ps,bs⟩ := physical_arc w he hp hx
    exact (physical_flight_unique hγ hs pos ps (ini.trans is.symm) fin es before bs).2
  · rintro rfl
    exact ⟨_,flow_graph w he hp,handoff,handoff_overlap,physical_arc w he hp handoff_overlap⟩

theorem flow_reading_unique (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃! V, flowReading w η (chartAttack η p) V :=
  ⟨_,(flow_reading_iff w he hp _).mpr rfl,fun V h => (flow_reading_iff w he hp V).mp h⟩

end
end RKPilot.Physical.Finite

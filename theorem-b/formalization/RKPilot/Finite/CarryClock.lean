module
public import RKPilot.Finite.CarryTerminal

/-! Changing the clock on an actual orbit and on its periodic inlet for the full positive RK step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace Circle
variable {x t : ℝ} {Z : ℝ → ℝ}

abbrev driftArc (x : ℝ) := Icc x (x+1/100)
theorem covers_step {v : ℝ → ℝ} (hk : k ∈ stepRange)
    (c : ContinuousOn v (driftArc x)) (m : ∀ t ∈ driftArc x, v t ∈ Ioc 0 (1/10^5)) :
    ∃ g : ℝ → ℝ, g 0 = x ∧ MapsTo g (Icc 0 k) (driftArc x) ∧
      ∀ t ∈ Icc 0 k, HasDerivAt g (v (g t)) t := by
  obtain ⟨T,hT,g,e,d,i,_,a⟩ := time_change (by linarith : x < x+1/100) c (fun _ h => (m _ h).1)
  have v := displacement_bound (k := T) (v := v ∘ g) (fun _ h => (a _ h).hasDerivWithinAt)
    (fun t ht => (abs_of_pos (m _ (i ht)).1).trans_le (m _ (i ht)).2) (right_mem_Icc.mpr hT.le)
  rw [d,e,add_sub_cancel_left,abs_of_pos (by norm_num)] at v
  have u : Icc 0 k ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith only [hk.2,v] : k ≤ T)
  exact ⟨g,e,i.mono_left u,fun _ h => a _ (u h)⟩

def periodic (w : Wing) (η p : ℝ) := repeatTurn (incident w η p)

theorem turn_deriv (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (h : x ∈ Circle.sheet) :
    HasDerivAt (periodic w η p) (turnRate w η p x (periodic w η p x)) x := by
  have a := (incident_spec w he hp).1
  apply (seam a.sol a.periodic (end_rate w η p) x).congr_deriv
  change turnRate w η p (phase x) (periodic w η p x) = _
  rcases phase_sheet h with e|⟨f,g⟩
  · rw [e]
  simp [turnRate,base,vertical_eq,active,unused,weight_off f,weight_off g]

theorem turn_lip (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) {x y : ℝ}
    (hx : x ∈ Circle.sheet) (hy : y ∈ Circle.sheet) :
    |periodic w η p x-periodic w η p y| ≤ 10^8*|x-y| := by
  apply (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (turn_deriv w he hp h).hasDerivWithinAt) _ hy hx
  intro t _
  have q := repeat_inside w he hp t
  have e := mul_pos (slow_pos he) (base_pos w t (inside_band q))
  unfold periodic
  rw [Real.norm_eq_abs,turnRate,abs_div,abs_of_pos e,div_le_iff₀ e]
  have j := mul_le_mul he.1 (base_mem w t (inside_band q)).1 (by norm_num) (slow_pos he).le
  exact (height_speed w he hp t (inside_tube q)).trans (by linarith only [j])

theorem turn_path (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hk : k ∈ stepRange) (hx : x ∈ fullTurn) :
    let f := periodic w η p
    ∃ g : ℝ → ℝ, g 0 = x ∧ MapsTo g (Icc 0 k) (driftArc x) ∧
      (∀ t ∈ Icc 0 k, HasDerivAt g (η*base w (g t) (f (g t))) t) ∧
      arrive w η p k (x,f x) = (g k,f (g k)) := by
  let f := periodic w η p
  have i : driftArc x ⊆ Circle.sheet := Icc_subset_Icc (by linarith only [hx.1])
    (by linarith only [hx.2])
  let v := fun t => η*base w t (f t)
  have c : ContinuousOn f (driftArc x) := fun _ h => (turn_deriv w he hp (i h)).continuousAt.continuousWithinAt
  have n : ContinuousOn v (driftArc x) := by unfold v base; fun_prop
  obtain ⟨g,e,s,d⟩ := covers_step hk n (fun t _ => by
    have q := inside_band (repeat_inside w he hp t)
    exact ⟨mul_pos (slow_pos he) (base_pos w t q),
      (mul_le_mul he.2 (base_mem w t q).2 (base_pos w t q).le (by norm_num)).trans (by norm_num)⟩)
  refine ⟨g,e,s,d,?_⟩
  have h : flight (velocity w η p) k (fun t => (g t,f (g t))) := by
    refine ⟨hk.1.le,fun t ht => ?_⟩
    have a := (turn_deriv w he hp (i (s ht))).comp t (d t ht)
    have b : 0 < η*base w (g t) (f (g t)) :=
      mul_pos (slow_pos he) (base_pos w _ (inside_band (repeat_inside w he hp _)))
    change HasDerivAt (fun t => f (g t)) (turnRate w η p (g t) (f (g t)) * (η*base w (g t) (f (g t)))) t at a
    rw [turnRate,div_mul_cancel₀ _ b.ne'] at a
    exact ((d t ht).prodMk a).hasDerivWithinAt
  have j := journey w he hp hk (X := (x,f x)) (inside_tube (repeat_inside w he hp _))
  have reg : ContDiff ℝ 2 (velocity w η p) :=
    (velocity_smooth w).comp (f := fun X : Plane => (η,p,X)) (by fun_prop)
  exact flight_unique j.law h (by rw [j.start,e]) (fun _ _ => (reg.of_le (by decide : (1:ℕ∞ω) ≤ 2)).contDiffAt)
    (right_mem_Icc.mpr hk.1.le)

structure Ride (w : Wing) (η p k x : ℝ) (Z g : ℝ → ℝ) : Prop where
  start : g 0 = x
  travel : MapsTo g (Icc 0 k) (driftArc x)
  region : driftArc x ⊆ across
  z : MapsTo Z (driftArc x) tube
  sol : Solves x (x+1/100) (rawRate w η p) Z
  move : ∀ t ∈ Icc 0 k, HasDerivAt g (progress w η (g t) (Z (g t))) t

theorem period_ride (r : Setup) (hp : p ∈ pBox) (hx : x ∈ Circle.window) :
    let Z := periodic r.w r.η p
    ∃ g, Ride r.w r.η p r.k x Z g ∧ r.exactFlow p (x,Z x) = (g r.k,Z (g r.k)) := by
  have n : x ∈ fullTurn := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨g,e,s,d,a⟩ := turn_path r.w r.slow hp r.step n
  have i : driftArc x ⊆ plateau := Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
  refine ⟨g,⟨e,s,Icc_subset_Icc (i (left_mem_Icc.mpr (by linarith))).1
    (by linarith [hx.2]),fun _ _ => inside_tube (repeat_inside _ r.slow hp _),?_,?_⟩,a⟩
  · intro t ht
    have y := i ht
    rw [← (plateau_eq r.w r.η p _ y).1]
    exact (turn_deriv r.w r.slow hp (show t ∈ Circle.sheet by
      constructor <;> linarith [y.1,y.2])).hasDerivWithinAt
  intro t ht
  have b := i (s ht)
  apply (d t ht).congr_deriv
  simp only [base,active,progress,unused,localX_eq (plateau_ramp b),on_plateau b]
  ring

theorem raw_ride (r : Setup) (hp : p ∈ pBox) (hx : x ∈ Icc (-54/100) (-(1/100))) :
    ∃ g, Ride r.w r.η p r.k x (joined r.w r.η p) g := by
  have i : driftArc x ⊆ across := Icc_subset_Icc (by unfold beginRaw; linarith [hx.1]) (by linarith [hx.2])
  have b := (join_sol r.w r.slow hp).restrict (i (left_mem_Icc.mpr (by linarith))).1
    (i (right_mem_Icc.mpr (by linarith))).2
  let Z := joined r.w r.η p
  have m : MapsTo Z (driftArc x) tube := fun _ h => interior_subset (join_open _ r.slow hp (i h))
  have c : ContinuousOn (fun t => progress r.w r.η t (Z t)) (driftArc x) := by
    have d : ContinuousOn Z (driftArc x) := b.cont
    unfold progress response
    fun_prop (disch := intro t h; exact (add_pos (by norm_num [Physical.b] : 0 < Physical.b) (turn_positive r.w (turn_across (i h)))).ne')
  obtain ⟨g,e,s,d⟩ := covers_step r.step c (fun t ht => by
    have u := turn_positive r.w (turn_across (i ht))
    have j := m ht
    have a : response (sourceU r.w t) ≤ 1 :=
      (div_le_one (add_pos (by norm_num [Physical.b]) u)).mpr (by linarith [show 0 < Physical.b by norm_num [Physical.b]])
    refine ⟨progress_pos r.slow u (band_last (tube_band j)),?_⟩
    rw [progress,div_le_iff₀ (by norm_num [width])]
    exact (mul_le_mul (mul_le_mul r.slow.2 a (by unfold response; unfold Physical.b; positivity)
      (by norm_num)) j.2 (by linarith [j.1]) (by norm_num)).trans (by norm_num [width]))
  exact ⟨g,e,s,i,m,b,d⟩

end Carry

end
end RKPilot.Physical.Finite

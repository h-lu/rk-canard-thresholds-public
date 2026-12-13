module
public import RKPilot.Finite.ChordGates

/-! Two-sided quantitative attack response for secants of the true flow, with the initial value from the periodic inlet. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

open Trace RKPilot.Enclosure LeanCert.Core
variable {x p q η : ℝ}

private theorem lower {A B f : ℝ → ℝ} (a : LinSol handoff 0 A B f)
    (r : -(1/200) ≤ f handoff)
    (j : ∀ t ∈ lastArc, 1/5 < B t)
    (n : ∀ t ∈ Icc handoff (-6/100), 0 < A t)
    (d : ∀ t ∈ Icc (-(1/10^6)) 0, A t ≤ 10^5) : 1/10^7 ≤ f 0 := by
  let g := fun t : ℝ => (t + 6/100) * (1/12)
  have dg (t : ℝ) : HasDerivAt g (1/12) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).add_const (6/100)).mul_const (1/12)
  have ha : handoff ≤ -6/100 := by norm_num [handoff]
  have hb : (-6:ℝ)/100 < 0 := by norm_num
  have lo := (Solves.restrict a le_rfl hb.le).lower (g:=g) (g':=fun _ => 1/12)
    (fun t _ => (dg t).hasDerivWithinAt) (by convert r using 1; norm_num [g,handoff])
    (fun t ht eq => by
      have ht' : t ∈ lastArc := ⟨ht.1,ht.2.le.trans hb.le⟩
      have m : f t ≤ 0 := by rw [eq]; unfold g; linarith [ht.2]
      have v := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (n t (Ico_subset_Icc_self ht)).le) m
      linarith only [v,j t ht'])
  have b := a.restrict ha le_rfl
  have go : 0 ≤ f (-6/100) := le_trans (by norm_num [g]) (lo _ (right_mem_Icc.mpr ha))
  have pos := Solves.lower b (g:=fun _ => 0) (g':=fun _ => 0)
    (fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt) go (fun t ht e => by
      simp only [e,mul_zero,zero_add]
      exact lt_trans (by norm_num) (j t ⟨ha.trans ht.1,ht.2.le⟩))
  let m := fun t : ℝ => (t + 1/10^6)*(1/10)
  have dm (t : ℝ) : HasDerivAt m (1/10) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).add_const (1/10^6)).mul_const (1/10)
  have k : -(6:ℝ)/100 ≤ -(1/10^6) := by norm_num
  have v : -(1/10^6:ℝ) ≤ 0 := by norm_num
  have test := Solves.lower (b.restrict k le_rfl) (g := m) (g' := fun _ => 1/10)
    (fun t _ => (dm t).hasDerivWithinAt)
    (by convert pos _ ⟨k,v⟩ using 1; norm_num [m]) (fun t ht e => by
      have u := mul_le_mul_of_nonneg_right (d t (Ico_subset_Icc_self ht))
        (show 0 ≤ m t by unfold m; linarith [ht.1])
      rw [e,neg_mul]
      linarith only [u,j t ⟨ha.trans (k.trans ht.1),ht.2.le⟩,show m t ≤ 1/10^7 by
        unfold m; linarith [ht.2]])
  exact le_trans (by norm_num [m]) (test _ (right_mem_Icc.mpr v))

theorem response (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hq : q ∈ pBox)
    (hne : q ≠ p) :
    (1/10^7 ≤ w.sign*((finalExcess w η q-finalExcess w η p)/(q-p))) ∧
    (∀ x ∈ lastArc, |outgoing w η q x-outgoing w η p x| ≤ 96*|q-p|) := by
  let s : Site := ⟨η,p,he,hp⟩
  let t : Site := ⟨η,q,he,hq⟩
  let Z := outgoing w η p
  let Y := outgoing w η q
  let A := fun x => rawA w η p x (Z x) (Y x)
  let B := fun x => w.sign*rawB w η x (Y x)
  let f := fun x => w.sign*((Y x-Z x)/(q-p))
  have z (x) (h : x ∈ lastArc) : Z x ∈ band := (last w).maps s h
  have y (x) (h : x ∈ lastArc) : Y x ∈ band := (last w).maps t h
  have hqp := sub_ne_zero.mpr hne
  have g : LinSol handoff 0 A B f := by
    intro x hx
    apply ((((outgoing_spec w he hq).1 x hx).sub
      ((outgoing_spec w he hp).1 x hx)).div_const (q-p) |>.const_mul w.sign).congr_deriv
    change w.sign * ((rawRate w η q x (Y x) - rawRate w η p x (Z x))/(q-p)) = _
    rw [raw_diff w he p q x (band_last (z x hx)) (band_last (y x hx))]
    unfold A B f
    field_simp
  have sign : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have a : |f handoff| ≤ 1/200 := by
    unfold f Z Y
    rw [abs_mul,sign,one_mul,abs_div,div_le_iff₀ (abs_pos.mpr hqp),
      (outgoing_spec w he hq).2.2,(outgoing_spec w he hp).2.2]
    have l := (incident_spec w he hp).1.distance (incident_spec w he hq).1 he hp hq
      handoff handoff_turn
    simpa only [Real.dist_eq] using l
  constructor
  · refine lower g (abs_le.mp a).1 (fun x h => raw_source_pos w he h (band_last (y x h))) ?_ ?_
    · intro x hx
      have h : x ∈ lastArc := ⟨hx.1,hx.2.trans (by norm_num)⟩
      exact raw_normal_pos w he hp h hx.2 (band_last (z x h)) (band_last (y x h))
    · intro x hx
      have h : x ∈ lastArc := ⟨le_trans (by norm_num [handoff]) hx.1,hx.2⟩
      exact normal_small w s hx (z x h) (y x h)
  have m : Driven handoff 0 (-20) 3 f := by
    refine ⟨A,B,g,fun x h => normal_last w s h (z x h) (y x h),?_⟩
    intro x hx
    have u := last_prey w hx
    have i := band_box (y x hx)
    have v := slow_rat he
    have l := sign_mem w
    have j : B x ∈ box (-3) 3 := by unfold B rawB width; flow_bound
    norm_num [abs_le,box,IntervalRat.mem_def] at j ⊢
    exact j
  intro x hx
  have v := m.final (a.trans (by norm_num)) (by norm_num) x hx
  unfold f Y Z at v
  rw [abs_mul,sign,one_mul,abs_div,div_le_iff₀ (abs_pos.mpr hqp)] at v
  norm_num at v
  exact v

theorem inverse (he : η ∈ slowBox) (hp : p ∈ pBox) (hq : q ∈ pBox) :
    |q-p| ≤ 10^7 * |sectionDiff η q-sectionDiff η p| := by
  by_cases h : q = p
  · simp [h]
  have a := (response .attracting he hp hq h).1
  have r := (response .repelling he hp hq h).1
  simp only [Wing.sign] at a r
  have i : 1/10^7 ≤ (sectionDiff η p-sectionDiff η q)/(q-p) := by
    unfold sectionDiff
    simp only [div_eq_mul_inv] at *
    linarith only [a,r]
  have j := i.trans (le_abs_self _)
  rw [abs_div,abs_sub_comm (sectionDiff η p), le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))] at j
  linarith only [j]

end Chord


end
end RKPilot.Physical.Finite

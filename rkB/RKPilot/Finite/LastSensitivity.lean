module
public import RKPilot.Finite.LastArc

/-! The last positive source overcomes either sign of the incident derivative before the section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {η p : ℝ}

theorem source_overtakes {A B f : ℝ → ℝ}
    (h : Solves handoff 0 (fun x z => - A x * z + B x) f)
    (hA : ∀ x ∈ Icc handoff (-6/100), 0 < A x)
    (hB : ∀ x ∈ lastArc, 1/5 < B x)
    (start : -(1/200) ≤ f handoff) : 0 < f 0 := by
  let g := fun x : ℝ => (x + 6/100) * (1/12)
  have dg (x : ℝ) : HasDerivAt g (1/12) x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).add_const (6/100)).mul_const (1/12)
  have ha : handoff ≤ -6/100 := by norm_num [handoff]
  have hb : (-6:ℝ)/100 < 0 := by norm_num
  have lo := (h.restrict le_rfl hb.le).lower (g:=g) (g':=fun _ => 1/12)
    (fun t _ => (dg t).hasDerivWithinAt) (by convert start using 1; norm_num [g,handoff])
    (fun x hx eq => by
      have hf : f x ≤ 0 := by rw [eq]; unfold g; linarith [hx.2]
      have h1 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hA x (Ico_subset_Icc_self hx)).le) hf
      linarith [hB x ⟨hx.1,hx.2.le.trans hb.le⟩])
  have hr := h.restrict ha le_rfl
  have go : 0 ≤ f (-6/100) :=
    le_trans (by norm_num [g]) (lo _ (right_mem_Icc.mpr ha))
  have pos := hr.lower (g:=fun _ => 0) (g':=fun _ => 0)
    (fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt) go
    (fun t ht ht' => by
      simp only [ht',mul_zero,zero_add]
      exact lt_trans (by norm_num) (hB t ⟨ha.trans ht.1,ht.2.le⟩))
  exact strict_end hb pos (hr _ (right_mem_Icc.mpr hb.le)) (fun eq => by
    simp only [eq,mul_zero,zero_add]
    exact lt_trans (by norm_num) (hB 0 (right_mem_Icc.mpr last_order.le)))

def finalExcess (w : Wing) (η p : ℝ) := outgoing w η p 0

theorem excess_deriv (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃ s, HasDerivWithinAt (finalExcess w η) s pBox p ∧ 0 < w.sign * s := by
  obtain ⟨s,cs,bs⟩ := incident_column w he hp
  have h0 (q : pBox) : outgoing w η q handoff - outgoing w η p handoff =
      s q handoff * (q.val-p) := by
    rw [(outgoing_spec w he q.2).2.2,(outgoing_spec w he hp).2.2]
    exact cs.secant _ _ handoff_turn
  obtain ⟨v,cv,bv⟩ := (outgoing_arc w he).column hp (cs.cont handoff) h0
  let V := v ⟨p,hp⟩
  let z := outgoing w η p
  let A := fun x => rawA w η p x (z x) (z x)
  let B := fun x => w.sign * rawB w η x (z x)
  have hm : MapsTo z lastArc lastBand := (outgoing_spec w he hp).2.1
  have hv : Solves handoff 0 (fun x t => - A x * t + B x) (fun x => w.sign * V x) := by
    intro x hx
    have hd : HasDerivWithinAt V (- A x * V x + rawB w η x (z x)) lastArc x :=
      cv.sol ⟨p,hp⟩ _ hx
    convert hd.const_mul w.sign using 1
    unfold B
    ring
  refine ⟨V 0,cv.deriv hp (right_mem_Icc.mpr last_order.le),source_overtakes hv ?_ ?_ ?_⟩
  · intro x hx
    have hl : x ∈ lastArc := ⟨hx.1,hx.2.trans (by norm_num)⟩
    exact raw_normal_pos w he hp hl hx.2 (hm hl) (hm hl)
  · exact fun x hx => raw_source_pos w he hx (hm hx)
  · have h : |V handoff| ≤ 1/200 := by
      unfold V
      rw [bv]
      exact bs _ handoff_turn
    have hs : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
    exact (abs_le.mp (show |w.sign * V handoff| ≤ 1/200 by rw [abs_mul,hs,one_mul];exact h)).1

def sectionDiff (η p : ℝ) := finalExcess .repelling η p - finalExcess .attracting η p

theorem section_deriv (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃ s < (0:ℝ), HasDerivWithinAt (sectionDiff η) s pBox p := by
  obtain ⟨r,hr,sr⟩ := excess_deriv .repelling he hp
  obtain ⟨a,ha,sa⟩ := excess_deriv .attracting he hp
  norm_num [Wing.sign] at sr sa
  exact ⟨r-a,by linarith,hr.sub ha⟩

end
end RKPilot.Physical.Finite

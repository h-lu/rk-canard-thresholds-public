module
public import RKPilot.Finite.LastArc
public import RKPilot.Finite.TimeChange

/-! Independence of the overlap phase in the original spatial dynamics. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {a b c : ℝ} {v q : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem Solves.paste (hab : a ≤ b) (hbc : b ≤ c)
    (hv : Solves a b F v) (hq : Solves b c F q) (eq : v b = q b) :
    Solves a c F (fun x => if x ≤ b then v x else q x) := by
  let f := fun x => if x ≤ b then v x else q x
  have left (x) (hx : x ∈ Icc a b) : f x = v x := ite_eq_left hx.2
  have right (x) (hx : x ∈ Icc b c) : f x = q x := by
    rcases hx.1.eq_or_lt with h | h
    · subst x; exact (ite_eq_left le_rfl).trans eq
    · exact ite_eq_right (not_le.mpr h)
  have dl (t) (ht : t ∈ Icc a b) : HasDerivWithinAt f (F t (f t)) (Icc a b) t := by
    rw [left t ht]
    exact (hv t ht).congr left (left t ht)
  have dr (t) (ht : t ∈ Icc b c) : HasDerivWithinAt f (F t (f t)) (Icc b c) t := by
    rw [right t ht]
    exact (hq t ht).congr right (right t ht)
  intro x hx
  rcases lt_trichotomy x b with lt | e | gt
  · exact (dl x ⟨hx.1,lt.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds lt))) fun _ h => ⟨h.1.1,h.2⟩)
  · subst x
    have h := (dl b (right_mem_Icc.mpr hab)).union (dr b (left_mem_Icc.mpr hbc))
    rw [Icc_union_Icc_eq_Icc hab hbc] at h
    exact h
  · exact (dr x ⟨gt.le,hx.2⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (le_mem_nhds gt))) fun _ h => ⟨h.2,h.1.2⟩)

variable {w : Wing} {η p ξ : ℝ}

theorem overlap_arc (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (ha : overlap a) (hb : overlap b) :
    Solves a b (rawRate w η p) (incident w η p) ∧
    MapsTo (incident w η p) (Icc a b) lastBand := by
  have h := (incident_spec w he hp).1
  have lo : -1 ≤ a := by linarith [ha.1]
  have hi : b ≤ 1 := by linarith [hb.2]
  refine ⟨?_,(h.maps.mono_left (Icc_subset_Icc lo hi)).mono_right band_last⟩
  intro t ht
  rw [← raw_agree w η p _ (show overlap t from ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩)]
  exact h.sol.restrict lo hi _ ht

theorem agree_last (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : overlap ξ) (ht : handoff ≤ ξ) :
    outgoing w η p ξ = incident w η p ξ := by
  have hu : ξ ≤ 0 := by linarith [hx.2]
  obtain ⟨hs,ms⟩ := overlap_arc w he hp handoff_overlap hx
  obtain ⟨hv,mv,hb⟩ := outgoing_spec w he hp
  obtain ⟨K,hK⟩ := (lastODE w he).lipschitz hp
  have sub : Icc handoff ξ ⊆ lastArc := Icc_subset_Icc_right hu
  have sol := hv.restrict le_rfl hu
  exact ODE_solution_unique_of_mem_Icc_right (v:=rawRate w η p) (s:=fun _ => lastBand)
    (fun t hh => hK t (sub (Ico_subset_Icc_self hh)))
    sol.cont sol.right (fun _ h => mv (sub (Ico_subset_Icc_self h)))
    hs.cont hs.right (fun _ h => ms (Ico_subset_Icc_self h))
    hb (right_mem_Icc.mpr ht)

theorem full_spatial (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : overlap ξ) :
    ∃ v, Solves ξ 0 (rawRate w η p) v ∧ MapsTo v (Icc ξ 0) lastBand ∧
      v ξ = incident w η p ξ ∧ v 0 = outgoing w η p 0 ∧
      ∀ t ∈ Icc ξ 0, 0 < sourceU w t := by
  obtain ⟨hv,mv,hb⟩ := outgoing_spec w he hp
  have pos (t) (ht : t ∈ Icc ξ 0) : 0 < sourceU w t := by
    rcases le_total t handoff with h | h
    · exact source_pos w ⟨by linarith [hx.1,ht.1],h.trans (by norm_num [handoff])⟩
    · exact last_pos w ⟨h,ht.2⟩
  rcases le_total handoff ξ with lo | hi
  · exact ⟨_,hv.restrict lo le_rfl,mv.mono_left (Icc_subset_Icc_left lo),
      agree_last w he hp hx lo,rfl,pos⟩
  obtain ⟨hs,ms⟩ := overlap_arc w he hp hx handoff_overlap
  refine ⟨_,Solves.paste hi last_order.le hs hv hb.symm,?_,ite_eq_left hi,ite_eq_right last_order.not_ge,pos⟩
  intro t ht
  dsimp only
  split
  · exact ms ⟨ht.1,by assumption⟩
  · exact mv ⟨le_of_not_ge (by assumption),ht.2⟩

end
end RKPilot.Physical.Finite

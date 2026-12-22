module
public import RKPilot.Finite.ChordResponse

/-! First differences of both paths and second differences of the flow splitting function. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

variable {r : ℝ} {s t : Site}

def Gap (s : Site) := sectionDiff s.η s.p

structure Close (w : Wing) (C : ℝ) (s t : Site) : Prop where
  turn : ∀ x ∈ fullTurn, |(loop w).path t x-(loop w).path s x| ≤ C
  term : ∀ x ∈ lastArc, |(last w).path t x-(last w).path s x| ≤ C

theorem Span.close (w : Wing) (h : Span r s t) (hr : 0 < r) :
    Close w (10^14*r) s t := by
  have i := ((loop w).first h).loop (by rw [periodic w s,periodic w t]) (by positivity)
  have j := ((last w).first h).final (by rw [paste w s,paste w t]; exact i _ handoff_turn)
    (by positivity)
  exact ⟨fun x hx => (i x hx).trans (by linarith only [hr]), fun x hx =>
    (j x hx).trans (by linarith only [hr])⟩

theorem Span.gap (h : Span r s t) (hr : 0 < r) : |Gap t-Gap s| ≤ 2*10^14*r := by
  have i (w : Wing) : |finalExcess w t.η t.p-finalExcess w s.η s.p| ≤ 10^14*r :=
    (h.close w hr).term _ (right_mem_Icc.mpr last_order.le)
  unfold Gap sectionDiff
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (i .repelling) (i .attracting)).trans_eq (by ring))

theorem Span.bend (w : Wing) (h : Span r s t) (hr : 0 < r) (b : Close w (2*r) s t) :
    |finalExcess w s.η s.p + finalExcess w t.η t.p -
        2*finalExcess w (s.mid t).η (s.mid t).p| ≤ 32*(10^14*r^2) := by
  have i := ((loop w).second h b.turn).loop
    (by rw [periodic w s,periodic w t,periodic w (s.mid t)]) (by positivity)
  have j := ((last w).second h b.term).final
    (by rw [paste w s,paste w t,paste w (s.mid t)]; exact i _ handoff_turn) (by positivity)
  exact j _ (right_mem_Icc.mpr last_order.le)

theorem Span.curvature (h : Span r s t) (hr : 0 < r) (b : ∀ w, Close w (2*r) s t) :
    |Gap s+Gap t-2*Gap (s.mid t)| ≤ 10^16*r^2 := by
  have k := h.bend .repelling hr (b _)
  have l := h.bend .attracting hr (b _)
  unfold Gap sectionDiff
  rw [sub_add_sub_comm,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add k l).trans (by linarith only [sq_nonneg r]))

theorem by_price (w : Wing) {η p q : ℝ} (he : η ∈ slowBox) (hp : p ∈ pBox) (hq : q ∈ pBox) :
    Close w (96*|q-p|) ⟨η,p,he,hp⟩ ⟨η,q,he,hq⟩ := by
  constructor
  · intro x hx
    have u := (incident_spec w he hp).1.distance (incident_spec w he hq).1 he hp hq x hx
    rw [Real.dist_eq,Real.dist_eq] at u
    exact u.trans (by linarith only [abs_nonneg (q-p)])
  intro x hx
  change |outgoing w η q x-outgoing w η p x| ≤ _
  by_cases h : q = p
  · simp [h]
  exact (response w he hp hq h).2 x hx

theorem Close.join {w : Wing} {a b c : ℝ} {m : Site} (i : Close w a s m) (j : Close w b m t)
    (le : b+a ≤ c) : Close w c s t := by
  constructor
  · intro x hx
    exact (abs_sub_le _ ((loop w).path m x) _).trans
      ((add_le_add (j.turn x hx) (i.turn x hx)).trans le)
  intro x hx
  exact (abs_sub_le _ ((last w).path m x) _).trans
    ((add_le_add (j.term x hx) (i.term x hx)).trans le)

end Chord


end
end RKPilot.Physical.Finite

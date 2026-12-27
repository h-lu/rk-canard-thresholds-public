module
public import RKPilot.Finite.TraceStrip

/-! The joined raw orbit starts on the full plateau of the completed field, before the rise of the switch. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

abbrev beginRaw : ℝ := -57/100
abbrev riseStart : ℝ := -54/100
abbrev crest : ℝ := -51/100
abbrev rise := Icc riseStart crest
abbrev across := Icc beginRaw 0

def joined (w : Wing) (η p x : ℝ) :=
  if x ≤ handoff then incident w η p x else outgoing w η p x

variable {x η p z : ℝ} {w : Wing}

theorem across_handoff : handoff ∈ across := by constructor <;> norm_num [handoff,beginRaw]
theorem turn_across : across ⊆ fullTurn := Icc_subset_Icc (by norm_num [beginRaw]) (by norm_num)
theorem across_plateau {x : ℝ} (h : x ∈ Icc beginRaw handoff) : x ∈ Circle.plateau :=
  ⟨h.1,h.2.trans (by norm_num [handoff])⟩
theorem turn_positive (w : Wing) (h : x ∈ fullTurn) : 0 < sourceU w x := by
  unfold sourceU u width
  cases w <;> simp only [Wing.sign] <;> linarith [h.1,h.2]

theorem join_in (w : Wing) (η p : ℝ) (h : x ≤ handoff) :
    joined w η p x = incident w η p x := ite_eq_left h

theorem join_out (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (h : handoff ≤ x) :
    joined w η p x = outgoing w η p x := by
  rcases h.eq_or_lt with e|e
  · subst x
    rw [join_in _ _ _ le_rfl,(outgoing_spec w he hp).2.2]
  exact ite_eq_right e.not_ge

theorem joined_zero (w : Wing) (η p : ℝ) : joined w η p 0 = finalExcess w η p :=
  ite_eq_right last_order.not_ge

theorem join_overlap (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (h : overlap x) :
    joined w η p x = incident w η p x := by
  rcases le_total x handoff with i|i
  · exact join_in _ _ _ i
  rw [join_out w he hp i,agree_last w he hp h i]

theorem join_open (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    MapsTo (joined w η p) across (interior Circle.tube) := by
  intro x hx
  rcases le_total x handoff with h|h
  · rw [join_in w η p h]
    exact inside_open ((incident_spec w he hp).2 (turn_across hx))
  rw [join_out w he hp h]
  exact outgoing_open w he hp ⟨h,hx.2⟩

theorem join_high (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    MapsTo (joined w η p) across lastBand :=
  fun _ h => interior_subset (tube_end (join_open w he hp h))

theorem plateau_eq (w : Wing) (η p z : ℝ) (h : x ∈ Circle.plateau) :
    turnRate w η p x z = rawRate w η p x z ∧
    turnA w η p x z z = rawA w η p x z z ∧ turnB w η x z = rawB w η x z := by
  have i := Circle.plateau_ramp h
  have a : 0 < response (sourceU w x) :=
    lt_of_lt_of_le (by norm_num [RKPilot.Enclosure.box]) (response_box w i).1
  simp only [turnRate,vertical_eq,base,turnA,turnB,turnDet,intercept,damping,forcing,active,unused,
    localX_eq i,Circle.on_plateau h,one_mul,sub_self,zero_mul,add_zero,mul_zero,rawRate,rawA,rawB]
  unfold width
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  constructor
  · field_simp
  constructor <;> field_simp

theorem join_sol (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    Solves beginRaw 0 (rawRate w η p) (joined w η p) := by
  obtain ⟨h,_,e⟩ := outgoing_spec w he hp
  refine Solves.paste across_handoff.1 last_order.le ?_ h e.symm
  intro t ht
  rw [← (plateau_eq w η p _ (across_plateau ht)).1]
  exact ((incident_spec w he hp).1.sol.restrict (by norm_num [beginRaw])
    (by norm_num [handoff])) t ht

theorem join_accel (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    Solves beginRaw 0 (fun x v => -rawA w η p x (joined w η p x) (joined w η p x)*v +
      w.sign*Field.fan η p (sourceU w x) (joined w η p x))
      (fun x => Field.accel η p (sourceU w x) (joined w η p x)) :=
  fun x hx => Field.accel_deriv he hx (fun _ i => turn_positive _ (turn_across i))
    (fun _ i => last_height (join_high w he hp i)) (join_sol w he hp x hx)

end Trace

end
end RKPilot.Physical.Finite

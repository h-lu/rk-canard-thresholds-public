module
public import RKPilot.Finite.CircleHorizontal

/-! A single-valued lift of the actual physical circle map, with uniform bounds on the entire real line. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

def advance (p : ℝ) (X : Plane) : Plane :=
  let A : Plane := (phase X.1,X.2)
  (X.1+inc A (r.mix p A),(r.mix p A).2)

theorem advance_inc (p : ℝ) (X : Plane) :
    inc X (r.advance p X) = inc (phase X.1,X.2) (r.mix p (phase X.1,X.2)) := by
  simp only [inc,advance,add_sub_cancel_left]

theorem advance_period (p : ℝ) (X : Plane) :
    r.advance p (X.1+2,X.2) = ((r.advance p X).1+2,(r.advance p X).2) := by
  simp only [advance,phase_two]; ext <;> dsimp only; ring

theorem advance_fundamental (p : ℝ) (hx : phase X.1 = X.1) :
    r.advance p X = r.mix p X := by
  simp only [advance,hx,Prod.mk.eta,inc,add_sub_cancel]

theorem advance_patch (hp : p ∈ pBox) (hx : X.1 ∈ patch) (hz : X.2 ∈ tube) :
    r.advance p X = r.mix p X := by
  by_cases h : X.1 ∈ Ico (-1:ℝ) 1
  · exact r.advance_fundamental p (phase_on h)
  have a : X.1 ≤ -64/100 ∨ -5/100 ≤ X.1 := by
    rw [mem_Ico,not_and_or,not_le,not_lt] at h; rcases h with h|h <;> [left;right] <;> linarith
  have b : phase X.1 ≤ -64/100 ∨ -5/100 ≤ phase X.1 := by
    by_cases g : X.1 < -1
    · have q := phase_on (show X.1+2 ∈ Ico (-1:ℝ) 1 from
        ⟨by linarith [hx.1],by linarith⟩)
      rw [← phase_two X.1,q]
      right; linarith [hx.1]
    have c : 1 ≤ X.1 := not_lt.mp (fun t => h ⟨not_lt.mp g,t⟩)
    have q := phase_two (X.1-2)
    rw [sub_add_cancel,phase_on (show X.1-2 ∈ Ico (-1:ℝ) 1 from
      ⟨by linarith,by linarith [hx.2]⟩)] at q
    rw [q]; left; linarith [hx.2]
  obtain ⟨u,v⟩ := r.outer_same hp hz b a
  exact Prod.ext (sub_left_inj.mp ((r.advance_inc p X).trans u)) v

theorem overlap_step (p : ℝ) (hx : overlap X.1) : r.advance p X = r.discrete p X := by
  rw [r.advance_fundamental p (window_phase (overlap_window hx)),r.mix_overlap p hx]

theorem circle (hp : p ∈ pBox) (hz : X.2 ∈ tube) (Y : Plane) :
    circleStep r.T r.w r.η (r.attackAt p) r.k (unscale (r.attackAt p) X) Y ↔
      Y = unscale (r.attackAt p) (r.advance p X) := by
  let A : Plane := (phase X.1,X.2)
  change circleStepBase r.T r.w r.η (r.attackAt p) r.k (unscale (r.attackAt p) A)
    (Y.1-(X.1-phase X.1),Y.2) ↔ _
  rw [r.step_base (X := A) hp (phase_on (phase_in X.1)) hz]
  change (Y.1-(X.1-phase X.1),Y.2) = ((r.mix p A).1,(r.mix p A).2/r.attackAt p) ↔
    Y = (X.1+((r.mix p A).1-phase X.1),(r.mix p A).2/r.attackAt p)
  rw [Prod.ext_iff,Prod.ext_iff]; dsimp only
  exact and_congr_left' (by constructor <;> intro e <;> linarith only [e])

theorem advance_keeps (hp : p ∈ pBox) (hz : X.2 ∈ inside) :
    (r.advance p X).2 ∈ inside := r.keeps hp (X := (phase X.1,X.2)) hz

theorem advance_x (hp : p ∈ pBox) (hz : z ∈ tube) (x y : ℝ) :
    |inc (x,z) (r.advance p (x,z)) - inc (y,z) (r.advance p (y,z))| ≤ (r.k*(1/1000))*|x-y| ∧
    |(r.advance p (x,z)).2 - (r.advance p (y,z)).2| ≤ (r.k*22)*|x-y| := by
  have e := r.outer_same hp hz (x := -1) (y := 1) (Or.inl (by norm_num)) (Or.inr (by norm_num))
  have k := r.kpos
  rw [r.advance_inc,r.advance_inc]
  exact ⟨glue_period (f := fun s => inc (s,z) (r.mix p (s,z))) (by positivity) e.1
      (fun a b => (r.mix_x hp hz a b).1) x y,
    glue_period (f := fun s => (r.mix p (s,z)).2) (by positivity) e.2
      (fun a b => (r.mix_x hp hz a b).2) x y⟩

theorem estimate (hp : p ∈ pBox) (hq : q ∈ pBox) (hx : X.2 ∈ tube) (hy : Y.2 ∈ tube) :
    Estimate r.k (1/1000) 22 (X.1-Y.1) (X.2-Y.2) (r.η*|p-q|)
      (inc X (r.advance p X)-inc Y (r.advance q Y)) ((r.advance p X).2-(r.advance q Y).2) := by
  have a := r.advance_x hp hx X.1 Y.1
  have b := r.mix_same_phase hp hq (phase Y.1) hx hy
  constructor
  · refine (abs_sub_le _ (inc (Y.1,X.2) (r.advance p (Y.1,X.2))) _).trans ?_
    have e : |inc (Y.1,X.2) (r.advance p (Y.1,X.2)) - inc Y (r.advance q Y)| ≤
        r.k*(42/10^7*|X.2-Y.2|+6/10^6*(r.η*|p-q|)) := by
      rw [r.advance_inc,r.advance_inc]
      exact b.1
    exact (add_le_add a.1 e).trans_eq (by ring)
  · exact (abs_sub_le _ (r.advance p (Y.1,X.2)).2 _).trans
      ((add_le_add a.2 b.2).trans_eq (by ring))

end Setup

end Circle

end
end RKPilot.Physical.Finite

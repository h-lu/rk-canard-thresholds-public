module
public import RKPilot.Finite.FocusStill
public import RKPilot.Finite.FlightAnalytic
public import RKPilot.Finite.ChordDyadic

/-! Centered differences of the trial attack in the slow variable, from an even analytic remainder. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

open RKPilot.Physical.Finite.Cauchy
attribute [local irreducible] Data.trial
variable {q d t y h : ℝ}

theorem even_bound {f : ℂ → ℂ} (e : Estimate f (1/25) (1/10^5)) {r : ℂ}
    (hr : ‖r‖ ≤ 1/25) : ‖f (-r)+f r-2*f 0‖ ≤ ‖r‖^2 := by
  let g := fun r : ℂ => f (-r)+f r-2*f 0
  have a : Hol g (1/25) := by
    have j : DifferentiableOn ℂ (fun r : ℂ => f (-r)) (closedBall 0 (1/25)) :=
      DifferentiableOn.comp e.hol (differentiableOn_id.neg)
        fun _ h => disk.mpr (by rw [norm_neg]; exact disk.mp h)
    exact (j.add e.hol).sub_const _
  have k : HasDerivAt g 0 0 := by
    have v := (e.hol.zero e.positive).hasDerivAt
    have u : HasDerivAt f (deriv f 0) (-(0:ℂ)) := by simpa using v
    simpa [g,Function.comp_def] using
      (((u.comp 0 (hasDerivAt_id' (0:ℂ)).neg).add v).sub_const (2*f 0))
  have b (z : ℂ) (hz : ‖z‖ = 1/25) : ‖g z‖ ≤ 1*(1/25)^2 := by
    have i := norm_sub_le (f (-z)+f z) (2*f 0)
    rw [norm_mul,Complex.norm_ofNat] at i
    unfold g
    linarith only [i,norm_add_le (f (-z)) (f z), e.zero,e.bound z hz.le,
      e.bound (-z) (by rw [norm_neg]; exact hz.le)]
  simpa only [one_mul] using quadratic a e.positive (by unfold g; rw [neg_zero,two_mul,sub_self])
    k b hr

def askStill (q d t y : ℝ) (z : ℂ) := Flight.ladder q d t (y+z) 0 - pCenter

theorem askStill_real (q d t y h : ℝ) :
    askStill q d t y h = ((offer q d t (y+h) 0-pCenter:ℝ):ℂ) := by
  rw [askStill,← Complex.ofReal_add,← Complex.ofReal_zero,Flight.ladder_real,
    Complex.ofReal_sub]

theorem still_panel (s : Scan.Slice q d t y) {z : ℂ} (a : ‖z‖ ≤ 1/25) :
    Panel q d t (y+z) := by
  have g := panel s
  have j := s.arg
  norm_num [yRange,yMin,yMax] at j
  refine ⟨g.gain,g.chain,g.moment,?_,?_⟩
  · have i := norm_sub_norm_le (y:ℂ) ((y:ℂ)+z)
    rw [norm_sub_rev,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs] at i
    linarith only [a,i,le_abs_self y,j.1]
  · have i := norm_add_le (y:ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (argument_pos s.arg)] at i
    linarith only [a,i,j.2]

theorem askStill_estimate (s : Scan.Slice q d t y) : Estimate (askStill q d t y) (1/25) (1/10^5) := by
  refine ⟨by norm_num,?_,fun z h => (still_panel s h).attack
    (show ‖(u:ℂ)*0‖ ≤ 1 by simp)⟩
  intro z hz
  exact ((Flight.ladder_diff t (differentiableAt_const (q:ℂ)) (differentiableAt_const (d:ℂ))
    ((differentiableAt_const (y:ℂ)).add differentiableAt_id) (differentiableAt_const 0)
      (still_panel s (disk.mp hz)).nz).sub_const _).differentiableWithinAt

theorem offer_bend (s : Scan.Slice q d t y) (b : |h| ≤ 1/25) :
    |offer q d t (y-h) 0 + offer q d t (y+h) 0 - 2 * offer q d t y 0| ≤ |h|^2 := by
  have i := even_bound (askStill_estimate s)
    (r := (h:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact b)
  rw [← Complex.ofReal_neg,← Complex.ofReal_zero,askStill_real,askStill_real,askStill_real,
    ← Complex.ofReal_add,← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,add_zero] at i
  convert i using 2
  ring_nf

end Focus

end Inner

end
end RKPilot.Physical.Finite

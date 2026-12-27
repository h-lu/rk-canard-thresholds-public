module
public import RKPilot.Finite.ChordArcs

/-! Damping bounds for arbitrary secants of the two spatial equations. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

open RKPilot.Enclosure LeanCert.Core
variable {x z Z : ℝ}

theorem normal_loop (w : Wing) (s : Site) (x : ℝ) (hz : z ∈ band) (hZ : Z ∈ band) :
    1 ≤ turnA w s.η s.p x z Z := by
  have e := slow_pos s.slow
  have i := base_pos w x hz
  have j := base_pos w x hZ
  unfold turnA
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (mul_le_mul (mul_le_mul s.slow.2 (base_mem w x hz).2 i.le (by norm_num))
    (base_mem w x hZ).2 j.le (by norm_num)).trans
    ((show (1:ℝ)/500000 * (6/5) * (6/5) ≤ 2/1000 by norm_num).trans (det_pos w s.slow s.price x))

theorem normal_last (w : Wing) (s : Site) (h : x ∈ lastArc) (hz : z ∈ band) (hZ : Z ∈ band) :
    -20 ≤ rawA w s.η s.p x z Z := by
  have u := last_pos w h
  have n := slow_pos s.slow
  have v := last_height (band_last hz)
  have y := last_height (band_last hZ)
  have a := band_box hz
  have b := band_box hZ
  have p := p_rat s.price
  have i := sign_mem w
  have j := last_prey w h
  have m : width * w.sign * s.p * prey (sourceU w x)/(z*Z) ∈ box (-20) 20 := by
    unfold width; flow_bound
  norm_num [box,IntervalRat.mem_def] at m
  have j' : 0 < prey (sourceU w x) := lt_of_lt_of_le (by norm_num [box]) j.1
  refine m.1.trans ?_
  unfold rawA tilt
  have g := mul_nonneg (by norm_num [width] : 0 ≤ width)
    (by unfold distU width; linarith [h.2] : 0 ≤ distU x)
  field_simp
  linarith only [g]

theorem normal_small (w : Wing) (s : Site) (h : x ∈ Icc (-(1/10^6)) 0)
    (hz : z ∈ band) (hZ : Z ∈ band) : rawA w s.η s.p x z Z ≤ 10^5 := by
  have l : x ∈ lastArc := ⟨le_trans (by norm_num [handoff]) h.1,h.2⟩
  have a := band_box hz
  have b := band_box hZ
  have d : distU x ∈ box 0 (4/10^7) := by
    norm_num [box,IntervalRat.mem_def,distU,width]
    constructor <;> linarith [h.1,h.2]
  have n := last_prey w l
  have u := last_source w l
  have p := p_rat s.price
  have e := slow_rat s.slow
  have i := sign_mem w
  have t : rawA w s.η s.p x z Z ∈ box (-10^5) (10^5) := by
    unfold rawA tilt width
    flow_bound
  norm_num [box,IntervalRat.mem_def] at t ⊢
  exact t.2

def loop (w : Wing) : Arc (-1) 1 1 where
  path s := incident w s.η s.p
  F s := turnRate w s.η s.p
  A s := turnA w s.η s.p
  sol s := (incident_spec w s.slow s.price).1.sol
  maps s := (incident_spec w s.slow s.price).1.maps
  chord s x _ _ hz _ hZ := by simpa using turn_diff w s.slow s.p s.p x hz hZ
  damp s x _ _ hz _ hZ := normal_loop w s x hz hZ
  test x _ h hl hu hz := turn_samples w x h hl hu hz

def last (w : Wing) : Arc handoff 0 (-20) where
  path s := outgoing w s.η s.p
  F s := rawRate w s.η s.p
  A s := rawA w s.η s.p
  sol s := (outgoing_spec w s.slow s.price).1
  maps s _ h := Circle.tube_band (interior_subset (Trace.outgoing_open w s.slow s.price h))
  chord s x _ _ hz _ hZ := by simpa using raw_diff w s.slow s.p s.p x (band_last hz) (band_last hZ)
  damp s _ h _ hz _ hZ := normal_last w s h hz hZ
  test _ i h hl hu hz := last_samples w i h hl hu hz

theorem periodic (w : Wing) (s : Site) : (loop w).path s (-1) = (loop w).path s 1 :=
  (incident_spec w s.slow s.price).1.periodic

theorem paste (w : Wing) (s : Site) : (last w).path s handoff = (loop w).path s handoff :=
  (outgoing_spec w s.slow s.price).2.2

end Chord


end
end RKPilot.Physical.Finite

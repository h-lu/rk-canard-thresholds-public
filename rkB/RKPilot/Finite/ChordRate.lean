module
public import RKPilot.Finite.ChordSamples

/-! Common bounds for the two spatial rates on affine segments of the slow, attack and height variables. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

structure Site where
  η : ℝ
  p : ℝ
  slow : η ∈ slowBox
  price : p ∈ pBox

def avg (x y : ℝ) := (x+y)/2

theorem avg_mem {x y a b : ℝ} (h : x ∈ Icc a b) (k : y ∈ Icc a b) : avg x y ∈ Icc a b := by
  unfold avg
  constructor <;> linarith [h.1,h.2,k.1,k.2]

theorem avg_eq (x y : ℝ) : x+y = 2*avg x y := by unfold avg; ring
@[simp] theorem avg_refl (x : ℝ) : avg x x = x := by unfold avg; ring

def Site.mid (s t : Site) : Site :=
  ⟨avg s.η t.η,avg s.p t.p,avg_mem s.slow t.slow,avg_mem s.price t.price⟩

structure Span (r : ℝ) (s t : Site) : Prop where
  pos : 0 ≤ r
  slow : |t.η-s.η| ≤ 2*(1/500000*r)
  price : |t.p-s.p| ≤ 2*r

variable {s t : Site} {r l u : ℝ}
namespace Span

theorem slow_samples (h : Span r s t) :
    Samples r (1/500000) (1/500000) 0 s.η (s.mid t).η t.η :=
  Samples.line ((abs_of_pos (slow_pos s.slow)).le.trans s.slow.2)
    ((abs_of_pos (slow_pos t.slow)).le.trans t.slow.2) (avg_eq ..) h.slow

theorem price_samples (h : Span r s t) :
    Samples r 1 1 0 s.p (s.mid t).p t.p := by
  have a (v : Site) : |v.p| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [v.price.1,v.price.2]
  exact Samples.line (a s) (a t) (avg_eq ..) (by simpa using h.price)

theorem slow_inv (h : Span r s t) :
    Samples r (2*10^6) (8*10^6) (7*10^7) s.η⁻¹ (s.mid t).η⁻¹ t.η⁻¹ := by
  have a (v : Site) : 1/(2*10^6) ≤ v.η := le_trans (by norm_num) v.slow.1
  exact (h.slow_samples.reciprocal (a s) (a (s.mid t)) (a t) (by norm_num)).relax h.pos
    le_rfl (by norm_num) (by norm_num)

end Span

/-- Common numerator after collecting monomials. -/
def top (a b c d e : ℝ) (s : Site) (z : ℝ) :=
  a + b*z + c*(s.η*s.p) + d*(s.η*z) + e*((s.η*s.p)*(s.η*z))

set_option maxHeartbeats 750000 in
theorem top_samples (h : Span r s t) (z : Samples r 1 1 0 l (avg l u) u)
    {a b c d e : ℝ} (ha : |a| ≤ 10) (hb : |b| ≤ 10) (hc : |c| ≤ 10)
    (hd : |d| ≤ 10) (he : |e| ≤ 10) :
    Samples r 21 11 1 (top a b c d e s l) (top a b c d e (s.mid t) (avg l u)) (top a b c d e t u) := by
  have p := h.slow_samples.mul h.price_samples
  have f := h.slow_samples.mul z
  have g := ((Samples.basic r ha).add ((Samples.basic r hb).mul z)).add ((Samples.basic r hc).mul p)
  have k := (g.add ((Samples.basic r hd).mul f)).add ((Samples.basic r he).mul (p.mul f))
  exact k.relax h.pos (by norm_num) (by norm_num) (by norm_num)

def rate (a b c d e : ℝ) (L : ℝ → ℝ) (s : Site) (z : ℝ) :=
  top a b c d e s z * s.η⁻¹ * (L z)⁻¹

abbrev Estimate (r : ℝ) (x y z : ℝ) := Samples r (10^10) (10^12) (10^14) x y z

theorem rate_samples (h : Span r s t) (hl : l ∈ band) (hu : u ∈ band) (hz : |u-l| ≤ 2*r)
    {a b c d e : ℝ} (ha : |a| ≤ 10) (hb : |b| ≤ 10) (hc : |c| ≤ 10)
    (hd : |d| ≤ 10) (he : |e| ≤ 10) {L : ℝ → ℝ} (hL : ∀ x ∈ band, L x ∈ Icc (1/20) 2)
    (hM : L l+L u = 2*L (avg l u)) (hD : |L u-L l| ≤ 3*|u-l|) :
    Estimate r (rate a b c d e L s l) (rate a b c d e L (s.mid t) (avg l u)) (rate a b c d e L t u) := by
  have i (z : ℝ) (m : z ∈ band) : |z| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [m.1,m.2]
  have v (z : ℝ) (m : z ∈ band) : |L z| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [(hL z m).1,(hL z m).2]
  have k : Samples r 2 3 0 (L l) (L (avg l u)) (L u) :=
    Samples.line (v _ hl) (v _ hu) hM (by linarith only [hD,hz])
  have j := k.reciprocal (hL _ hl).1 (hL _ (avg_mem hl hu)).1 (hL _ hu).1 (by norm_num)
  have f := top_samples h (Samples.line (i _ hl) (i _ hu) (avg_eq ..) (by simpa using hz))
    ha hb hc hd he
  exact ((f.mul h.slow_inv).mul j).relax h.pos (by norm_num) (by norm_num) (by norm_num)

end Chord


end
end RKPilot.Physical.Finite

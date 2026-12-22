module
public import RKPilot.Finite.FocusBand

/-! From normalized tolerances to the true signed scan, including transversality and the marked step. -/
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

open Scan LeanCert.Core
variable {q d t y z : ℝ}

theorem transverse_test {a b c e : ℝ} (ha : |a+3| < 55/10^6)
    (hb : |b| ≤ 2/10^4) (hc : 5 < c) (hc' : c < 9)
    (he : |e-4| ≤ 2/1000) : e-b*c/a ∈ Ioo (399/100) (401/100) := by
  have i : a ∈ RKPilot.Enclosure.box (-31/10) (-29/10) := by
    rw [abs_lt] at ha
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def]
    constructor <;> linarith
  have j : b ∈ RKPilot.Enclosure.box (-2/10^4) (2/10^4) := by
    rw [abs_le] at hb
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def]
    constructor <;> linarith
  have l : c ∈ RKPilot.Enclosure.box 5 9 := by
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def]; exact ⟨hc.le,hc'.le⟩
  have p : e ∈ RKPilot.Enclosure.box (3998/1000) (4002/1000) := by
    rw [abs_le] at he
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def]
    constructor <;> linarith
  have u : e-b*c/a ∈ RKPilot.Enclosure.box (3995/1000) (4005/1000) := by flow_bound
  norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at u
  constructor <;> linarith

namespace Accuracy
variable (m : Accuracy t)
include m

theorem near_zero (s : Slice q d t y) (h : z ∈ central)
    (a : system t (pt q d y z) = 0) : Nearby q d t y z := by
  have i : deriv (normalized q d t y) z = 0 := congrArg Prod.snd a
  have j : normalized q d t y z = 0 := congrArg Prod.fst a
  have u := (m.bands s).location z (Ioo_subset_Icc_self h)
  have b := (m.bands s).height z (Ioo_subset_Icc_self h)
  rw [discrepancy,i,abs_lt] at u
  rw [error,j,abs_lt] at b
  apply nearby s <;> rw [abs_lt] <;> constructor <;> linarith

theorem margins (s : Slice q d t y) (h : z ∈ central)
    (a : system t (pt q d y z) = 0) : Margins t (pt q d y z) := by
  have u := Ioo_subset_Icc_self h
  have i := m.near_zero s h a
  have c := m.columns _ _ _ s z (core_band u)
  have l := slow_test i
  have b := i.band
  obtain ⟨dq',dzq',dzd'⟩ := gain_bound s u
  norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at b l dq' dzq' dzd'
  have g := abs_le.mp c.gain
  have e := abs_le.mp c.slow
  have dm := abs_le.mp c.mixed_d
  have j := abs_le.mp c.mixed_q
  have k := (m.bands s).chain_bound z u
  simp only [pt] at g e dm j k ⊢
  have r : 5 < (gain t ((q,y),d,z)).1 := by linarith
  refine ⟨⟨by linarith,by linarith⟩,?_,r⟩
  exact transverse_test k (by rw [abs_le]; constructor <;> linarith) r (by linarith)
    (by rw [abs_le]; constructor <;> linarith)

theorem region : Region t := by
  refine ⟨m.moment,fun q hq y hy => ⟨hq,m.moment,hy,fun d hd =>
    m.bands ⟨hq,hd,m.moment,hy⟩⟩,?_,?_⟩
  · rintro ⟨⟨q,y⟩,d,z⟩ h hz a
    exact m.margins ⟨h.1,h.2.2.1,m.moment,h.2.1⟩ hz a
  intro d hd _
  have b := marked_slope m.moment hd
  norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at b
  have j := abs_le.mp (m.slope_eq ⟨q_max,hd,m.moment,y_min⟩
    (show (2:ℝ) ∈ Icc (1/4) 4 by constructor <;> norm_num))
  unfold discrepancy qTop at *
  linarith

end Accuracy

end Focus

end Inner

end
end RKPilot.Physical.Finite

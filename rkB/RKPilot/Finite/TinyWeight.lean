module
public import RKPilot.Finite.TinyArrival

/-! The weighted height discrepancy at step zero, obtained by closing the comparison at the fixed matched flow attack. -/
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

namespace Tiny
open Carry (central extended tip sharp origin)
open Trace (selected)
variable {q d t y k p D E z : ℝ} {w : Wing}
attribute [local irreducible] Data.trial

theorem fixed (w : Wing) (s : Scan.Slice q d t y) (m : Model (lift q d t) y k)
    (u : |selected y-offer q d t y k| ≤ 1/10^187) :
    Carry.Comparison (m.setup w) (selected y) (surface w q d t y k) (1/10^179) := by
  have h := Ioc_subset_Icc_self m.step
  have i := interior_subset (Trace.selected_valid s.arg)
  refine ⟨i,by norm_num,surface_inside w s h,
    fun _ l _ r => (surface_lip w s h l r).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (abs_nonneg _)),?_,?_⟩
  · intro x hx
    have v := Carry.collar_sub hx
    obtain ⟨_,b⟩ := (m.setup w).covered i
    exact (Motion.Road.inside_diameter (b x (Carry.central_sub v)).high
      (surface_inside w s h v)).trans (by norm_num)
  intro x hx
  refine (raw_estimate w s h i hx (surface_inside w s h hx)).trans ?_
  change _ ≤ 40*eta y*k*sharp (eta y) x*(1/10^179)
  rw [sub_self,abs_zero,mul_zero,zero_add]
  have g := slow_mem s.arg
  have b := mul_le_mul g.1 (Carry.sharp_min g x) (by norm_num) (slow_pos g).le
  linarith only [mul_le_mul_of_nonneg_left b m.step.1.le,mul_le_mul_of_nonneg_left u m.step.1.le,
    m.step.1]

theorem weight (w : Wing) (s : Scan.Slice q d t y) (a : D ∈ central) :
    |origin w (eta y) (selected y) D - surface w q d t y 0 D| ≤
      sharp (eta y) D*(1/10^179) := by
  let r := Trace.Frame.lifted w s.gain_mem s.chain_mem s.moment_mem s.arg
  obtain ⟨L,_,b⟩ := sheet_limit r (Trace.selected_valid s.arg) a
  have lp : ∀ᶠ k in 𝓝 (0:ℝ), |selected y-offer q d t y k| ≤ 1/10^187 :=
    ((continuousAt_const (y := selected y)).sub (offer_cont q d t (argument_pos s.arg) 0)).abs.eventually
      (ge_mem_nhds ((flow_value s).trans_lt (by norm_num)))
  have lc : ContinuousAt (fun k => surface w q d t y k D) 0 :=
    (real_smooth w t contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id
      contDiffAt_const (argument_pos s.arg)).1.continuousAt
  let o := origin w (eta y) (selected y) D
  have v : ContinuousAt (fun k => |o - surface w q d t y k D|-L*k^2) 0 :=
    (continuousAt_const.sub lc).abs.sub (by fun_prop)
  have j : |o - surface w q d t y 0 D|-L*0^2 ≤ sharp (eta y) D*(1/10^179) := by
    apply le_of_tendsto (v.continuousWithinAt (s := Ioi 0)).tendsto
    filter_upwards [steps,b,mem_nhdsWithin_of_mem_nhds lp] with k hk u hp
    let m := Model.lifted s.gain_mem s.chain_mem s.moment_mem s.arg hk
    obtain ⟨_,c⟩ := (m.setup w).covered (interior_subset (Trace.selected_valid s.arg))
    have e := (fixed w s m hp).estimate (c D (Carry.central_sub a)) a.2
    have i : |o-(m.setup w).sheet (selected y) D| ≤ L*k^2 := by rw [abs_sub_comm]; exact u hk
    rw [sub_le_iff_le_add,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add i e)
  simpa [o] using j

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite

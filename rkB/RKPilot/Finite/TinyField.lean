module
public import RKPilot.Finite.TinyDouble

/-! On the real line the velocity is the original spatial field multiplied by the physical distance speed. -/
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

open Flight
attribute [local irreducible] Data.trial

open Circle (angle dist_angle)
open RKPilot.Enclosure LeanCert.Core
variable {D z Z y : ℝ}

theorem source_start (w : Wing) (D : ℝ) :
    sourceU w (angle D) = RK.startU w D := by rw [source_eq,dist_angle]; rfl

theorem dist_box (h : D ∈ extended) : distU (angle D) ∈ box (-3/100) (3/100) := by
  rw [dist_angle]
  have i := abs_le.mp (small_D h)
  norm_num [box,IntervalRat.mem_def] at i ⊢; exact i

theorem core_source (w : Wing) (h : D ∈ extended) :
    sourceU w (angle D) ∈ box (37/100) (43/100) := by
  have i := dist_box h
  have j := sign_mem w
  rw [source_eq]; unfold u; flow_bound

theorem rate_lip (w : Wing) (hy : y ∈ yRange) (h : D ∈ extended) (b : z ∈ lastBand)
    (c : Z ∈ lastBand) : |rate w y D Z-rate w y D z| ≤ 10^10*|Z-z| := by
  have i := slow_mem hy
  have p := interior_subset (Trace.selected_valid hy)
  have m := slow_rat i
  have j := p_rat p
  have l := last_band b
  have r := last_band c
  have f := core_source w h
  have d := dist_box h
  have t := sign_mem w
  have k : -rawA w (eta y) (selected y) (angle D) z Z * (-(1/width)) ∈
      box (-10^10) (10^10) := by
    unfold rawA tilt width prey Physical.b
    flow_bound
  norm_num [box,IntervalRat.mem_def] at k
  rw [rate,rate,← sub_mul,raw_diff w i _ _ _ b c,sub_self,mul_zero,add_zero,mul_right_comm,
    abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by norm_num; exact k)) (abs_nonneg _)

namespace Anchor
variable (a : Anchor)

def speed (D z : ℝ) := -(eta a.y)*response (sourceU a.w (angle D))*z

theorem speed_low (i : D ∈ extended) (b : z ∈ lastBand) : 1/10^9 ≤ |a.speed D z| := by
  have p := core_source a.w i
  have m := slow_rat (slow_mem a.slice.arg)
  have j := last_band b
  have h : a.speed D z ∈ box (-1) (-(1/10^9)) := by unfold speed response Physical.b; flow_bound
  norm_num [box,IntervalRat.mem_def] at h
  linarith only [h.2,neg_le_abs (a.speed D z)]

theorem raw_real (i : D ∈ extended) (z : ℝ) :
    a.raw D z = ratePair a.w (response (sourceU a.w (angle D))*z,
      30*a.w.sign*(chartAttack (eta a.y) a.p*response (sourceU a.w (angle D))-m)*
        (prey (sourceU a.w (angle D))+eta a.y*z)) := by
  have j : 0 < RK.startU a.w D := by
    rw [← source_start]; exact lt_of_lt_of_le (by norm_num [box]) (core_source a.w i).1
  have e := rate_original a.w (eta a.y) a.p 0 D z 0
    (by simpa [RK.stageU] using j)
  unfold raw B S
  rw [price_zero,slow_eq_real,source_start]
  simpa [RK.rate,RK.stageU,RK.stageY,RK.excess] using! e

theorem vx_real (i : D ∈ extended) (z : ℝ) : a.vx D z = (a.speed D z:ℂ) := by
  rw [vx,a.raw_real i,dx,σ,S,slow_eq_real]
  simp only [speed,ratePair,u]
  have j : (a.w.sign:ℂ)*a.w.sign = 1 := by exact_mod_cast sign_sq a.w
  push_cast
  linear_combination -((eta a.y:ℂ)*response (sourceU a.w (angle D))*z)*j

theorem vz_real (i : D ∈ extended) (b : z ∈ lastBand) :
    a.vz D z = ((rate a.w a.y D z*a.speed D z:ℝ):ℂ) := by
  have u' : 0 < sourceU a.w (angle D) := lt_of_lt_of_le (by norm_num [box]) (core_source a.w i).1
  have n := last_height b
  have v := slow_pos (slow_mem a.slice.arg)
  have j : rate a.w a.y D z*a.speed D z =
      a.w.sign*(chartAttack (eta a.y) a.p * response (sourceU a.w (angle D))-m)*
        (prey (sourceU a.w (angle D)) + eta a.y*z) - 2*D*response (sourceU a.w (angle D))*z := by
    rw [rate,rawRate,speed,rawNumer,dist_angle,← tilt_eq a.w _ _ _ u']
    unfold width p
    field_simp
  rw [j,vz,a.raw_real i,dz,σ]
  simp only [ratePair,Flight.axis,u]
  have l : (a.w.sign:ℂ)*a.w.sign = 1 := by exact_mod_cast sign_sq a.w
  push_cast
  generalize (a.w.sign:ℂ) = r at *
  ring_nf
  simp only [show r^2 = 1 by rw [sq,l],show r^3 = r by rw [pow_succ,sq,l,one_mul]]
  ring

end Anchor

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.TinyStart

/-! Affine-chart velocity and the quadratic height term of a step, exactly in physical distance and scaled height. -/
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
namespace Anchor
variable (a : Anchor)

def σ : ℂ := (a.w.sign:ℂ)*(u:ℂ)
def node (i : Stage) := ∑ j, (a.table 0).A i j

theorem signed : ‖a.σ‖ = 2/5 := by
  unfold σ
  cases a.w <;> norm_num [Wing.sign,u]

theorem clock (k : ℂ) : (a.table k).h = k*a.σ := by
  unfold table σ
  cases a.w <;> simp only [inward,inverse,scheme,spec,Data.sweep,Wing.sign] <;> push_cast <;> ring

theorem same_table (k : ℂ) : (a.table k).A = (a.table 0).A := by
  unfold table
  cases a.w <;> rfl

theorem mean_node : ∑ i, (weights i:ℂ)*a.node i = 1/2 := by
  have p (i : Stage) : ∑ j, (scheme a.q a.d a.t 0).A i j =
      ((setting a.q a.d a.t).scheme).node i := (scheme_order _).rows _
  unfold node table
  cases a.w
  · simp only [inward,p]
    norm_num [Fin.sum_univ_three,Data.node,Knobs.scheme,weights,Matrix.cons_val]
  simp only [inward,inverse,Finset.sum_sub_distrib,p]
  norm_num [Fin.sum_univ_three,Data.node,Knobs.scheme,weights,Matrix.cons_val]

def dx (R : Pair) := -(3/5)*(a.w.sign:ℂ)*(a.S*(a.σ*R.1))
def dz (x : ℂ) (R : Pair) := 81/200*(2*axis a.w x*(a.σ*R.1)-a.σ*R.2/10)
def dz₂ (R : Pair) := 81/200*(a.S*(a.σ*R.1)^2)
def raw (x z : ℂ) := velocity a.S (a.B 0) (chart a.w x z)
def vx (x z : ℂ) := a.dx (a.raw x z)
def vz (x z : ℂ) := a.dz x (a.raw x z)

theorem sign_norm : ‖(a.w.sign:ℂ)‖ = 1 := by cases a.w <;> norm_num [Wing.sign]

theorem dx_bound {R : Pair} (h : ‖R‖ ≤ 12) : ‖a.dx R‖ ≤ 1/10^4 := by
  have k : ‖a.S‖ ≤ 23/10^7 := a.middle.slow
  have j := mul_le_mul k ((fst R).trans h) (norm_nonneg _) (by norm_num)
  simp only [dx,norm_mul,norm_neg,norm_div,Complex.norm_ofNat,a.signed,a.sign_norm]
  linarith only [j]

theorem dz_bound {x : ℂ} {R : Pair} (u : ‖x‖ ≤ 3/100) (h : ‖R‖ ≤ 12) : ‖a.dz x R‖ ≤ 1 := by
  rw [dz,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 81/200)).trans ?_
  simp only [norm_mul,norm_div,Complex.norm_ofNat,a.signed]
  linarith only [mul_le_mul (axis_le a.w u) ((fst R).trans h) (norm_nonneg _) (by norm_num),
    (snd R).trans h]

theorem dz₂_bound {R : Pair} (h : ‖R‖ ≤ 12) : ‖a.dz₂ R‖ ≤ 1 := by
  have k : ‖a.S‖ ≤ 23/10^7 := a.middle.slow
  have i := mul_le_mul k (pow_le_pow_left₀ (norm_nonneg _) ((fst R).trans h) 2)
    (sq_nonneg _) (by norm_num)
  simp only [dz₂,norm_mul,norm_div,norm_pow,Complex.norm_ofNat,a.signed]
  linarith only [i]

theorem raw_bound {x z : ℂ} (i : ‖x‖ ≤ 3/100) (j : ‖z‖ ≤ 7/10) : ‖a.raw x z‖ ≤ 12 := by
  have h := (room a.w a.middle.slow (a.pcap.trans (by norm_num)) i j).1
  have l : Tube (chart a.w x z) := ⟨h.x.trans (by norm_num),h.height.trans (by norm_num)⟩
  unfold raw B
  rw [price_zero]
  exact velocity_le l h.slow h.attack

end Anchor

namespace Start
variable (s : Start) {k : ℂ}

def R (k : ℂ) := ∑ j, (weights j:ℂ) • s.stages k j

theorem R_le (h : ‖k‖ ≤ 1/10) : ‖s.R k‖ ≤ 12 := by
  unfold R
  refine (norm_sum_le ..).trans (le_trans (Finset.sum_le_sum fun j _ =>
    (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ j).trans (s.stages_le h)) (norm_nonneg _))) ?_)
  norm_num [Fin.sum_univ_three,weights,Matrix.cons_val]

theorem total_eq (k : ℂ) :
    Flight.total (s.a.table k) (s.stages k) = (k*s.a.σ) • s.R k := by
  rw [Flight.total,Flight.combine,s.a.clock]; rfl

theorem X_eq (k : ℂ) : s.X k = s.x+k*s.a.dx (s.R k) := by
  change (leave s.a.w (advance s.a.S (s.pointAt k)
    (Flight.total (s.a.table k) (s.stages k)))).1 = _
  rw [s.total_eq]
  simp only [leave,advance,pointAt,chart,Flight.axis,Anchor.dx,Prod.smul_fst,smul_eq_mul]
  have i : (s.a.w.sign:ℂ)*s.a.w.sign = 1 := by exact_mod_cast sign_sq s.a.w
  linear_combination s.x * i

theorem Y_eq (k : ℂ) :
    s.Y k = s.initial k + k*s.a.dz s.x (s.R k) + k^2*s.a.dz₂ (s.R k) := by
  change (leave s.a.w (advance s.a.S (s.pointAt k)
    (Flight.total (s.a.table k) (s.stages k)))).2 = _
  rw [s.total_eq]
  simp only [leave,advance,rise,pointAt,chart,Anchor.dz,Anchor.dz₂,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

@[simp] theorem X_zero : s.X 0 = s.x := by simp [X_eq]
@[simp] theorem Y_zero : s.Y 0 = s.z := by simp [Y_eq]
@[simp] theorem Z_zero : s.Z 0 = s.z := by simp [Z]

end Start

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite

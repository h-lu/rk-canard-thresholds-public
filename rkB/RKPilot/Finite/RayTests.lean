module
public import RKPilot.Finite.RayRescale

/-! Explicit tolerances on the two tests of the simple selected root. -/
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

open Motion Scan
open scoped Matrix.Norms.Elementwise
namespace Ray

open Motion.Road
variable {a b c d f k g : ℝ}

def cost (a c d f : ℝ) :=
  2*(|d|+1/10^8*|f|)+1/2*(|a|+1/10^28*|c|+1/10^254)

theorem fine_price (h : 1/160 ≤ k) (u : 1/32 ≤ g) (i : |a| ≤ Lane.move)
    (j : |d| ≤ g*valueTol) :
    cost a 0 d 0/(1/10^8) ≤ 1/10^5*k*g*fineTol := by
  have m := mul_le_mul_of_nonneg_right h (le_trans (by norm_num) u : 0 ≤ g)
  unfold cost fineTol
  unfold valueTol at j
  unfold Lane.move at i
  rw [abs_zero]
  linarith only [u,i,j,m]

theorem coarse_price (h : 1/160 ≤ k) (u : 1/32 ≤ g) (i : |a| ≤ Lane.move)
    (j : |d| ≤ g*valueTol) (l : |c| ≤ 2/10^110) :
    cost a c d 0/(1/10^8) ≤ 1/10^5*k*g*coarseTol := by
  have m := mul_le_mul_of_nonneg_right h (le_trans (by norm_num) u : 0 ≤ g)
  unfold cost coarseTol
  unfold valueTol at j
  unfold Lane.move at i
  rw [abs_zero]
  linarith only [u,i,j,l,m]

theorem second_price (h : 1/160 ≤ k) (u : 1/32 ≤ g) (i : |a| ≤ Lane.move)
    (j : |d| ≤ g*valueTol) (l : |c| ≤ 2/10^110) (n : |f| ≤ g*coarseTol) :
    2*cost a c d f/(1/10^8)^2 ≤ 1/10^90*k*g := by
  have m := mul_le_mul_of_nonneg_right h (le_trans (by norm_num) u : 0 ≤ g)
  unfold cost
  unfold coarseTol at n
  unfold valueTol at j
  unfold Lane.move at i
  rw [show (1/10^8:ℝ)^2 = 1/10^16 by norm_num]
  linarith only [u,i,j,l,m,n]

variable {x v : Point} {t : ℝ} {w : Wing} (l : Ray t x v)

variable {p : ℝ → ℝ} (h : Lane.Path p)
include l h

theorem lower (w : Wing) : 1/160 ≤ (l.lane.road h w).start.k := by
  change 1/160 ≤ step (keep x v 0)
  rw [keep_zero]; exact l.band_k.1

theorem check_first (w : Wing) (i : |a| ≤ Lane.move)
    (u : p =ᶠ[𝓝 0] fun r => P t x v r+(a+r*0)) :
    (l.lane.road h w).Tangent (S t x v w) fineTol := by
  apply tangent
  intro b hb d hd j hj
  have m : Probe t x v w b j a 0 d 0 :=
    ⟨l,short hj,hb,i,by norm_num,hd.2,by norm_num⟩
  have r := l.mirror h m u
  exact ⟨(m.estimate hj).smooth r,((m.estimate hj).first r).trans
    (fine_price (l.lower h w) (Carry.sharp_min (l.lane.road h w).start.slow _) i hd.1)⟩

theorem check_second (w : Wing) (i : |a| ≤ Lane.move) (e : |c| ≤ 2/10^110)
    (u : p =ᶠ[𝓝 0] fun r => P t x v r+(a+r*c)) :
    (l.lane.road h w).Tangent (S t x v w) coarseTol ∧
    (l.lane.road h w).Curvature (S t x v w) := by
  constructor
  · apply tangent
    intro b hb d hd j hj
    have m : Probe t x v w b j a c d 0 :=
      ⟨l,short hj,hb,i,e,hd.2,by norm_num⟩
    have r := l.mirror h m u
    exact ⟨(m.estimate hj).smooth r,((m.estimate hj).first r).trans
      (coarse_price (l.lower h w) (Carry.sharp_min (l.lane.road h w).start.slow _) i hd.1 e)⟩
  apply curvature
  intro b hb d hd j hj f k v'
  have m : Probe t x v w b j a c d f := ⟨l,short hj,hb,i,e,hd.2,v'⟩
  have r := l.mirror h m u
  exact ⟨(m.estimate hj).smooth r,((m.estimate hj).second r).trans
    (second_price (l.lower h w) (Carry.sharp_min (l.lane.road h w).start.slow _) i hd.1 e k)⟩
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.MotionSize

/-! Scalar propagation estimates with separate charges for the fixed input and the changed abscissa. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

variable {f : Rule} {Z H : Surface} {x y c b ρ τ a A B t : ℝ}

theorem triangle {m u w : ℝ} (r : |m| ≤ a) (s : |u| ≤ b) (d : |w| ≤ t) :
    |m*u+w| ≤ a*b+t := by
  refine (abs_add_le ..).trans (add_le_add ?_ d)
  rw [abs_mul]
  exact mul_le_mul r s (abs_nonneg _) ((abs_nonneg _).trans r)

theorem off_le {p : ℝ} {X : Plane} (s : |p| ≤ a) (e : |X.1| ≤ A) (v : |X.2| ≤ B) :
    |off p X| ≤ B+a*A := by
  refine (abs_sub ..).trans (add_le_add v ?_)
  rw [abs_mul]
  exact mul_le_mul s e (abs_nonneg _) ((abs_nonneg _).trans s)

theorem scalar_lin (f : Rule) (Z : Surface) (x : ℝ) (u : Plane) :
    lin f (lift Z x) (along Z x u) =
      lin f (lift Z x) (u,0) + lin Z (base x) u • lin f (lift Z x) up := by
  have e : along Z x u = (u,(0:ℝ)) + lin Z (base x) u • up := by simp [along,up]
  rw [e]; unfold lin; rw [map_add,map_smul]

theorem land_horizontal (f : Rule) (Z : Surface) (x : ℝ) :
    (land f Z x horizontal).2 =
      (lin f (lift Z x) up).1 * param Z x + (lin f (lift Z x) (horizontal,0)).1 := by
  unfold land param
  rw [scalar_lin]
  simp only [Prod.fst_add,plane_fst]
  ring

theorem side_le (h : First Z x c b) : |side Z x| ≤ b := by
  simpa [side,size,vertical] using h vertical

namespace Graph
variable (m : Graph f Z H x y)
include m

theorem param_step (n : |factor f Z H x y| ≤ a) (h : |param Z x| ≤ b)
    (d : |off (side H y) (lin f (lift Z x) (horizontal,0))| ≤ t) :
    |param H y| ≤ a*b+t := by
  rw [m.slope]
  exact triangle n h d

theorem first_step (i : Invert f Z x c ρ) (n : |(lin f (lift Z x) up).2| ≤ a)
    (h : First Z x c b)
    (d : ∀ u, |(lin f (lift Z x) (u,0)).2| ≤ t*size c u)
    (k : a*b+t ≤ A*ρ) (l : 0 ≤ A) :
    First H y c A := by
  intro v
  obtain ⟨u,rfl⟩ := i.pre v
  rw [(m.transport u).1,scalar_lin,Prod.snd_add,plane_snd,mul_comm (lin Z ..),add_comm]
  refine (triangle n (h u) (d u)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right k (size_ge c u),
    mul_le_mul_of_nonneg_left (i.valid u) l]

theorem second_step (i : Invert f Z x c ρ) (n : |factor f Z H x y| ≤ a)
    (h : Second Z x c b)
    (d : ∀ u, |off (side H y) (quad f (lift Z x) (along Z x u))| ≤ t*size c u^2)
    (k : a*b+t ≤ A*ρ^2) (l : 0 ≤ A) :
    Second H y c A := by
  intro v
  obtain ⟨u,rfl⟩ := i.pre v
  rw [(m.transport u).2]
  refine (triangle n (h u) (d u)).trans ?_
  have v := pow_le_pow_left₀ (mul_nonneg i.positive.le (size_ge c u)) (i.valid u) 2
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (size c u)),
    mul_le_mul_of_nonneg_left v l]

end Graph

theorem scalar_charge {s f u : ℝ} (e : |f| ≤ a) (h : |u| ≤ b)
    (p : |s| ≤ A) (v : a*b+A ≤ t) : |f*u+s| ≤ t := (triangle e h p).trans v

end Motion

end
end RKPilot.Physical.Finite

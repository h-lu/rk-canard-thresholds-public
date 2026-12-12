module
public import RKPilot.Finite.FlightDiff

/-! A uniformly contracting stage solver and its error estimate for inexact stages. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

def solve (a : Data ℂ) (s B : ℂ) (p : Pair) : Rates :=
  Classical.epsilon fun X => ‖X‖ ≤ 12 ∧ act a s B p X = X
def step (a : Data ℂ) (s B : ℂ) (p : Pair) := output a s p (solve a s B p)

theorem act_near (b : Params a) (l : Room s B p) (r : Room s C q) (e : p.1 = q.1)
    (h : ‖X‖ ≤ 12) (j : ‖Y‖ ≤ 12) :
    ‖act a s B p X - act a s C q Y‖ ≤
      3/10*‖X-Y‖+6/5*‖p.2-q.2‖+15*‖B-C‖ := by
  obtain ⟨x,z⟩ := p
  obtain ⟨y,u⟩ := q
  change x = y at e
  subst y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have v := mix_cap b h i
  have w := mix_cap b j i
  refine (velocity_delta (l.shift v) (r.shift w) l.slow l.attack r.attack).trans ?_
  obtain ⟨d,f⟩ := move_delta l.x l.slow v w z u
  have k : ‖mix a X i-mix a Y i‖ ≤ 103/100*‖X-Y‖ := by
    rw [mix,mix,combine_sub]; exact mix_le b _ _
  linarith only [d,f,k,norm_nonneg (X-Y)]

namespace Room
variable (l : Room s B p) (b : Params a)
include l b

theorem into (h : ‖X‖ ≤ 12) : ‖act a s B p X‖ ≤ 12 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
    velocity_le (l.shift (mix_cap b h i)) l.slow l.attack

theorem contract (h : ‖X‖ ≤ 12) (j : ‖Y‖ ≤ 12) :
    ‖act a s B p X - act a s B p Y‖ ≤ 3/10*‖X-Y‖ := by
  simpa using act_near b l l rfl h j

theorem solution : ‖solve a s B p‖ ≤ 12 ∧ act a s B p (solve a s B p) = solve a s B p := by
  let S := closedBall (0 : Rates) 12
  have mem (X : Rates) : X ∈ S ↔ ‖X‖ ≤ 12 := by simp [S,mem_closedBall]
  let F : S → S := fun X => ⟨act a s B p X.val, (mem _).mpr (l.into b ((mem _).mp X.2))⟩
  have cf : ContractingWith (3/10 : ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    change dist (act a s B p X.val) (act a s B p Y.val) ≤ ((3/10:ℝ≥0):ℝ) * dist X.val Y.val
    simpa [dist_eq_norm] using l.contract b ((mem _).mp X.2) ((mem _).mp Y.2)
  let : Nonempty S := ⟨⟨0,mem_closedBall_self (by norm_num)⟩⟩
  let u := cf.fixedPoint F
  exact Classical.epsilon_spec (show ∃ X, ‖X‖ ≤ 12 ∧ act a s B p X = X from
    ⟨u.val,(mem _).mp u.2,congrArg Subtype.val cf.fixedPoint_isFixedPt⟩)

theorem bound : ‖solve a s B p‖ ≤ 12 := (l.solution b).1
theorem fixed : act a s B p (solve a s B p) = solve a s B p := (l.solution b).2

theorem near {ε : ℝ} (r : Room s C q) (e : p.1 = q.1)
    (j : ‖Y‖ ≤ 12) (u : ‖act a s C q Y-Y‖ ≤ ε) :
    ‖solve a s B p-Y‖ ≤ 2*‖p.2-q.2‖+22*‖B-C‖+2*ε := by
  have k := act_near b l r e (l.bound b) j
  rw [l.fixed b] at k
  have m := dist_triangle (solve a s B p) (act a s C q Y) Y
  simp only [dist_eq_norm] at m
  linarith only [k,u,m,norm_nonneg (p.2-q.2),norm_nonneg (B-C),(norm_nonneg _).trans u]

theorem unique (h : ‖X‖ ≤ 12) (e : act a s B p X = X) : solve a s B p = X := by
  have k := l.near b l rfl h (show ‖act a s B p X-X‖ ≤ 0 by rw [e,sub_self,norm_zero])
  simpa [sub_eq_zero] using k

theorem step_height (u : ‖p.2‖ ≤ 2) : ‖(step a s B p).2‖ ≤ 5 :=
  (norm_add_le ..).trans ((add_le_add u (rise_le l.x l.slow (total_cap b (l.bound b)))).trans
    (by norm_num))

end Room
end Inner.Flight


end
end RKPilot.Physical.Finite

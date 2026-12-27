module
public import RKPilot.Finite.SeriesNil

/-! The mean of the translated columns is the midpoint. The stage mixes agree with the prescribed nodes times the stationary velocities. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

namespace Station
variable (z : Station n a) (u : Nil a)
include u

theorem weighted (i : Stage) (p : Poly K) :
    C a.h*move (z.advance i) p = C a.h*p :=
  nil_move_mul (by rw [as_delta,mul_left_comm,z.nil_delta u,mul_zero]) p

theorem mix {f : Stage → Poly K} {p : Poly K} (e : ∀ j, C a.h*f j = C a.h*p) (i : Stage) :
    (a.rule n).mix f i = tick a i*p := by
  rw [Rule.mix,show (a.rule n).h = C a.h from rfl,Finset.mul_sum]
  have v : ∑ j, (a.rule n).A i j = C (a.node i) := by
    rw [← u.rows]
    change ∑ j, embed (a.A i j) = embed _
    rw [map_sum]
  rw [tick,← v,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm,e,mul_comm (C a.h) ((a.rule n).A i j),mul_assoc]

theorem mix_f (i : Stage) : (a.rule n).mix z.trial.F i = tick a i*z.F :=
  mix u (fun j => z.weighted u j z.F) i

theorem mix_g (i : Stage) :
    (a.rule n).mix ((a.rule n).slow z.trial) i = tick a i*z.G := by
  apply mix u _ i
  intro j; rw [slow_trial,z.weighted u]

theorem mix_n (i : Stage) : (a.rule n).mix z.trial.U i = tick a i*z.N := by
  apply mix u _ i
  intro j
  change C a.h*((X+X)*move (z.advance j) z.F - move (z.advance j) z.G) = _
  rw [N,mul_sub,mul_left_comm,z.weighted u,z.weighted u,mul_sub,mul_left_comm]

theorem average (p : Poly K) :
    (a.rule n).mean (fun i => move (z.advance i) p) = move z.half p := by
  have j : C a.c+C a.c+(C a.c+C a.c) = 1 := by simp only [← C_add,z.unit,C_one]
  have k : z.advance 1 = z.half := by rw [as_delta]; rfl
  have e : z.advance 0 = 0 := by
    rw [as_delta,show a.node 0 = 0 from rfl,C_zero,zero_mul]
  have f : z.advance 2 = z.delta := by
    rw [as_delta,show a.node 2 = 1 from rfl,C_one,one_mul]
  simp only [Rule.mean,e,k,f,move_zero,nil_move (z.nil_half u),nil_move (z.nil2 u)]
  rw [show (a.rule n).c = C a.c from rfl,← z.half_twice]
  linear_combination (p+z.half*diff p 0)*j

theorem pace : (a.rule n).pace z.trial = move z.half z.F := z.average u z.F

theorem normal : (a.rule n).mean z.trial.U =
    (X+X)*move z.half z.F-move z.half z.G := by
  rw [← z.average u z.F,← z.average u z.G]
  simp only [Rule.mean,trial]
  ring

theorem advance_eq : (a.rule n).advance z.trial = z.delta := by
  rw [Rule.advance,z.pace u,show (a.rule n).h = C a.h from rfl,
    nil_move_mul (show C a.h*z.half = 0 from by
      rw [half,mul_left_comm,z.nil_delta u,mul_zero])]
  rfl

end Station

end Series

end
end RKPilot.Physical.Finite

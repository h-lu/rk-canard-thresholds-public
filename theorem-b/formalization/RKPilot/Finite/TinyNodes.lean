module
public import RKPilot.Finite.TinyLift

/-! Evaluation of the selected stage solution and the unmodified instantaneous velocity at zero step. -/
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
namespace Start
variable (s : Start) {k : ℂ}

def line (i : Stage) (k : ℂ) := ∑ j, (s.a.table 0).A i j • s.stages k j
def stride (i : Stage) (k : ℂ) := mix (s.a.table k) (s.stages k) i
def stageAt (i : Stage) (k : ℂ) := advance s.a.S (s.pointAt k) (s.stride i k)
def u := s.a.raw s.x s.z
def U (k : ℂ) := s.a.raw (s.X k) (s.Z k)

theorem stride_eq (i : Stage) (k : ℂ) : s.stride i k = (k*s.a.σ) • s.line i k := by
  unfold stride mix Flight.combine line
  rw [s.a.clock,s.a.same_table k]

@[simp] theorem stride_zero (i : Stage) : s.stride i 0 = 0 := by simp [stride_eq]
@[simp] theorem stage_zero (i : Stage) : s.stageAt i 0 = chart s.a.w s.x s.z := by
  simp [stageAt,advance,pointAt,rise]

theorem stage_eq (i : Stage) (h : ‖k‖ ≤ 1/10) :
    s.stages k i = velocity s.a.S (s.a.B k) (s.stageAt i k) :=
  congrFun (s.fixed h).symm i

@[simp] theorem stages_zero (i : Stage) : s.stages 0 i = s.u := by
  rw [s.stage_eq i (by norm_num),s.stage_zero]; rfl

@[simp] theorem R_zero : s.R 0 = s.u := by
  simp only [R,stages_zero,← Finset.sum_smul]
  norm_num [Fin.sum_univ_three,weights,Matrix.cons_val]

@[simp] theorem U_zero : s.U 0 = s.u := by simp [U,u]

theorem price_flat : HasDerivAt s.a.B 0 0 := by
  have i := (addP_flat s.a.q s.a.d s.a.t s.a.y).const_add (s.a.p:ℂ)
  simpa only [mul_zero,zero_div] using! (i.const_mul s.a.S).div_const (cp:ℂ)

theorem initial_flat : HasDerivAt s.initial 0 0 :=
  (addZ_flat s.a.w _ _ _ _ _).const_add _

theorem stride_deriv (i : Stage) :
    HasDerivAt (s.stride i) (s.a.node i • s.a.σ • s.u) 0 := by
  have a : DifferentiableAt ℂ (s.line i) 0 := by
    unfold line
    exact DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_const ((s.a.table 0).A i j)).smul (differentiableAt_pi.mp (s.stages_diff (k := 0) (by norm_num)) j)
  rw [funext (s.stride_eq i)]
  apply (((hasDerivAt_id' (0:ℂ)).mul_const s.a.σ).smul a.hasDerivAt).congr_deriv
  simp only [line,stages_zero,← Finset.sum_smul,Anchor.node,zero_mul,zero_smul,zero_add,one_mul]
  rw [smul_comm]

theorem X_first : HasDerivAt s.X (s.a.dx s.u) 0 := by
  simpa only [R_zero] using (s.X_jet (s.R_diff (by norm_num)).hasDerivAt).1

theorem Z_first : HasDerivAt s.Z (s.a.dz s.x s.u) 0 := by
  simpa only [R_zero] using (s.Z_jet (s.R_diff (by norm_num)).hasDerivAt).1

def vector : Pair := (s.a.S*(s.a.σ*s.u.1), 2*Flight.axis s.a.w s.x*(s.a.σ*s.u.1)-s.a.σ*s.u.2/10)

theorem end_deriv :
    HasDerivAt (fun k => chart s.a.w (s.X k) (s.Z k)) s.vector 0 := by
  refine ((s.X_first.const_mul (-(5/3)*(s.a.w.sign:ℂ))).prodMk
    (s.Z_first.const_mul (200/81:ℂ))).congr_deriv ?_
  ext
  · simp only [vector,Anchor.dx]
    have i : (s.a.w.sign:ℂ)*s.a.w.sign = 1 := by exact_mod_cast sign_sq s.a.w
    linear_combination (s.a.S*(s.a.σ*s.u.1))*i
  simp only [vector,Anchor.dz]
  ring

theorem stage_deriv (i : Stage) : HasDerivAt (s.stageAt i) (s.a.node i • s.vector) 0 := by
  have a := dfst (s.stride_deriv i)
  have b := dsnd (s.stride_deriv i)
  have c := (a.const_mul s.a.S).const_add (Flight.axis s.a.w s.x)
  have d := ((a.const_mul (2*Flight.axis s.a.w s.x)).sub (b.div_const 10)).add
    ((a.pow 2).const_mul s.a.S)
  apply (c.prodMk ((s.initial_flat.const_mul (200/81:ℂ)).add d)).congr_deriv
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,vector,stride_zero,
    Prod.fst_zero] <;> norm_num <;> ring

end Start

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.FocusLine

/-! Derivatives of the normalized remainder along the real axes and diagonals used for polarization. -/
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

open Scan
attribute [local irreducible] Data.trial
variable {t : ℝ} {x v : Point} {r : ℂ}
    {q d y z h b : ℂ → ℂ}

theorem polynomial (t : ℂ) (hq : DifferentiableAt ℂ q r) (hd : DifferentiableAt ℂ d r)
    (hy : DifferentiableAt ℂ y r) (hh : DifferentiableAt ℂ h r) (hb : DifferentiableAt ℂ b r) :
    DifferentiableAt ℂ (fun u => (spec (q u) (d u) t (h u)).height (b u) (rho*y u)) r ∧
    DifferentiableAt ℂ (fun u => rate (q u) (d u) t (y u) (h u)) r := by
  apply Data.values (hol r) (fun u => spec (q u) (d u) t (h u)) b (fun u => rho*y u)
  · exact differentiableAt_const _
  · exact hh
  · intro i j
    change DifferentiableAt ℂ (fun u => (spec (q u) (d u) t (h u)).A i j) r
    simp only [spec,setting,Data.sweep,Knobs.scheme]
    fun_prop
  · exact hb
  exact hy.const_mul _

theorem rate_diff (t : ℂ) (hq : DifferentiableAt ℂ q r) (hd : DifferentiableAt ℂ d r)
    (hy : DifferentiableAt ℂ y r) (hh : DifferentiableAt ℂ h r) :
    DifferentiableAt ℂ (fun u => rate (q u) (d u) t (y u) (h u)) r :=
  (polynomial t hq hd hy hh (differentiableAt_const (0:ℂ))).2

set_option maxRecDepth 4000 in
theorem scaled_diff (t : ℂ) (hq : DifferentiableAt ℂ q r) (hd : DifferentiableAt ℂ d r)
    (hy : DifferentiableAt ℂ y r) (hz : DifferentiableAt ℂ z r) (u : y r ≠ 0) (w : z r ≠ 0) :
    DifferentiableAt ℂ (fun i => scaled (q i) (d i) t (y i) (z i)) r := by
  have l : DifferentiableAt ℂ (fun i => z i/(80*y i)) r :=
    hz.div (hy.const_mul _) (mul_ne_zero (by norm_num) u)
  have v : DifferentiableAt ℂ (fun i => beta*z i^2/6400) r := by fun_prop
  have a := rate_diff t hq hd hy l
  have b := rate_diff t hq hd hy (differentiableAt_const (0:ℂ))
  refine ((a.sub b).div v ?_).congr_of_eventuallyEq ?_
  · exact div_ne_zero (mul_ne_zero (by norm_num [beta]) (pow_ne_zero _ w)) (by norm_num)
  filter_upwards with i
  refine (scaled.eq_1 _ _ _ _ _).trans ?_
  refine congrArg₂ (· / ·) ?_ rfl
  refine congrArg₂ (· - ·) ?_ rfl
  exact congrArg (rate (q i) (d i) t (y i)) rfl

set_option maxHeartbeats 800000 in
theorem principal_diff (t : ℂ) (hq : DifferentiableAt ℂ q r) (hd : DifferentiableAt ℂ d r)
    (hy : DifferentiableAt ℂ y r) (hz : DifferentiableAt ℂ z r) (u : y r ≠ 0) :
    DifferentiableAt ℂ (fun i => principal (q i) (d i) t (y i) (z i)) r := by
  unfold principal expansion
  fun_prop (disch := first | exact u | exact pow_ne_zero _ u)

def center (t : ℝ) (x : Point) := trial x.1.1 x.2.1 t x.1.2 x.2.2
def main (t : ℝ) (x : Point) := principal x.1.1 x.2.1 t x.1.2 x.2.2
def path (f : Point → ℝ) (x v : Point) (r : ℝ) := f (x+r • v)

namespace Line
variable (l : Line t x v)
include l

theorem strong : Cauchy.Estimate (R t x v) (1/25) (1/10^8) := by
  refine ⟨by norm_num,?_,fun _ => l.bound⟩
  intro u hu
  have j := Cauchy.disk.mp hu
  have b := (l.panel j).nz
  have k := (l.step j).1
  have f (p q : ℝ) : DifferentiableAt ℂ (along p q) u := by unfold along; fun_prop
  have fq : DifferentiableAt ℂ (Q x v) u := f _ _
  have fd : DifferentiableAt ℂ (D x v) u := f _ _
  have fy : DifferentiableAt ℂ (Y x v) u := f _ _
  have fz : DifferentiableAt ℂ (Z x v) u := f _ _
  exact ((scaled_diff t fq fd fy fz b k).sub
    (principal_diff t fq fd fy fz b)).differentiableWithinAt

omit l in
theorem mirror (t : ℝ) (x v : Point) :
    Cauchy.Mirror (R t x v) (path (center t-main t) x v) := by
  exact Eventually.of_forall fun r => by
    have coords (F : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) :
        F (Q x v r) (D x v r) t (Y x v r) (Z x v r) =
          F (x+r • v).1.1 (x+r • v).2.1 t (x+r • v).1.2 (x+r • v).2.2 := by
      simp only [Q,D,Y,Z,along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
    rw [R,path,Pi.sub_apply,center,main,Complex.ofReal_sub,trial_complex,principal_complex]
    exact congrArg₂ (· - ·) (coords scaled) (coords principal)

theorem first : |deriv (path (center t-main t) x v) 0| ≤ 25/10^8 :=
  (l.strong.first (mirror ..)).trans (by norm_num)
theorem second : |deriv (deriv (path (center t-main t) x v)) 0| ≤ 125/10^7 :=
  (l.strong.second (mirror ..)).trans (by norm_num)

end Line

end Focus

end Inner

end
end RKPilot.Physical.Finite

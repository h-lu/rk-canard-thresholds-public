module
public import RKPilot.Finite.MotionRates

/-! Admissible directions for the scan. The input hypotheses are on the elementary parameters alone. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

variable {j : ℝ → ℝ} {a b c t : ℝ}

theorem Bound.ray (h : Bound j a b c) (k : |t| ≤ 1) :
    Bound (fun u => j (u*t)) a b c := by
  have i : Jet (fun u : ℝ => u*t) 0 t 0 := by simpa using Jet.line (0:ℝ) t
  have e := (Jet.line (0:ℝ) 1).push h.smooth
  have d := (Jet.of_smooth h.smooth).unique (e.congr (by simp))
  have s := i.push h.smooth
  have u : lin j 0 t = t * lin j 0 1 := by unfold lin; conv_lhs => rw [show t = t • (1:ℝ) by simp,map_smul,smul_eq_mul]
  have v : quad j 0 t = t^2*quad j 0 1 := by
    unfold quad
    conv_lhs => rw [show t = t • (1:ℝ) by simp]
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have w : lin j 0 0 = 0 := map_zero _
  rw [w,add_zero] at s d
  apply s.bound h.value
  · rw [u,norm_mul,← d.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) k).trans h.first
  rw [v,norm_mul,← d.2.2]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (show ‖t^2‖ ≤ 1 by rw [Real.norm_eq_abs,abs_pow]; simpa using (pow_le_pow_left₀ (abs_nonneg _) k 2))).trans h.second

theorem move_axis (i : |x| ≤ a) (h : |t| ≤ b) : Bound (fun u => x+u*t) a b 1 :=
  (Jet.line x t).bound i h (by simp)

namespace Road
variable (r : Road w)

structure Mild : Prop where
  lower : 1/160 ≤ r.start.k
  table : ∀ i j, Bound (fun t => (orient (r.setup t).T w).1 i j) 2 1 1
  weights : ∀ i, Bound (fun t => (r.setup t).T.2.1 i) 1 1 1
  slow : Bound (fun t => (r.setup t).η) (1/500000) (1/100000) (1/100000)
  tilt : Bound r.p 1 1 1
  step : Bound (fun t => (r.setup t).k) (1/4) 1 1

def lineInput (D z t d v : ℝ) (a : ℝ) :=
  RK.input (r.setup (a*t)).T (r.setup (a*t)).η (r.p (a*t)) (r.setup (a*t)).k (D+a*d) (z+a*v)

namespace Mild
variable {r : Road w} (h : r.Mild)
include h

theorem line_data {d v : ℝ} (hx : x ∈ Icc 0 (2055/10000)) (hz : z ∈ inside)
    (ht : |t| ≤ 1) (hd : |d| ≤ 1) (hv : |v| ≤ 10000) :
    Stages.Data w (r.lineInput x z t d v) := by
  have g : RK.Domain r.start.w r.start.T r.start.η (r.p 0) r.start.k x z := (r.start.source (r.valid 0) hx hz).dom
  rw [show r.start.w = w from r.wing 0] at g
  have s : ContDiffAt ℝ 2 (fun a : ℝ => (r.setup (a*t)).params (r.p (a*t))) 0 := by
    have p : ContDiffAt ℝ 2 (fun t => (r.setup t).params (r.p t)) (0*t) := by simpa using r.smooth
    exact p.comp (f := fun a : ℝ => a*t) 0 (by fun_prop)
  have e : ContDiff ℝ 2 (fun a : Params × Plane => RK.input a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2) :=
    by unfold RK.input; fun_prop
  refine ⟨e.contDiffAt.comp 0 (s.prodMk (by fun_prop :
    ContDiffAt ℝ 2 (fun a : ℝ => (x+a*d,z+a*v)) 0)),?_,?_,fun i j => (h.table i j).ray ht,
    fun i => (h.weights i).ray ht,h.slow.ray ht,h.tilt.ray ht,h.step.ray ht,
    move_axis (abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2])) hd,
    move_axis (abs_le.mpr (by constructor <;> linarith only [hz.1,hz.2])) hv⟩
  · simp only [lineInput,Stages.legal,RK.input,zero_mul,add_zero]
    exact g
  simp only [lineInput,RK.input,zero_mul]
  simp_rw [abs_of_nonneg (r.start.tab.nonneg _)]
  rw [r.start.tab.order.2.1]; norm_num

theorem raw_line {d v : ℝ} (hx : x ∈ corridor) (hz : z ∈ inside)
    (ht : |t| ≤ 1) (hd : |d| ≤ 1) (hv : |v| ≤ 10000) :
    Bound (fun a : ℝ => r.raw ((base x,z)+a • ((t,d),v))) 4 (10^6) (10^25) := by
  have g := (h.line_data (Setup.wide hx) hz ht hd hv).output
  rw [r.raw_eq]
  simp only [Function.comp_apply,input,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    base,smul_eq_mul,zero_add]
  exact g

end Mild
end Road

end Motion

end
end RKPilot.Physical.Finite

module
public import RKPilot.Finite.MotionTime

/-! The differentiated bounds on the true switched step imply uniform graph bounds for every mild parameter path. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

variable {d v t : ℝ}

theorem mix_line {f g : ℝ → Plane} {r : ℝ → ℝ} (e : Bound f 3 1700000 (10^39))
    (a : Bound g 20 (3*10^6) (10^26)) (s : Bound r 1 200 (10^26)) (u : r 0 ∈ Icc 0 1) :
    Bound (fun t => f t+r t • (g t-f t)) 100 (6*10^6) (10^65) := by
  have c := (Bound.real 1 (a := 1) (by norm_num)).sub s
  have b := c.revalue (d := 1) (by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [u.1,u.2])
  have h : (fun t => f t+r t • (g t-f t)) = fun t =>
      ((1-r t)*(f t).1+r t*(g t).1,(1-r t)*(f t).2+r t*(g t).2) := by
    funext t; ext <;> simp [smul_eq_mul] <;> ring
  rw [h]
  exact (((b.mul e.fst).add (s.mul a.fst)).widen (by norm_num) (by norm_num) (by norm_num)).pair
    (((b.mul e.snd).add (s.mul a.snd)).widen (by norm_num) (by norm_num) (by norm_num))

namespace Road
variable (r : Road w)

def turnTime (x z t d v u : ℝ) : TimeData :=
  ((r.setup (u*t)).η,r.p (u*t),(r.setup (u*t)).k,x+u*d,z+u*v)

namespace Mild
variable {r : Road w} (h : r.Mild)
include h

theorem flown (hx : x ∈ fullTurn) (hz : z ∈ inside)
    (ht : |t| ≤ 1) (hd : |d| ≤ 1) (hv : |v| ≤ 10000) :
    Bound (trueFlow w ∘ r.turnTime x z t d v) 3 1700000 (10^39) := by
  have a : Flight.Inputs (fun u => (r.setup (u*t)).η) (fun u => r.p (u*t))
      (fun u => (r.setup (u*t)).k) :=
    ⟨h.slow.ray ht,h.tilt.ray ht,h.step.ray ht,
      by rw [zero_mul]; exact r.start.slow,
      by rw [zero_mul]; exact r.valid _,by rw [zero_mul]; exact r.start.step⟩
  exact Flight.time_bound (a := r.turnTime x z t d v) a
    ((move_axis (by rw [abs_le]; constructor <;> linarith only [hx.1,hx.2] : |x| ≤ 2)
      (hd.trans (by norm_num : (1:ℝ) ≤ 10000))).pair
    (move_axis (by rw [abs_le]; constructor <;> linarith only [hz.1,hz.2] : |z| ≤ 2) hv))
    (by simpa [startTime,turnTime] using hz) w

theorem mixed (hx : x ∈ fullTurn) (hz : z ∈ inside) :
    Lines r.outerStep x z := by
  intro t d v ht hd hv
  have flow := h.flown hx hz ht hd hv
  let a := fun s : ℝ => (base x,z)+s • ((t,d),v)
  let l := fun s : ℝ => gate (x+s*d)
  have e : straight r.outerStep x z t d v =ᶠ[𝓝 0] fun u =>
      trueFlow w (r.turnTime x z t d v u) +
        l u • (straight r.discrete x z t d v u-trueFlow w (r.turnTime x z t d v u)) := by
    have m : Continuous a := by unfold a; fun_prop
    have c := m.continuousAt (x := 0)
    have j : a 0 = (base x,z) := by simp [a]
    have n := c.tendsto
    rw [j] at n
    filter_upwards [n.eventually (r.outer_eq hx hz)] with u hu
    change r.outerStep (a u) = _
    rw [hu,Function.comp_apply,combined]
    have eq : methodStep w (r.input (a u)) = r.discrete (a u) := by
      have k := (r.setup (a u).1.1).methodStep_eq (r.p (a u).1.1) ((a u).1.2,(a u).2)
      rw [r.wing] at k
      exact k
    rw [eq]
    simp only [straight,flowStep,turnTime,Setup.params,input,l,a,base,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_add]
  by_cases k : x ∈ Circle.window
  · exact (mix_line flow (h.discrete_line k hz ht hd hv) (gate_bound x hd)
      (by simpa using gate_mem x)).congr e
  apply (flow.widen (by norm_num) (by norm_num) (by norm_num)).congr
  have m : Continuous (fun u : ℝ => x+u*d) := by fun_prop
  have j : ∀ᶠ u : ℝ in 𝓝 0, x+u*d ∉ Circle.window :=
    m.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds (by simpa using k))
  filter_upwards [e,j] with s es js
  have k : l s = 0 := Classical.byContradiction fun n => js (gate_window n)
  simpa only [k,zero_smul,add_zero,Function.comp_apply] using es

theorem periodic : r.PeriodicCost :=
  fun _ hx => charge h.lower (r.outer_smooth hx (r.outer_height _)) (h.mixed hx (r.outer_height _))

theorem cost : r.Cost := ⟨h.periodic,h.raw_cost⟩

end Mild
end Road

end Motion

end
end RKPilot.Physical.Finite

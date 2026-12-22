module
public import RKPilot.Finite.MotionMild

/-! Charging the derivatives of the selected stage solution along both the physical arc and the overlap. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

def straight (f : Rule) (x z t d v a : ℝ) := f ((base x,z)+a • ((t,d),v))

def Lines (f : Rule) (x z : ℝ) :=
  ∀ t d v : ℝ, |t| ≤ 1 → |d| ≤ 1 → |v| ≤ 10000 →
    Bound (straight f x z t d v) 100 (6*10^6) (10^65)

theorem curve_charge {f : Rule} {L : ℝ}
    (s : ∀ q : Domain, |q.1.1| ≤ 1 → |q.1.2| ≤ 1 → |q.2| ≤ 10000 → ‖quad f (base x,z) q‖ ≤ L)
    (u : Plane) (v : ℝ) (hv : |v| ≤ 10^4 * size scale u) :
    ‖quad f (base x,z) (u,v)‖ ≤ L*size scale u^2 := by
  obtain ⟨r,hr,hu⟩ := size_line (show 0 < scale by norm_num [scale]) u
  obtain ⟨b,hb,hv⟩ : ∃ b : ℝ, |b| ≤ 10000 ∧ v = size scale u*b := by
    rcases (size_ge scale u).eq_or_lt with g|g
    · rw [← g,mul_zero] at hv
      exact ⟨0,by norm_num,by rw [mul_zero]; exact abs_nonpos_iff.mp hv⟩
    exact ⟨v/size scale u,by rw [abs_div,abs_of_pos g,div_le_iff₀ g]; norm_num at hv ⊢; exact hv,(mul_div_cancel₀ v g.ne').symm⟩
  have n := (norm_le (show 1 ≤ scale by norm_num [scale]) r).trans hr
  have d := s (r,b) (le_trans (le_max_left ..) n) (le_trans (le_max_right ..) n) hb
  have eq : (u,v) = size scale u • (r,b) := Prod.ext hu hv
  rw [eq,quad,map_smul,map_smul,smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (size_ge _ _)]
  change size scale u * (size scale u * ‖quad f (base x,z) (r,b)‖) ≤ _
  rw [← mul_assoc,← sq,mul_comm L]
  exact mul_le_mul_of_nonneg_left d (sq_nonneg _)

theorem charge {f : Rule} {k : ℝ} (hk : 1/160 ≤ k) (c : ContDiffAt ℝ 2 f (base x,z))
    (e : Lines f x z) : Charge f k x z := by
  have j := e 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  have a : ‖lin f (base x,z) (horizontal,0)‖ ≤ 10^9*k := by
    rw [← (Jet.along c (horizontal,0)).first.deriv]
    exact j.first.trans (by linarith only [hk])
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at a
  refine ⟨a.1,a.2,fun u v hv => ?_⟩
  have s (q : Domain) (b : |q.1.1| ≤ 1) (d : |q.1.2| ≤ 1) (l : |q.2| ≤ 10000) :
      ‖quad f (base x,z) q‖ ≤ 10^65 := by
    rw [← (Jet.along c q).second.deriv]
    exact (e _ _ _ b d l).second
  suffices ‖quad f (base x,z) (u,v)‖ ≤ 10^72*k*size scale u^2 by
    simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using this
  exact (curve_charge s u v hv).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hk]) (sq_nonneg _))

namespace Road
variable (r : Road w)
def discrete (a : Domain) :=
  (r.setup a.1.1).discrete (r.p a.1.1) (a.1.2,a.2)

namespace Mild
variable {r : Road w} (h : r.Mild)
include h

theorem raw_cost : r.RawCost := by
  intro x hx
  have hz := r.inner_height (run_sub hx)
  apply charge h.lower (r.raw_smooth (run_sub hx) hz)
  exact fun _ _ _ a b c => (h.raw_line (run_sub hx) hz a b c).widen
    (by norm_num) (by norm_num) (by norm_num)

theorem discrete_line {t d v : ℝ} (hx : x ∈ Circle.window) (hz : z ∈ inside)
    (ht : |t| ≤ 1) (hd : |d| ≤ 1) (hv : |v| ≤ 10000) :
    Bound (straight r.discrete x z t d v) 20 (3*10^6) (10^26) := by
  have i : distU x ∈ Icc 0 (2055/10000) := by unfold distU width; constructor <;> linarith only [hx.1,hx.2]
  have g := (h.line_data i hz ht (d := distU d) (by
    rw [distU,abs_neg,abs_mul,abs_of_pos (show 0 < width by norm_num [width])]
    unfold width; linarith) hv).output
  let f := fun a : ℝ => r.raw ((0+a*t,distU x+a*distU d),z+a*v)
  have i : Bound f 4 (10^6) (10^25) := by
    simp only [f,zero_add,r.raw_eq,Function.comp_apply,input]
    exact g
  have e : straight r.discrete x z t d v = fun a => ((-1/width)*(f a).1,(f a).2) := by
    funext a
    simp only [straight,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      discrete,base,f,zero_add]
    rw [show distU x+a*distU d = distU (x+a*d) by unfold distU; ring]
    have j := Carry.travel_at (r.setup (a*t)) (r.p (a*t)) (distU (x+a*d)) (z+a*v)
    rw [angle_dist] at j
    exact Prod.ext (j.1.symm.trans (by unfold angle raw; simp only; ring)) j.2.symm
  rw [e]
  exact ((i.fst.scale_by (-1/width)).widen (by norm_num [width]) (by norm_num [width])
    (by norm_num [width])).pair (i.snd.widen (by norm_num) (by norm_num) (by norm_num))

end Mild
end Road

end Motion

end
end RKPilot.Physical.Finite

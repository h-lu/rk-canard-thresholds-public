module
public import RKPilot.Finite.MapPath

/-! Dependence of output height on the projected distance, allowing the hypothetical next step to pass beyond the section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

variable {D d : ℝ} {n m : ℕ}

def output (p D : ℝ) := r.rise p D (r.sheet p D)

theorem single_projection (hp : p ∈ pBox) (h : D ∈ corridor) (g : d ∈ corridor)
    (hd : d ≤ D) :
    |r.output p D-r.output p d| ≤ 6000*|r.landing p D-r.landing p d| := by
  have a := r.sheet_track hp h
  have b := r.sheet_track hp g
  have s : (r.source hp (wide h) a.high).Safe := a
  have t : (r.source hp (wide g) b.high).Safe := b
  have e := (s.close.on_graph t rfl hd (r.sheet_slope hp h g hd)).2
  rw [r.source_next,r.source_next] at e
  have c : D ∈ box 0 (1/20) := by norm_num [box,IntervalRat.mem_def]; exact h
  have f : RK.cap D ∈ box 0 5070 := by
    norm_num [box,IntervalRat.mem_def]; exact ⟨(RK.cap_pos h.1).le,RK.cap_upper h⟩
  have m := (r.source hp (wide h) a.high).k_mem
  have l := (r.source hp (wide h) a.high).η_mem
  have q : (1+r.k*(4*r.η-11/10*D))*RK.cap D+r.k*RK.lateral r.η D ∈ box 0 5200 := by
    unfold RK.lateral RK.radiusUpper RK.pad
    rw [show (10:ℝ)^5 = 100000 by norm_num,show (10:ℝ)^8 = 100000000 by norm_num,
      sq,show D^6 = D*D*D*D*D*D by ring]; flow_bound
  have j : (1+r.k*(4*r.η-11/10*D))*RK.cap D+r.k*RK.lateral r.η D ≤ 5200 :=
    q.2.trans (by norm_num [box])
  refine e.trans ((mul_le_mul_of_nonneg_right j (sub_nonneg.mpr hd)).trans ?_)
  linarith only [(r.landing_bound hp h g hd).1,hd,le_abs_self (r.landing p D-r.landing p d)]

theorem projection (hp : p ∈ pBox) (h : D ∈ corridor) (g : d ∈ corridor) :
    |r.output p D-r.output p d| ≤ 6000*|r.landing p D-r.landing p d| := by
  rcases le_total d D with a|a
  · exact r.single_projection hp h g a
  rw [abs_sub_comm,abs_sub_comm (r.landing p D)]
  exact r.single_projection hp g h a

theorem projection_error (hp : p ∈ pBox) (h : D ∈ corridor) (g : d ∈ Icc 0 (48/1000)) :
    |r.sheet p d-r.output p D| ≤ 6000*|d-r.landing p D| := by
  obtain ⟨x,hx,eq⟩ := r.landing_pre hp g
  have e := r.projection hp hx h
  change |r.output p x-r.output p D| ≤ _ at e
  have s : r.sheet p (r.landing p x) = r.output p x :=
    r.sheet_step hp hx (eq.symm ▸ g.1)
  rwa [← s,eq] at e

theorem two_parameters (hp : p ∈ pBox) (hq : q ∈ pBox) (lt : p < q) (hd : D ∈ corridor) :
    |r.landing q D-r.landing p D| ≤
        r.η*r.k*(76/100*|r.sheet q D-r.sheet p D|+r.η*(q-p)) ∧
    ∃ a ∈ Icc (1-r.k*(32/100)) (1+r.k*(4*r.η-11/10*D)),
      r.k*(6/100)*(r.η*(q-p)) ≤
        r.w.sign*(r.output q D-r.output p D-a*(r.sheet q D-r.sheet p D)) ∧
      r.w.sign*(r.output q D-r.output p D-a*(r.sheet q D-r.sheet p D)) ≤
        r.k*(31/100)*(r.η*(q-p)) := by
  have h := (r.sheet_track hp hd).high
  have g := (r.sheet_track hq hd).high
  let b := r.source hp (wide hd) h
  let m := r.source hq (wide hd) h
  let t := r.source hq (wide hd) g
  have mc : m.Close := hd.2
  obtain ⟨f,a,ha,eq⟩ := mc.vert_factor (t := t) rfl rfl
  let c : RK.Chord r.w r.T r.η r.k := ⟨b,m,q-p,(sub_pos.mpr lt).ne'⟩
  have ac : c.Attack := ⟨by change (D-D)/_ = _; simp,
    by change (r.sheet p D-r.sheet p D)/_ = _; simp,div_self (sub_pos.mpr lt).ne'⟩
  have fe : m.Fi-b.Fi = c.Fi*(q-p) := by rw [c.Fi_eq,div_mul_cancel₀ _ c.ne]
  have ze : m.Znext-b.Znext = r.k*c.V*(q-p) := by
    rw [← zero_add (r.k*c.V),← ac.ver,← c.next_eq,div_mul_cancel₀ _ c.ne]
  have u := ac.V_mem
  refine ⟨?_,a,ha,?_⟩
  · have v : r.landing q D-r.landing p D = -(r.η*r.k)*(t.Fi-b.Fi) := by
      change D-r.η*r.k*t.Fi-(D-r.η*r.k*b.Fi) = _; ring
    rw [v,abs_mul,abs_neg,abs_of_pos (mul_pos r.epos r.kpos)]
    refine mul_le_mul_of_nonneg_left ((abs_sub_le _ m.Fi _).trans (add_le_add f ?_))
      (mul_pos r.epos r.kpos).le
    rw [fe,abs_mul,abs_of_pos (sub_pos.mpr lt)]
    exact mul_le_mul_of_nonneg_right ac.Fi_mem (sub_nonneg.mpr lt.le)
  · have e : r.output q D-r.output p D-a*(r.sheet q D-r.sheet p D) = r.k*c.V*(q-p) := by
      unfold output
      rw [← r.source_next hq (wide hd) g,← r.source_next hp (wide hd) h]
      change t.Znext-b.Znext-a*(t.z-m.z) = _
      rw [← eq]; linarith only [ze]
    rw [e]
    have non := (mul_pos r.kpos (sub_pos.mpr lt)).le
    constructor <;> linarith only [mul_le_mul_of_nonneg_left u.1 non,
      mul_le_mul_of_nonneg_left u.2 non]

end Setup

end Circle

end
end RKPilot.Physical.Finite

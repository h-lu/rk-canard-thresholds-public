module
public import RKPilot.Finite.MotionSheet

/-! The vertical columns of the true mixed and raw steps and their normal multipliers. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

theorem parts {j : ℝ → Plane} {p q t : Plane} (d : Jet j p q t) :
    HasDerivAt (fun u => (j u).1) q.1 0 ∧ HasDerivAt (fun u => (j u).2) q.2 0 := by
  have e := (Jet.of_smooth d.smooth.fst).pair (Jet.of_smooth d.smooth.snd)
  have u := (e.unique d).2.1
  rw [← u]
  exact ⟨(Jet.of_smooth d.smooth.fst).first,(Jet.of_smooth d.smooth.snd).first⟩

theorem up_line (x z t : ℝ) : (base x,z) + t • up = (base x,z+t) := by simp [up]

namespace Road
variable (r : Road w)

theorem outer_up (hx : x ∈ fullTurn) (hz : z ∈ inside) :
    |(lin r.outerStep (base x,z) up).1| ≤ r.start.k*(42/10^7) ∧
    |(lin r.outerStep (base x,z) up).2| ≤ 1-25/1000*r.start.k := by
  obtain ⟨a,b⟩ := parts (Jet.along (r.outer_smooth hx hz) up)
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, z+t ∈ tube := by
    have c : Continuous (fun t : ℝ => z+t) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (c.continuousAt.preimage_mem_nhds (by simpa using tube_inner hz))
  have d (t : ℝ) (i : z+t ∈ tube) (l : 0 < t) :
      let f := r.start.advance (r.p 0)
      |(f (x,z+t)).1-(f (x,z)).1| ≤ r.start.k*(42/10^7)*t ∧
      |(f (x,z+t)).2-(f (x,z)).2| ≤ (1-25/1000*r.start.k)*t := by
    obtain ⟨s,v⟩ := r.start.estimate (r.valid 0) (r.valid 0) (X := (x,z+t)) (Y := (x,z)) i
      (inside_tube hz)
    simp only [inc,sub_self,sub_sub_sub_cancel_right,add_sub_cancel_left,abs_zero,abs_of_pos l,
      mul_zero,add_zero,zero_add] at s v
    exact ⟨by linarith only [s],v⟩
  constructor
  · apply deriv_bound a
    filter_upwards [e,self_mem_nhdsWithin] with t ht l
    rw [up_line,up_line,add_zero]; exact (d t ht l).1
  apply deriv_bound b
  filter_upwards [e,self_mem_nhdsWithin] with t ht l
  rw [up_line,up_line,add_zero]; exact (d t ht l).2

theorem outer_factor (h : x ∈ fullTurn) :
    |factor r.outerStep r.incident r.incident x (r.wrap x)| ≤ 1-19/1000*r.start.k := by
  obtain ⟨a,b⟩ := r.outer_up h (r.outer_height x)
  exact (off_le (r.outer_side (r.wrap x)) a b).trans (by linarith only [r.start.kpos])

theorem raw_up (hx : x ∈ corridor) (hz : z ∈ inside) :
    |(lin r.raw (base x,z) up).1| ≤ r.start.η*r.start.k*(76/100) ∧
    |(lin r.raw (base x,z) up).2| ≤ 1+r.start.k*(4*r.start.η-11/10*x) := by
  obtain ⟨a,b⟩ := parts (Jet.along (r.raw_smooth hx hz) up)
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, z+t ∈ tube := by
    have c : Continuous (fun t : ℝ => z+t) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (c.continuousAt.preimage_mem_nhds (by simpa using tube_inner hz))
  have d (t : ℝ) (i : z+t ∈ tube) (l : 0 < t) :
      |(r.raw (base x,z+t)).1-(r.raw (base x,z)).1| ≤ r.start.η*r.start.k*(76/100)*t ∧
      |(r.raw (base x,z+t)).2-(r.raw (base x,z)).2| ≤ (1+r.start.k*(4*r.start.η-11/10*x))*t := by
    let u := r.start.source (r.valid 0) (Setup.wide hx) hz
    let v : RK.Zone r.start.w r.start.T r.start.η r.start.k :=
      {u with z := z+t, high := ⟨by linarith only [i.1],i.2⟩}
    have j : u.Close := hx.2
    obtain ⟨m,q,h,f⟩ := j.vert_factor (t := v) rfl rfl
    have s : v.z-u.z = t := add_sub_cancel_left z t
    rw [s,abs_of_pos l] at m
    rw [s] at f
    constructor
    · change |(x-r.start.η*r.start.k*v.Fi)-(x-r.start.η*r.start.k*u.Fi)| ≤ _
      rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (mul_pos r.start.epos r.start.kpos),
        abs_sub_comm, mul_assoc _ (76/100)]
      exact mul_le_mul_of_nonneg_left m (mul_pos r.start.epos r.start.kpos).le
    change |r.start.rise (r.p 0) x (z+t)-r.start.rise (r.p 0) x z| ≤ _
    have g : r.start.rise (r.p 0) x (z+t) = v.Znext := by
      have ctl : r.start.rise (r.p 0) x (z+t) = v.z + r.start.k*v.Gi - 2*x*r.start.k*v.Fi +
          r.start.η*r.start.k*r.start.k*v.Fi*v.Fi := by
        have h : (RK.mean r.start.w r.start.T r.start.η (r.p 0) r.start.k x (z+t)).2 / 30 = v.Gi := by
          simp only [RK.Zone.Gi,RK.avg,RK.Zone.G,RK.mean,RK.Zone.X,RK.product,RK.sumRow,Finset.sum_div,mul_div_assoc]
          rfl
        simp only [Setup.rise,RK.nextZ,RK.excess,mul_div_assoc,h]
        rfl
      rw [ctl]
      change v.z+r.start.k*v.Gi-2*v.D*r.start.k*v.Fi+_ = _
      rw [RK.Zone.Znext,RK.Zone.value]; ring
    rw [g,← r.start.source_next (r.valid 0) (Setup.wide hx) hz]
    change |v.Znext-u.Znext| ≤ _
    rw [f,abs_mul,abs_of_pos l,abs_of_nonneg (show 0 ≤ q by linarith only [h.1,r.start.step.2])]
    exact mul_le_mul_of_nonneg_right h.2 l.le
  constructor
  · apply deriv_bound a
    filter_upwards [e,self_mem_nhdsWithin] with t ht l
    rw [up_line,up_line,add_zero]; exact (d t ht l).1
  apply deriv_bound b
  filter_upwards [e,self_mem_nhdsWithin] with t ht l
  rw [up_line,up_line,add_zero]; exact (d t ht l).2

end Road

end Motion

end
end RKPilot.Physical.Finite

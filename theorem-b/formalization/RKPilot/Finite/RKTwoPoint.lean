module
public import RKPilot.Finite.RKHorizontal

/-! Order and slope estimates for a pair of points on the incoming graph. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Zone
variable {w : Wing} {T : Method} {η k : ℝ} (r : Zone w T η k)

variable {r} {t : Zone w T η k}

theorem Close.vert_factor (hr : r.Close) (p : r.p = t.p) (d : r.D = t.D) :
    |t.Fi-r.Fi| ≤ 76/100*|t.z-r.z| ∧
    ∃ a ∈ Icc (1-k*(32/100)) (1+k*(4*η-11/10*r.D)), t.Znext-r.Znext = a*(t.z-r.z) := by
  by_cases e : t.z = r.z
  · rw [t.same p.symm d.symm e]
    refine ⟨by simp,_,⟨le_rfl,?_⟩,by simp⟩
    have v : -(32/100) ≤ 4*η-11/10*r.D := by linarith [r.slow.1,show r.D ≤ 1/20 from hr]
    linarith only [mul_le_mul_of_nonneg_left v r.step.1]
  let c : Chord w T η k := ⟨r,t,t.z-r.z,sub_ne_zero.mpr e⟩
  have x : c.D = 0 := by change (t.D-r.D)/_ = _; simp [d]
  have y : c.z = 1 := div_self (sub_ne_zero.mpr e)
  have a : c.p = 0 := by change (t.p-r.p)/_ = _; simp [p]
  have sm : c.Small := by constructor <;> norm_num [x,y,a,box,IntervalRat.mem_def]
  have m := sm.Fi_vertical x
  norm_num [box,IntervalRat.mem_def] at m
  have b := sm.close_z x y hr
  refine ⟨?_,1+k*c.V,⟨?_,?_⟩,?_⟩
  · have q : t.Fi-r.Fi = c.Fi*(t.z-r.z) := by rw [c.Fi_eq,div_mul_cancel₀ _ c.ne]
    rw [q,abs_mul,show (76:ℝ)/100 = 19/25 by norm_num]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr m) (abs_nonneg _)
  · linarith only [mul_le_mul_of_nonneg_left b.1 r.step.1]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b.2 r.step.1)
  · rw [← y,← c.next_eq,div_mul_cancel₀ _ c.ne]

theorem Close.horiz_delta (hr : r.Close) (ht : t.Safe) (p : r.p = t.p) (d : t.D ≤ r.D)
    (z : r.z = t.z) :
    |t.Fi-r.Fi| ≤ 12*(r.D-t.D) ∧
    |t.Znext-r.Znext| ≤ k*lateral η r.D*(r.D-t.D) := by
  rcases d.eq_or_lt with e|e
  · rw [r.same p e.symm z]; simp
  let c : Chord w T η k := ⟨r,t,t.D-r.D,sub_ne_zero.mpr e.ne⟩
  have x : c.D = 1 := div_self (sub_ne_zero.mpr e.ne)
  have y : c.z = 0 := by change (t.z-r.z)/_ = _; simp [z]
  have a : c.p = 0 := by change (t.p-r.p)/_ = _; simp [p]
  have sm : c.Small := by constructor <;> norm_num [x,y,a,box,IntervalRat.mem_def]
  have m := sm.Fi_bound
  norm_num [box,IntervalRat.mem_def] at m
  have b := Chord.lateral_bound sm x hr ht d
  have q : t.Fi-r.Fi = c.Fi*(t.D-r.D) := by rw [c.Fi_eq,div_mul_cancel₀ _ c.ne]
  have s : t.Znext-r.Znext = (c.z+k*c.V)*(t.D-r.D) := by
    rw [← c.next_eq,div_mul_cancel₀ _ c.ne]
  rw [q,s,y,zero_add,abs_mul,abs_mul (k*c.V),abs_mul k,abs_of_nonneg r.step.1,
      abs_sub_comm t.D,abs_of_nonneg (sub_nonneg.mpr d)]
  exact ⟨mul_le_mul_of_nonneg_right (abs_le.mpr m) (sub_nonneg.mpr d),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b r.step.1) (sub_nonneg.mpr d)⟩

theorem Close.on_graph (hr : r.Close) (ht : t.Safe) (p : r.p = t.p) (d : t.D ≤ r.D)
    (z : |r.z-t.z| ≤ cap r.D*(r.D-t.D)) :
    |r.Fi-t.Fi| ≤ (12+76/100*cap r.D)*(r.D-t.D) ∧
    |r.Znext-t.Znext| ≤ ((1+k*(4*η-11/10*r.D))*cap r.D+k*lateral η r.D)*(r.D-t.D) := by
  let m : Zone w T η k := {r with z := t.z, high := t.high}
  have h : m.Close := hr
  obtain ⟨f,a,ha,eq⟩ := h.vert_factor (t := r) rfl rfl
  obtain ⟨g,v⟩ := h.horiz_delta ht p d rfl
  rw [abs_sub_comm] at g v
  change |r.Fi-m.Fi| ≤ 76/100*|r.z-t.z| at f
  have e : |r.Znext-m.Znext| ≤ (1+k*(4*η-11/10*r.D))*(cap r.D*(r.D-t.D)) := by
    have ap : 0 ≤ a := by linarith only [ha.1,r.step.2]
    rw [eq,abs_mul,abs_of_nonneg ap]
    exact mul_le_mul ha.2 z (abs_nonneg _) (ap.trans ha.2)
  constructor
  · refine (abs_sub_le _ m.Fi _).trans ?_
    change |m.Fi-t.Fi| ≤ 12*(r.D-t.D) at g
    linarith only [g,f,z]
  · refine (abs_sub_le _ m.Znext _).trans ?_
    change |m.Znext-t.Znext| ≤ k*lateral η r.D*(r.D-t.D) at v
    linarith only [v,e]

theorem Safe.two_point (hr : r.Safe) (ht : t.Safe) (p : r.p = t.p) (d : t.D ≤ r.D)
    (z : |r.z-t.z| ≤ cap r.D*(r.D-t.D)) (he : η ∈ slowBox) (hk : k ∈ stepRange) :
    98/100*(r.D-t.D) ≤ r.Dnext-t.Dnext ∧
    (0 ≤ r.Dnext → |r.Znext-t.Znext| ≤ cap r.Dnext*(r.Dnext-t.Dnext)) := by
  obtain ⟨f,e⟩ := hr.close.on_graph ht p d z
  have m := sub_nonneg.mpr d
  have g : compression η k r.D*(r.D-t.D) ≤ r.Dnext-t.Dnext := by
    unfold compression Dnext
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp f).2 (mul_nonneg r.slow.1.le hk.1.le)]
  refine ⟨(mul_le_mul_of_nonneg_right (compression_mem hr.loc r.slow hk).1 m).trans g,?_⟩
  intro h
  have c := cone_step hr.loc he r.slow.2 hk hr.speed hr.near_speed (d := r.Dnext) rfl h
  refine e.trans ((mul_le_mul_of_nonneg_right c m).trans ?_)
  rw [mul_comm (compression ..),mul_assoc]
  exact mul_le_mul_of_nonneg_left g (cap_pos h).le

end Zone

end RK
end
end RKPilot.Physical.Finite

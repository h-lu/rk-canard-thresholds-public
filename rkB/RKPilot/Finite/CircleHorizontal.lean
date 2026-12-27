module
public import RKPilot.Finite.CircleMixDiff

/-! Gluing the estimates through both ends of the switching region and across the periodic seam. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

private theorem join {x y z L : ℝ} {f : ℝ → ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (a : |f x-f y| ≤ L*|x-y|) (b : |f y-f z| ≤ L*|y-z|) : |f x-f z| ≤ L*|x-z| := by
  refine (abs_sub_le ..).trans ((add_le_add a b).trans_eq ?_)
  rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonpos (sub_nonpos.mpr hyz),
    abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyz))]
  ring

theorem glue_window {f : ℝ → ℝ} {L : ℝ}
    (outer : ∀ x y, gate x = 0 → gate y = 0 → |f x-f y| ≤ L*|x-y|)
    (inner : ∀ x y, x ∈ window → y ∈ window → x ≤ y → |f x-f y| ≤ L*|x-y|)
    (x y : ℝ) : |f x-f y| ≤ L*|x-y| := by
  have xl := gate_off (x := -54/100) (.inl le_rfl)
  have xr := gate_off (x := -95/1000) (.inr le_rfl)
  have gt (a b) (hab : a ≤ b) : |f a - f b| ≤ L * |a-b| := by
    by_cases ha : gate a = 0
    · by_cases hb : gate b = 0
      · exact outer _ _ ha hb
      have g := gate_window hb
      rcases le_total a (-54/100) with h | h
      · exact join h g.1 (outer _ _ ha xl)
          (inner _ _ ⟨le_rfl,by norm_num⟩ g g.1)
      · exact inner _ _ ⟨h,hab.trans g.2⟩ g hab
    · have g := gate_window ha
      rcases le_total b (-95/1000) with h|h
      · exact inner _ _ g ⟨g.1.trans hab,h⟩ hab
      exact join g.2 h (inner _ _ g ⟨by norm_num,le_rfl⟩ g.2)
        (outer _ _ xr (gate_off (.inr h)))
  rcases le_total x y with a|a
  · exact gt x y a
  rw [abs_sub_comm,abs_sub_comm x]
  exact gt y x a

theorem glue_period {f : ℝ → ℝ} {L : ℝ} (l : 0 ≤ L) (e : f (-1) = f 1)
    (lip : ∀ x y, |f x-f y| ≤ L*|x-y|) (x y : ℝ) :
    |f (phase x)-f (phase y)| ≤ L*|x-y| := by
  have gt (a b) (hab : a ≤ b) : |f (phase a)-f (phase b)| ≤ L*|a-b| := by
    have h : ⌊(a+1)/2⌋ ≤ ⌊(b+1)/2⌋ := Int.floor_mono (by linarith)
    rcases h.eq_or_lt with g|g
    · have e : phase a - phase b = a-b := by unfold phase; rw [g]; ring
      exact (lip _ _).trans_eq (by rw [e])
    have u : (⌊(a+1)/2⌋ : ℝ)+1 ≤ ⌊(b+1)/2⌋ := by exact_mod_cast Int.add_one_le_of_lt g
    have p := lip (phase a) 1
    have q := lip (-1) (phase b)
    rw [e] at q
    refine (abs_sub_le ..).trans ((add_le_add p q).trans ?_)
    rw [← mul_add,abs_of_nonpos (sub_nonpos.mpr (phase_in a).2.le),
      abs_of_nonpos (sub_nonpos.mpr (phase_in b).1),abs_of_nonpos (sub_nonpos.mpr hab)]
    exact mul_le_mul_of_nonneg_left (by unfold phase; linarith only [u]) l
  rcases le_total x y with h|h
  · exact gt _ _ h
  rw [abs_sub_comm,abs_sub_comm x]
  exact gt _ _ h

namespace Setup
variable (r : Setup) {x y z v p q : ℝ}

theorem mix_x (hp : p ∈ pBox) (hz : z ∈ tube) (x y : ℝ) :
    |inc (x,z) (r.mix p (x,z)) - inc (y,z) (r.mix p (y,z))| ≤ (r.k*(1/1000))*|x-y| ∧
    |(r.mix p (x,z)).2 - (r.mix p (y,z)).2| ≤ (r.k*22)*|x-y| := by
  have out (x y : ℝ) (u : gate x = 0) (v : gate y = 0) :
      |inc (x,z) (r.mix p (x,z)) - inc (y,z) (r.mix p (y,z))| ≤ (r.k*(1/1000))*|x-y| ∧
      |(r.mix p (x,z)).2 - (r.mix p (y,z)).2| ≤ (r.k*22)*|x-y| := by
    obtain ⟨a,b⟩ := arrive_diff r.w r.slow hp hp r.step (X := (x,z)) (Y := (y,z)) hz hz
    simp only [sub_self,abs_zero,mul_zero,add_zero,zero_add] at a b
    rw [r.mix_inactive p (X := (x,z)) u,r.mix_inactive p (X := (y,z)) v]
    have k := mul_nonneg r.kpos.le (abs_nonneg (x-y))
    exact ⟨a.trans (by linarith only [k]),b.trans (by linarith only [k])⟩
  constructor
  · exact glue_window (f := fun t => inc (t,z) (r.mix p (t,z))) (fun _ _ a b => (out _ _ a b).1)
      (fun _ _ a b l => by rw [mul_assoc]; exact (r.mix_window hp a b hz l).1) x y
  · exact glue_window (f := fun t => (r.mix p (t,z)).2) (fun _ _ a b => (out _ _ a b).2)
      (fun _ _ a b l => by rw [mul_assoc]; exact (r.mix_window hp a b hz l).2) x y

theorem outer_same (hp : p ∈ pBox) (hz : z ∈ tube)
    (hx : x ≤ -64/100 ∨ -5/100 ≤ x) (hy : y ≤ -64/100 ∨ -5/100 ≤ y) :
    inc (x,z) (r.mix p (x,z)) = inc (y,z) (r.mix p (y,z)) ∧
    (r.mix p (x,z)).2 = (r.mix p (y,z)).2 := by
  let f := path r.w r.η p r.k (x,z)
  let g := path r.w r.η p r.k (y,z)
  have a : Journey r.w r.η p r.k (x,z) f := journey r.w r.slow hp r.step hz
  have b : Journey r.w r.η p r.k (y,z) g := journey r.w r.slow hp r.step hz
  have ea : gate x = 0 := gate_off (by rcases hx with h|h <;> [left; right] <;> linarith)
  have eb : gate y = 0 := gate_off (by rcases hy with h|h <;> [left; right] <;> linarith)
  rw [r.mix_inactive p (X := (x,z)) ea,r.mix_inactive p (X := (y,z)) eb]
  have off {u t : ℝ} (h : u ≤ -64/100 ∨ -5/100 ≤ u)
      (d : |t-u| ≤ 6/10^6) : weight t = 0 := by
    apply weight_off
    rcases h with h|h
    · left; linarith [(abs_le.mp d).2]
    · right; linarith [(abs_le.mp d).1]
  have m (t) (ht : t ∈ Icc 0 r.k) := off hx (a.short r.slow r.step ht)
  have n (t) (ht : t ∈ Icc 0 r.k) := off hy (b.short r.slow r.step ht)
  have kt := right_mem_Icc.mpr r.kpos.le
  constructor
  · have h (t) (ht : t ∈ Icc 0 r.k) :
        HasDerivWithinAt (fun t => (f t).1-(g t).1) 0 (Icc 0 r.k) t := by
      have d := (flight_x a.law ht).sub (flight_x b.law ht)
      simpa only [velocity,base,active,unused,m t ht,n t ht,zero_mul,zero_div,sub_self] using! d
    have c := displacement_bound (v := fun _ => 0) h (A := 0) (by simp) kt
    simp only [a.start,b.start,zero_mul,abs_nonpos_iff] at c
    change (f r.k).1-x = (g r.k).1-y
    linarith
  · have g' (t) (ht : t ∈ Icc 0 r.k) : |(f t).1-(g t).1| ≤ |x-y|+1 := by
      have a' := a.short r.slow r.step ht
      have b' := b.short r.slow r.step ht
      dsimp only at a' b'
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp a').1,(abs_le.mp a').2,
        (abs_le.mp b').1,(abs_le.mp b').2,le_abs_self (x-y),neg_le_abs (x-y)]
    have v := along_vertical r.w r.slow hp r.step a b g' (A := 0) le_rfl (by
      intro t ht
      simp only [vertical_gap,m t ht,n t ht,zero_mul,sub_self,abs_zero,le_refl]) kt
    simpa only [sub_self,abs_zero,mul_zero,zero_mul,add_zero,abs_nonpos_iff,sub_eq_zero]
      using! v

end Setup

end Circle

end
end RKPilot.Physical.Finite

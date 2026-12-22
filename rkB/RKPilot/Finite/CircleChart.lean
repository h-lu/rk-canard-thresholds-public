module
public import RKPilot.Finite.CirclePath

/-! Agreement with the original time-step predicates, also for arbitrary competing flights and in the seam charts. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def unscale (a : ℝ) (X : Plane) := (X.1,X.2/a)
def scale (a : ℝ) (X : Plane) := (X.1,a*X.2)
def outside (x : ℝ) := x ≤ -63/100 ∨ -6/100 ≤ x
abbrev sheet := Icc (-103/100:ℝ) (103/100)

variable {w : Wing} {a η p k x : ℝ} {X : Plane}

theorem scale_unscale (ha : 0 < a) (X : Plane) : scale a (unscale a X) = X := by
  simp [scale,unscale,mul_div_cancel₀ _ ha.ne']
theorem unscale_scale (ha : 0 < a) (X : Plane) : unscale a (scale a X) = X := by
  simp [scale,unscale,mul_div_cancel_left₀ _ ha.ne']

theorem phase_sheet (hx : x ∈ sheet) :
    phase x = x ∨ (outside x ∧ outside (phase x)) := by
  by_cases a : x < -1
  · have h : x+2 ∈ Ico (-1) 1 := ⟨by linarith [hx.1],by linarith⟩
    right
    rw [← phase_two x,phase_on h]
    exact ⟨Or.inl (by linarith),Or.inr (by linarith [hx.1])⟩
  by_cases b : 1 ≤ x
  · have h : x-2 ∈ Ico (-1) 1 := ⟨by linarith,by linarith [hx.2]⟩
    have u := phase_two (x-2)
    rw [sub_add_cancel,phase_on h] at u
    right
    rw [u]
    exact ⟨Or.inr (by linarith),Or.inl (by linarith [hx.2])⟩
  exact Or.inl (phase_on ⟨not_lt.mp a,not_le.mp b⟩)

theorem completed_eq (w : Wing) (η a : ℝ) (hx : X.1 ∈ sheet) :
    completedField w η a X = weight X.1 • inwardField w η a X +
      unused X.1 • ((35/100)*η, -(X.2-15/100)/2) := by
  rw [completedField,chi_eq,unused]
  rcases phase_sheet hx with h|⟨h,h'⟩
  · rw [h]
  · rw [weight_off h,weight_off h',zero_smul,zero_smul]

theorem raw_smooth (w : Wing) (η : ℝ) (_ha : 0 < a) (hx : X.1 ∈ sheet) :
    ContDiffAt ℝ ∞ (inwardField w η a) X := by
  have h : b + sourceU w X.1 ≠ 0 := by
    cases w <;> norm_num [b,sourceU,Wing.sign,u,width] <;> linarith [hx.1,hx.2]
  unfold inwardField response prey sourceU
  fun_prop (disch := exact h)

theorem completed_smooth (w : Wing) (η : ℝ) (ha : 0 < a)
    (hx : X.1 ∈ Ioo (-103/100) (103/100)) :
    ContDiffAt ℝ ∞ (completedField w η a) X := by
  have g : ContDiff ℝ ∞ weight := by unfold weight; fun_prop
  have m := raw_smooth w η ha (Ioo_subset_Icc_self hx)
  have c : ContDiffAt ℝ ∞ (fun X : Plane => weight X.1 • inwardField w η a X +
      unused X.1 • ((35/100)*η, -(X.2-15/100)/2)) X := by unfold unused; fun_prop
  apply c.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hx)] with y hy
  exact completed_eq w η a (Ioo_subset_Icc_self hy)

theorem velocity_chart (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : X.1 ∈ sheet) :
    unscale (chartAttack η p) (velocity w η p X) =
      completedField w η (chartAttack η p) (unscale (chartAttack η p) X) := by
  have ha := a_pos he hp
  obtain ⟨h₁,h₂⟩ := chart_velocity w he hp X.1 (X.2/chartAttack η p)
  rw [mul_div_cancel₀ _ ha.ne'] at h₁ h₂
  have eq : base w (phase X.1) X.2 = base w X.1 X.2 ∧
      vertical w η p (phase X.1) X.2 = vertical w η p X.1 X.2 := by
    rcases phase_sheet hx with h|⟨h,h'⟩
    · simp only [h,and_self]
    · simp only [base,active,unused,vertical_gap,weight_off h,weight_off h',zero_mul]
      trivial
  rw [eq.1] at h₁
  rw [eq.2] at h₂
  exact Prod.ext h₁.symm (by
    change vertical w η p X.1 X.2 / chartAttack η p = _
    rw [← h₂,mul_div_cancel_left₀ _ ha.ne']; rfl)

theorem raw_on (w : Wing) (η a : ℝ) (hx : X.1 ∈ plateau) :
    completedField w η a X = inwardField w η a X := by
  rw [completed_eq w η a (X := X) ⟨by linarith [hx.1],by linarith [hx.2]⟩,
    unused,on_plateau hx,one_smul,sub_self,zero_smul,add_zero]

theorem timeStep_unscaled (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hk : k ∈ stepRange) (hx : X.1 ∈ patch) (hz : X.2 ∈ tube) (F : Plane → Plane)
    (which : F = completedField w η (chartAttack η p) ∨
      F = inwardField w η (chartAttack η p) ∧ X.1 ∈ window) (Y : Plane) :
    timeStep F k (unscale (chartAttack η p) X) Y ↔
      Y = unscale (chartAttack η p) (arrive w η p k X) := by
  let γ := path w η p k X
  let σ := fun t => unscale (chartAttack η p) (γ t)
  have j : Journey w η p k X γ := journey w he hp hk hz
  have hs : σ 0 = unscale (chartAttack η p) X := by simp only [σ,j.start]
  have h (t) (ht : t ∈ Icc 0 k) : (γ t).1 ∈ Ioo (-103/100) (103/100) := by
    have b := abs_le.mp (j.short he hk ht)
    constructor <;> linarith [b.1,b.2,hx.1,hx.2]
  have eq (t) (ht : t ∈ Icc 0 k) :
      F (σ t) = unscale (chartAttack η p) (velocity w η p (γ t)) := by
    rw [velocity_chart w he hp (Ioo_subset_Icc_self (h t ht))]
    rcases which with rfl|⟨rfl,hw⟩
    · rfl
    · exact (raw_on w η _ (X := σ t) (j.on_plateau he hk hw ht)).symm
  have law : flight F k σ := by
    refine ⟨hk.1.le,fun t ht => ?_⟩
    rw [eq t ht]
    exact (flight_x j.law ht).prodMk ((flight_z j.law ht).div_const _)
  have reg (t) (ht : t ∈ Icc 0 k) : ContDiffAt ℝ 1 F (σ t) := by
    rcases which with rfl|⟨rfl,_⟩
    · exact (completed_smooth w η (a_pos he hp) (X := σ t) (h t ht)).of_le (by decide)
    · exact (raw_smooth w η (a_pos he hp) (X := σ t) (Ioo_subset_Icc_self (h t ht))).of_le
        (by decide)
  constructor
  · rintro ⟨τ,g,h₀,rfl⟩
    exact (flight_unique law g (hs.trans h₀.symm) reg (right_mem_Icc.mpr hk.1.le)).symm
  · rintro rfl
    exact ⟨σ,law,hs,rfl⟩

end Circle

end
end RKPilot.Physical.Finite

module
public import RKPilot.GeneralTableau.AdmissionMapCover

/-! The extra inward step from the terminal cell is not itself a
retained edge. Use a uniform ambient increment secant, and the
crossing seam with strict drift slack, rather than an orbit identity
outside the range of the retained graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit
noncomputable section

theorem clipped_last_cell {n : ℕ} {T : Table n} {V : Plane→Plane}
    {w : Wing} {d h B K cap ν : ℝ} {p q top bottom : Plane}
    (box : AdmissionStageBox (oriented T w) V d h B K) (hp : 0<h) (νp : 0<ν)
    (cap1 : 1≤cap) (small : 2*h*B*K*cap≤1/48)
    (room : ‖p‖≤d/2) (topRoom : ‖top‖≤d/2)
    (order : radius w p≤radius w top) (near : radius w top-radius w p≤3*(h*ν))
    (secant : ‖p-top‖≤cap*|radius w p-radius w top|)
    (crossing : radius w bottom≤0)
    (topDrift : radius w top-radius w bottom∈Icc (h*ν/8) (9/4*(h*ν)))
    (edge : branch (oriented T w) V (ball 0 d) w.sign h top bottom)
    (br : branch (oriented T w) V (ball 0 d) w.sign h p q) :
    radius w p-radius w q∈Icc (h*ν/16) (3*(h*ν)) ∧
      (0≤radius w q → p=top ∧ q=bottom) := by
  let Δ := radius w top-radius w p
  let α := 2*h*B*K*cap
  have Δ0 : 0≤Δ := sub_nonneg.mpr order
  have α0 : 0≤α := by
    have := box.table_bound
    have := box.field_bound
    positivity
  have αsmall : α≤1/48 := small
  have sec : ‖p-top‖≤cap*Δ := by
    rwa [abs_sub_comm,abs_of_nonneg Δ0] at secant
  have sgn : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have inc := box.increment room topRoom sgn br edge
  have diff : |(radius w p-radius w q)-(radius w top-radius w bottom)|≤α*Δ := by
    apply (radius_increment_dist w p q top bottom).trans
    exact inc.trans ((mul_le_mul_of_nonneg_left sec (by
      have := box.table_bound
      have := box.field_bound
      positivity : 0≤2*h*B*K)).trans_eq (by dsimp [α]; ring))
  have budget : α*Δ≤h*ν/16 := by
    calc
      _ ≤ (1/48)*Δ := mul_le_mul_of_nonneg_right αsmall Δ0
      _ ≤ (1/48)*(3*(h*ν)) := mul_le_mul_of_nonneg_left near (by norm_num)
      _ = _ := by ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [(abs_le.mp (diff.trans budget)).1,topDrift.1]
  · linarith only [(abs_le.mp (diff.trans budget)).2,topDrift.2,mul_pos hp νp]
  · intro contained
    have equal : Δ=0 := by
      have lower := (abs_le.mp diff).1
      have upper := mul_le_mul_of_nonneg_right αsmall Δ0
      dsimp [Δ] at lower upper Δ0
      linarith only [lower,upper,Δ0,crossing,contained]
    have peq : p=top := by
      rw [equal,mul_zero] at sec
      exact sub_eq_zero.mp (norm_le_zero_iff.mp sec)
    subst p
    have same : ‖(q-top)-(bottom-top)‖≤0 := by
      simpa using inc
    exact ⟨rfl,sub_left_inj.mp (sub_eq_zero.mp (norm_le_zero_iff.mp same))⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

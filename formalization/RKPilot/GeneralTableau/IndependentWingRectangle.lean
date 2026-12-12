module
public import RKPilot.GeneralTableau.IndependentWingRoots

/-! All supplementary estimates for independent admission use upper
faces chosen before the individual radius and step. The shrinking
argument treats the Gaussian term as absolute. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical FlowLimit NumericRoot
noncomputable section

theorem admission_step_rectangle {U : Uniform} {B K Kf H₀ : ℝ}
    (valid : U.valid) (B1 : 1≤B) (K1 : 1≤K) (Kf0 : 0≤Kf) (Hp : 0<H₀) :
    ∃ H∈Ioc 0 H₀, ∀ h∈Ioc 0 H,
      AdmissionStepSmall U B K h ∧ h*mapTransportLoss U B K Kf≤1/2 ∧ h*U.δ≤1 := by
  have B0 := zero_le_one.trans B1
  have K0 := zero_le_one.trans K1
  have loss0 := map_loss_nonneg U valid B0 K0 Kf0
  have lo := valid.2.2.2.1
  have hi := valid.2.2.2.2.1
  have δp := valid.1
  let A := 1+B*K+2*B^2*K+2*B^2*K*(admittedFastBudget U K+K)/U.driftLo+
    2*B^2*K*(1+K)+B*K/U.δ+mapTransportLoss U B K Kf+U.δ
  have a₂ : 0≤B*K := by positivity
  have a₃ : 0≤2*B^2*K := by positivity
  have a₄ : 0≤2*B^2*K*(admittedFastBudget U K+K)/U.driftLo := by unfold admittedFastBudget; positivity
  have a₅ : 0≤2*B^2*K*(1+K) := by positivity
  have a₆ : 0≤B*K/U.δ := by positivity
  have a1 : 1≤A := by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp]
  have ap : 0<A := zero_lt_one.trans_le a1
  let H := min H₀ (1/(4*A))
  refine ⟨H,⟨lt_min Hp (by positivity),min_le_left ..⟩,?_⟩
  intro h hh
  have q := (le_div_iff₀ (by positivity : 0<4*A)).mp (hh.2.trans (min_le_right ..))
  have ha : h*A≤1/4 := by nlinarith only [q]
  have test (u : ℝ) (hu : u≤A) : h*u≤1/4 :=
    (mul_le_mul_of_nonneg_left hu hh.1.le).trans ha
  have f₁ := test 1 a1
  have f₂ := test (B*K) (by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp])
  have f₃ := test (2*B^2*K) (by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp])
  have f₄ := test (2*B^2*K*(admittedFastBudget U K+K)/U.driftLo) (by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp])
  have f₅ := test (2*B^2*K*(1+K)) (by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp])
  have f₆ := test (B*K/U.δ) (by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp])
  have f₇ := test (mapTransportLoss U B K Kf) (by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp])
  have f₈ := test U.δ (by dsimp [A]; linarith only [a₂,a₃,a₄,a₅,a₆,loss0,δp])
  refine ⟨⟨hh.1,by linarith only [f₁],by linarith only [f₂],by nlinarith only [f₃],?_,?_,?_⟩,
    by nlinarith only [f₇],by linarith only [f₈]⟩
  · rw [← mul_div_assoc] at f₄
    nlinarith only [(div_le_iff₀ lo).mp f₄]
  · nlinarith only [f₅]
  · rw [← mul_div_assoc] at f₆
    nlinarith only [(div_le_iff₀ δp).mp f₆]

/-- The radius cutoff controls the detuning interpolation, a uniform
root bracket, and the physical room of the comparison prefix. -/
theorem admission_radius_rectangle {U : Uniform} {R₀ Q κ c CW Bll : ℝ}
    (valid : U.valid) (Rp : 0<R₀) (Q0 : 0≤Q) (kp : 0<κ) (cp : 0<c)
    (CWp : 0<CW) (Bll0 : 0≤Bll) :
    ∃ R∈Ioc 0 (R₀/2), ∀ r∈Ioc 0 R,
      r≤1 ∧ r≤U.δ/12 ∧ 2*r^4≤U.Lhi-U.Llo ∧
      Q*Real.exp (-κ/r^2)<c*CW*r^4 ∧
      2*(Q*Real.exp (-κ/r^2))/r^4+(2*U.graphBound+2*Bll*r^3)*r^4≤(c/2)*r^3 := by
  let E := 24*Q/κ^4
  let B := 2*U.graphBound+2*Bll
  have E0 : 0≤E := by dsimp [E]; positivity
  have B0 : 0≤B := by dsimp [B]; have := valid.2.2.1; positivity
  let R := min (R₀/2) (min 1 (min (U.δ/12) (min ((U.Lhi-U.Llo)/2)
    (min (c*CW/(2*(E+1))) (c/(2*(2*E+B+1)))))))
  have rpos : 0<R := by
    unfold R
    have := sub_pos.mpr valid.2.1
    have := valid.1
    positivity
  refine ⟨R,⟨rpos,min_le_left ..⟩,?_⟩
  intro r hr
  obtain ⟨_,r1,rd,rw,r₁,r₂⟩ := (by simpa only [R,le_min_iff] using hr.2 :
    r≤R₀/2 ∧ r≤1 ∧ r≤U.δ/12 ∧ r≤(U.Lhi-U.Llo)/2 ∧ r≤c*CW/(2*(E+1)) ∧ r≤c/(2*(2*E+B+1)))
  have rp := hr.1
  have r3 := pow_pos rp 3
  have r4 := pow_pos rp 4
  have r4le : r^4≤r := by
    have e := pow_le_pow_left₀ rp.le r1 3
    norm_num at e
    nlinarith only [mul_le_mul_of_nonneg_right e rp.le]
  have r3le : r^3≤1 := by simpa using pow_le_pow_left₀ rp.le r1 3
  have bound : Q*Real.exp (-κ/r^2)≤E*r^8 :=
    (mul_le_mul_of_nonneg_left (shield_octavic_bound rp kp) Q0).trans_eq (by dsimp [E]; ring)
  have br : E*r^4≤c*CW/2 := by
    have q := (le_div_iff₀ (by positivity : 0<2*(E+1))).mp r₁
    have a := mul_le_mul_of_nonneg_left r4le E0
    nlinarith only [q,a,rp]
  have dr : (2*E+B)*r≤c/2 := by
    have q := (le_div_iff₀ (by positivity : 0<2*(2*E+B+1))).mp r₂
    nlinarith only [q,rp]
  have ratio : 2*(Q*Real.exp (-κ/r^2))/r^4≤2*E*r^4 := by
    apply (div_le_iff₀ r4).mpr
    nlinarith only [bound]
  refine ⟨r1,rd,by linarith only [r4le,rw],?_,?_⟩
  · have e := mul_le_mul_of_nonneg_right br r4.le
    nlinarith only [e,bound,mul_pos (mul_pos cp CWp) r4]
  · have e : 2*U.graphBound+2*Bll*r^3≤B := by dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_left r3le Bll0]
    have b := mul_le_mul_of_nonneg_right e r4.le
    have d := mul_le_mul_of_nonneg_right dr r3.le
    nlinarith only [b,d,ratio]

end
end RKPilot.SmallStep.CompactFold.IndependentWings

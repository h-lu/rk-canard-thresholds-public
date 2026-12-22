module
public import RKPilot.GeneralTableau.SharpActualJets

/-! Localization, actual normal columns and the quantitative half-speed
mesh on the same stopped numerical orbit. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback ParallelWeightedTransport
open scoped ContDiff
noncomputable section

def localizedStateBudget (U : Uniform) (B K D Kf : ℝ) :=
  chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D*
    comparisonAmplitude U Kf K*momentBudget comparisonExponent 5+
  sectionShield U Kf K*(4/(U.δ/4)^2+2/(comparisonExponent*(U.δ/4)^2))

theorem localizedStateBudget_nonneg (U : Uniform) {B K D Kf : ℝ}
    (B0 : 0 ≤ B) (K0 : 0 ≤ K) (D0 : 0 ≤ D) (Kf0 : 0 ≤ Kf) :
    0 ≤ localizedStateBudget U B K D Kf := by
  have P0 : 0 ≤ pointSizeBudget U K := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
  have S0 := zero_le_one.trans (comparisonScale_ge B0 K0 D0 P0).1
  have c0 := chordResidualBudget_nonneg B0 S0 D0
  have m0 := (momentBudget_pos (show 0 < comparisonExponent by norm_num [comparisonExponent]) 5).le
  have q0 := (section_budgets_nonneg U B0 K0 D0 Kf0).2
  unfold localizedStateBudget comparisonAmplitude
  have ap : 0 < comparisonExponent := by norm_num [comparisonExponent]
  positivity

/-- On the selected prefix an absolute H² local error plus terminal
shielding is available at every genuine node. For use inside higher
order defects it implies the displayed polynomial O(r²) state bound. -/
theorem actual_node_localization {U : Uniform} {r H B K D Kf : ℝ}
    {N : ℕ} {z A rho e : ℕ → ℝ} (valid : U.valid)
    (rp : 0 < r) (Hp : 0 < H) (Hr : H ≤ r) (H1 : H ≤ 1)
    (B0 : 0 ≤ B) (K0 : 0 ≤ K) (D0 : 0 ≤ D) (Kf0 : 0 ≤ Kf)
    (stop : U.δ/(4*r) ≤ z N)
    (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H))
    (cell : ∀ j < N, e j = A j*e (j+1)+rho j ∧ 0 < A j ∧
      Real.log (A j) ≤ -(1/4608:ℝ)*H*z (j+1)+(3*normalLoss U Kf K/2)*H ∧
      |rho j| ≤ chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D*
        (1+z (j+1))^5*H^3)
    (terminal : |e N| ≤ 2*pointTubeBudget U) :
    ∀ i ≤ N,
      |e i| ≤ chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D*
        comparisonAmplitude U Kf K*momentBudget comparisonExponent 5*H^2*(1+z i)^5+
        sectionShield U Kf K*Real.exp (-comparisonExponent*(z N^2-z i^2)) ∧
      |e i| ≤ localizedStateBudget U B K D Kf*r^2*(1+z i)^5 := by
  intro i hi
  let b := transportRates U Kf K Kf0 K0
  let a := comparisonExponent
  let amp := comparisonAmplitude U Kf K
  let C := chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D
  let T := 2*pointTubeBudget U
  have ap : 0 < a := by norm_num [a,comparisonExponent]
  have T0 : 0 ≤ T := by unfold T pointTubeBudget detuningWidth; positivity
  have P0 : 0 ≤ pointSizeBudget U K := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
  have C0 := chordResidualBudget_nonneg B0 (zero_le_one.trans (comparisonScale_ge B0 K0 D0 P0).1) D0
  have amp0 : 0 ≤ amp := (Real.exp_pos _).le
  have expEq : b.exponent = a := by norm_num [b,transportRates,Rates.exponent,a,comparisonExponent]
  have ampEq : transportAmplitude b = amp := by
    unfold transportAmplitude amp comparisonAmplitude
    rw [expEq]
    congr 1
    change (3*normalLoss U Kf K/2/(1/8))^2/(4*a) = _
    ring
  have seg (j : ℕ) (hj : j ∈ Set.Icc i N) :
      |segmentWeight A i j| ≤ amp*Real.exp (-a*(z j^2-z i^2)) := by
    have x := gaussian_segment b Hp (M := A) hj.1 (nodes i hi)
      (fun k hk => by
        have e := mesh k ((Finset.mem_Ico.mp hk).2.trans_le hj.2)
        change ((1/8:ℝ)*H ≤ _ ∧ _ ≤ 3*H)
        exact ⟨by linarith only [e.1],e.2⟩)
      (fun k hk => by
        have e := cell k ((Finset.mem_Ico.mp hk).2.trans_le hj.2)
        exact ⟨e.2.1,e.2.2.1⟩)
    unfold segmentWeight
    rw [abs_of_pos x.1]
    have e := x.2
    unfold Rates.envelope at e
    rw [sub_eq_add_neg,Real.exp_add,← transportAmplitude,ampEq,expEq] at e
    simpa only [neg_mul] using e
  have e := suffix_error ap Hp H1 C0 T0 amp0 hi nodes mesh
    (fun j hj => (cell j hj).1) seg (fun j hj => (cell j hj).2.2.2) terminal
  have shield : T*amp = sectionShield U Kf K := rfl
  rw [shield] at e
  refine ⟨e,e.trans ?_⟩
  have b0 := (section_budgets_nonneg U B0 K0 D0 Kf0).2
  have endEq : U.δ/4/r = U.δ/(4*r) := by ring
  have t := localized_terminal_poly ap rp (by have := valid.1; positivity : 0 < U.δ/4)
    (nodes i hi) (mesh_mono Hp mesh hi le_rfl) (endEq.symm ▸ stop)
  have t' := mul_le_mul_of_nonneg_left t b0
  have s1 : 1 ≤ 1+z i := by linarith only [nodes i hi]
  have p := pow_le_pow_right₀ s1 (show 2 ≤ 5 by decide)
  have ct : 0 ≤ C*amp*momentBudget a 5 := by have := (momentBudget_pos ap 5).le; positivity
  have sq := pow_le_pow_left₀ Hp.le Hr 2
  have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq ct)
    (pow_nonneg (zero_le_one.trans s1) 5)
  have ed : 0 ≤ sectionShield U Kf K*(4/(U.δ/4)^2+2/(a*(U.δ/4)^2))*r^2 := by positivity
  have p' := mul_le_mul_of_nonneg_left p ed
  unfold localizedStateBudget
  change _ ≤ (C*amp*momentBudget a 5+_)*r^2*(1+z i)^5
  nlinarith only [t',w,p']

theorem spatial_slope_model {z r C A b p : ℝ} (z0 : 0 ≤ z) (rp : 0 < r)
    (C0 : 0 ≤ C) (Alo : (1/8:ℝ) ≤ A) (tangent : b = p*A)
    (fast : |A-1/2| ≤ C*r*(1+z)^6) (slow : |b-z| ≤ C*r*(1+z)^6) :
    |p-2*z| ≤ 16*C*r*(1+z)^7 := by
  have ap : 0 < A := (by norm_num : 0 < (1/8:ℝ)).trans_le Alo
  have eq : (p-2*z)*A = b-z-2*z*(A-1/2) := by rw [tangent]; ring
  have e := abs_sub (b-z) (2*z*(A-1/2))
  rw [← eq,abs_mul,abs_of_pos ap,abs_mul,abs_of_nonneg (show 0 ≤ 2*z by positivity)] at e
  have b := mul_le_mul_of_nonneg_left fast (show 0 ≤ 2*z by positivity)
  have c := mul_le_mul_of_nonneg_left Alo (abs_nonneg (p-2*z))
  rw [pow_succ]
  nlinarith only [e,b,slow,c,mul_nonneg (show 0 ≤ C*r by positivity)
    (show 0 ≤ (1+z)^6 by positivity)]

/-- At the genuine ordinate difference, the actual normal secant has
the leading value 2z. At zero difference use the vertical derivative
of the original field, including its slow column. -/
theorem normal_model_from_local_states {r z p v e Am Af bm bf Ay By C D K P S : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (z0 : 0 ≤ z)
    (_C0 : 0 ≤ C) (D0 : 0 ≤ D) (K0 : 0 ≤ K) (P0 : 0 ≤ P) (S0 : 0 ≤ S)
    (state : |e| ≤ S*r^2*(1+z)^5)
    (pbound : |p| ≤ P*(1+z)) (slope : |p-2*z| ≤ 16*C*r*(1+z)^7)
    (col : |Ay+1| ≤ C*r*(1+z)^6) (slowcol : |By| ≤ r*K)
    (fast : |Am-Af-Ay*e| ≤ D*|e| ^2)
    (slow : |bm-bf| ≤ r*K*|e|)
    (tangent : bf = p*Af)
    (normal : bm-p*Am = v*e) (equal : e = 0 → v = By-p*Ay) :
    |v-2*z| ≤ (16*C+K+P*(C+D*S))*r*(1+z)^7 := by
  have z1 : 1 ≤ 1+z := by linarith
  have z7 : 1 ≤ (1+z)^7 := one_le_pow₀ z1
  have p6 : (1+z)^5 ≤ (1+z)^6 := pow_le_pow_right₀ z1 (by decide)
  have s : D*|e| ≤ D*S*r*(1+z)^6 := by
    have m := mul_le_mul_of_nonneg_left state D0
    have rr := mul_le_of_le_one_right rp.le r1
    have g := mul_le_mul rr p6 (by positivity) rp.le
    nlinarith only [m,mul_le_mul_of_nonneg_left g (mul_nonneg D0 S0)]
  have bound : |Am-Af+e| ≤ (C+D*S)*r*(1+z)^6*|e| := by
    rw [show Am-Af+e = (Am-Af-Ay*e)+(Ay+1)*e by ring]
    have h := abs_add_le (Am-Af-Ay*e) ((Ay+1)*e)
    rw [abs_mul] at h
    nlinarith only [h,fast,mul_le_mul_of_nonneg_right (add_le_add s col) (abs_nonneg e)]
  have sep : |v-p| ≤ (K+P*(C+D*S))*r*(1+z)^7 := by
    by_cases ez : e = 0
    · rw [equal ez,show By-p*Ay-p = By-p*(Ay+1) by ring]
      have e := abs_sub By (p*(Ay+1))
      rw [abs_mul] at e
      have x := mul_le_mul pbound col (abs_nonneg _) (by positivity)
      have d := mul_le_mul_of_nonneg_left z7 (mul_nonneg K0 rp.le)
      have add : 0 ≤ P*D*S*r*(1+z)^7 := by positivity
      rw [pow_succ] at d add ⊢
      nlinarith only [e,x,d,slowcol,add]
    have id : (v-p)*e = (bm-bf)-p*(Am-Af+e) := by
      rw [tangent]; linear_combination -normal
    have h := abs_sub (bm-bf) (p*(Am-Af+e))
    rw [← id,abs_mul,abs_mul] at h
    have x := mul_le_mul pbound bound (abs_nonneg _) (by positivity)
    have d := mul_le_mul_of_nonneg_left z7 (mul_nonneg K0 rp.le)
    apply le_of_mul_le_mul_right _ (abs_pos.mpr ez)
    rw [pow_succ] at d x ⊢
    nlinarith only [h,slow,x,mul_le_mul_of_nonneg_right d (abs_nonneg e)]
  exact ((abs_sub_le v p (2*z)).trans (add_le_add sep slope)).trans_eq (by ring)

/-- The real endpoint identity yields a half-speed mesh as soon as
the actual endpoint rates are localized. The cross terms of the
trapezoid comparison are irrelevant for this base increment. -/
theorem mesh_model_from_rates {r H t s A0 A1 C D : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (Hp : 0 < H) (Hr : H ≤ r)
    (t0 : 0 ≤ t) (ts : t ≤ s) (C0 : 0 ≤ C) (D0 : 0 ≤ D)
    (fast0 : |A0-1/2| ≤ C*r*(1+t)^6) (fast1 : |A1-1/2| ≤ C*r*(1+s)^6)
    (defect : |s-t-H/2*(A0+A1)| ≤ D*H^3*(1+s)^3) :
    |s-t-H/2| ≤ (C+D)*H*r*(1+s)^7 := by
  have s0 := t0.trans ts
  have g := pow_le_pow_left₀ (show 0 ≤ 1+t by positivity) (show 1+t ≤ 1+s by linarith) 6
  have f := fast0.trans (mul_le_mul_of_nonneg_left g (mul_nonneg C0 rp.le))
  have g₆ : (1+s)^6 ≤ (1+s)^7 := pow_le_pow_right₀ (by linarith only [s0]) (by decide)
  have g₃ : (1+s)^3 ≤ (1+s)^7 := pow_le_pow_right₀ (by linarith only [s0]) (by decide)
  have error := abs_add_le (s-t-H/2*(A0+A1)) (H/2*((A0-1/2)+(A1-1/2)))
  rw [show s-t-H/2*(A0+A1)+H/2*(A0-1/2+(A1-1/2)) = s-t-H/2 by ring,abs_mul,
    abs_of_nonneg (show 0 ≤ H/2 by positivity)] at error
  have sum := (abs_add_le (A0-1/2) (A1-1/2)).trans (add_le_add f fast1)
  have h2 : H^2 ≤ r := (pow_le_pow_left₀ Hp.le Hr 2).trans (by nlinarith only [mul_le_of_le_one_right rp.le r1])
  have b := mul_le_mul h2 g₃ (by positivity) rp.le
  nlinarith only [error,defect,mul_le_mul_of_nonneg_left sum (show 0 ≤ H/2 by positivity),
    mul_le_mul_of_nonneg_left g₆ (show 0 ≤ C*H*r by positivity),
    mul_le_mul_of_nonneg_left b (show 0 ≤ D*H by positivity)]

theorem trapezoid_power_bound {B C D z : ℝ} (B0 : 0 ≤ B) (_C0 : 0 ≤ C) (D0 : 0 ≤ D) (z0 : 0 ≤ z) :
    trapezoidBudget B (C*(1+z)) D ≤ trapezoidBudget B C D*(1+z)^3 := by
  have z1 : 1 ≤ 1+z := by linarith
  have g := mul_le_mul_of_nonneg_left z1 (sq_nonneg (1+z))
  have b := mul_le_mul_of_nonneg_left g (show 0 ≤ (B+1)*D*C^2 by positivity)
  unfold trapezoidBudget
  nlinarith only [b]

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp

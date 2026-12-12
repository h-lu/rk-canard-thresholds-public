module
public import RKPilot.GeneralTableau.MatchedCommonAmbientAlignment
import all RKPilot.GeneralTableau.StageMap

/-! First-order value consistency of the actual off-reference map.
It supplies an inward strip margin for the *numerical* completion;
it is not a normal derivative/secant estimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

theorem scaled_stage_euler {n : ℕ} {T : Table n} {ν τ Bt K : ℝ} {p : State}
    (ord : orderTwo T) (K1 : 1≤K) (Bt1 : 1≤Bt) (small : |τ| *Bt*K≤1/4)
    (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (bd : ∀ u, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ u v, ‖u‖≤1 → ‖v‖≤1 → ‖scaledStageRate ν p u-scaledStageRate ν p v‖≤K*‖u-v‖) :
    ‖scaledStageOutput T ν τ p-τ • scaledStageRate ν p 0‖≤(|τ| *Bt*K)^2 := by
  let F := scaledStageRate ν p
  obtain ⟨s⟩ := stage_path T F (d:=1) (H:=|τ|) (by norm_num) (abs_nonneg _)
    Bt1 K1 row (small.trans (by norm_num)) (by simpa using small) bd lip 0 (by norm_num)
  have ht : |τ|≤|τ| := le_rfl
  have K0 := zero_le_one.trans K1
  have stage (i : Fin n) : ‖s.stages τ i‖≤|τ| *Bt*K := by
    rw [s.rows _ ht i,zero_add,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ (row i) K0
      (fun j=>bd _ ((norm_le_pi_norm _ j).trans (s.inside _ ht).le))) (abs_nonneg _)).trans_eq (by ring)
  have err (i : Fin n) : ‖F (s.stages τ i)-F 0‖≤K*(|τ| *Bt*K) := by
    have e := lip (s.stages τ i) 0 ((norm_le_pi_norm _ i).trans (s.inside _ ht).le) (by norm_num)
    rw [sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left (stage i) K0)
  unfold scaledStageOutput stepOutput
  rw [boxStages_path s ht,zero_add,←smul_sub,norm_smul,Real.norm_eq_abs]
  have eq : ∑ i, T.2.1 i • F 0=F 0 := by rw [←Finset.sum_smul,ord.2.1,one_smul]
  change |τ| * ‖(∑ j,T.2.1 j • F (s.stages τ j))-F 0‖≤_
  rw [←eq,←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ wt (by positivity : 0≤K*(|τ| *Bt*K)) err)
    (abs_nonneg _)).trans_eq (by ring)

theorem scaled_divided_euler {n : ℕ} {T : Table n} {ν τ P Bt K : ℝ} {p : State}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P0 : 0≤P) (xb : |p.1.1|≤P)
    (ub : ‖scaledStageOutput T ν τ p‖≤|τ| *Bt*K)
    (ue : ‖scaledStageOutput T ν τ p-τ • scaledStageRate ν p 0‖≤(|τ| *Bt*K)^2) :
    ‖scaledDividedMap T ν τ p-p-τ • (((-ν*p.2,0):Plane),p.1.1-ν*p.1.2+2*p.1.1*p.2)‖≤
      (2+2*P)*(|τ| *Bt*K)^2 := by
  let u := scaledStageOutput T ν τ p
  let F := scaledStageRate ν p
  let e := u-τ • F 0
  let C := (|τ| *Bt*K)^2
  have C0 : 0≤C := sq_nonneg _
  have e1 : |e.1|≤C := (norm_fst_le e).trans ue
  have e2 : |e.2|≤C := (norm_snd_le e).trans ue
  have u1 : (u.1)^2≤C := by
    have b := pow_le_pow_left₀ (abs_nonneg u.1) ((norm_fst_le u).trans ub) 2
    rw [sq_abs] at b
    exact b
  have eq : scaledDividedMap T ν τ p-p-τ • (((-ν*p.2,0):Plane),p.1.1-ν*p.1.2+2*p.1.1*p.2)=
      ((ν*e.1,0),e.2-2*p.1.1*e.1-ν*u.1^2) := by
    apply Prod.ext
    · apply Prod.ext <;> simp [scaledDividedMap,u,e,F,scaledStageRate,smul_eq_mul]; ring
    · dsimp [scaledDividedMap,u,e,F,scaledStageRate]
      ring
  rw [eq,norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  refine ⟨⟨?_,by simpa using mul_nonneg (by positivity : 0≤2+2*P) C0⟩,?_⟩
  · change |ν*e.1|≤(2+2*P)*C
    rw [abs_mul,abs_of_nonneg ν0]
    exact (mul_le_mul ν1 e1 (abs_nonneg _) zero_le_one).trans (by
      nlinarith only [C0,mul_nonneg P0 C0])
  · change |e.2-2*p.1.1*e.1-ν*u.1^2|≤(2+2*P)*C
    have a : |2*p.1.1*e.1|≤2*P*C := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left xb zero_le_two) e1 (abs_nonneg _) (by positivity)
    have b : |ν*u.1^2|≤C := by
      rw [abs_of_nonneg (mul_nonneg ν0 (sq_nonneg _))]
      exact (mul_le_mul ν1 u1 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add e2 a)) b).trans_eq (by ring))

theorem exp_normal_gap {x : ℝ} (x0 : 0≤x) (x1 : x≤1) :
    Real.exp (-x)≤1-x/2 := by
  rw [Real.exp_neg]
  have a : 0<1+x := by positivity
  calc (Real.exp x)⁻¹≤(1+x)⁻¹ := (by simpa only [one_div] using one_div_le_one_div_of_le a (by linarith only [Real.add_one_le_exp x] : 1+x≤Real.exp x))
    _≤_ := by
      rw [inv_eq_one_div,div_le_iff₀ a]
      nlinarith only [mul_nonneg x0 (sub_nonneg.mpr x1)]

/-- The numerical common step remains inside the normal strip when
its proved value defect is second order. This is a strict inward
margin about the actual reference, not graph-to-graph contraction. -/
theorem ambient_numerical_strip_margin {P F : State→State} {Sf : Plane→ℝ} {γ B E h : ℝ}
    (γp : 0<γ) (B0 : 0≤B) (_E0 : 0≤E) (hp : 0<h) (small : γ*h≤1)
    (smallE : (1+B)*E*h≤γ/4)
    (slope : ∀ z u, |Sf z-Sf u|≤B*‖z-u‖)
    (flow : ∀ p∈normalStrip Sf, |(F p).2-Sf (F p).1|≤Real.exp (-γ*h)*|p.2-Sf p.1|)
    (defect : ∀ p∈normalStrip Sf, ‖P p-F p‖≤E*h^2) :
    ∀ p∈normalStrip Sf, |(P p).2-Sf (P p).1|≤1-γ*h/4 := by
  intro p ps
  have n : |p.2-Sf p.1|≤1 := ps
  have flowbd := (flow p ps).trans ((mul_le_mul_of_nonneg_left n (Real.exp_nonneg _)).trans_eq (mul_one _))
  have rb := (slope (P p).1 (F p).1).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (defect p ps)) B0)
  have vb : |(P p).2-(F p).2|≤E*h^2 := (norm_snd_le _).trans (defect p ps)
  have eq : (P p).2-Sf (P p).1 =
      ((F p).2-Sf (F p).1)+((P p).2-(F p).2)-(Sf (P p).1-Sf (F p).1) := by ring
  rw [eq]
  have e := (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add flowbd vb)) rb)
  have gap : Real.exp (-γ*h)≤1-γ*h/2 := by
    simpa only [neg_mul] using exp_normal_gap (mul_nonneg γp.le hp.le) small
  nlinarith only [e,gap,mul_le_mul_of_nonneg_right smallE hp.le]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.MatchedCommonCompletionMaps
import all RKPilot.GeneralTableau.MatchedCollarDefect

/-! Uniform value increment from the original physical stage solve and
an actual solution of the physical ODE. This obtains the factor r^4
before height division when the physical velocity and acceleration
have the slow-graph scales r² and r⁴. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets
open scoped Topology ContDiff BigOperators
noncomputable section

def physicalIncrementBudget (K Bt H M₁ M₂ α : ℝ) : ℝ :=
  α*K*(M₁^2+M₂)+H*cubicDefectBound K Bt H M₁ M₂

/-- The genuine physical cubic RK-minus-flow bound, uniform in both
positive parameters (and signed in time). No comparison graph
residual, stage solver in divided coordinates, or h-dependent
exterior selector is used. -/
theorem physical_rk_minus_flow_bound {n : ℕ} {T : Table n} {V : Plane→Plane}
    {d K Bt H M₁ M₂ α r : ℝ} (ord : orderTwo T)
    (dp : 0<d) (K1 : 1≤K) (Bt1 : 1≤Bt) (Hp : 0<H)
    (r0 : 0≤r) (r1 : r≤1) (M10 : 0≤M₁) (M20 : 0≤M₂) (α0 : 0≤α)
    (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (ca : |Cubic.alpha T|≤α) (cb : |Cubic.beta T|≤α)
    (reg : ∀ u, ‖u‖≤d → ContDiffAt ℝ ω V u)
    (jet : ∀ u, ‖u‖≤d → JetBound (𝕜:=ℝ) 4 K V u)
    (small : 2*H*Bt*K≤1/2) (stay : 2*H*Bt*K≤d/4) (flSmall : H*K≤1/2)
    (q : Plane) (room : ‖q‖≤d/2)
    (vel : ‖V q‖≤M₁*r^2) (acc : ‖fderiv ℝ V q (V q)‖≤M₂*r^4)
    (γ : ℝ→Plane) (init : γ 0=q)
    (flow : ∀ t∈Icc (-2*H) (2*H), ‖γ t‖≤3*d/4 ∧ HasDerivAt γ (V (γ t)) t) :
    ∀ τ∈Icc (-H) H,
      ‖stepOutput T.2.1 V τ q (boxStages T V d τ q)-γ τ‖≤
        physicalIncrementBudget K Bt H M₁ M₂ α*|τ|^3*r^4 := by
  obtain ⟨s,law⟩ := real_stage_cubic_defect ord dp K1 Bt1 Hp r0 r1 M10 M20
    row wt reg jet small stay flSmall q room vel acc γ init flow
  have K0 : 0≤K := zero_le_one.trans K1
  have jq := jet q (room.trans (by linarith))
  have br : ‖Cubic.branched V q‖≤K*M₁^2*r^4 := by
    unfold Cubic.branched
    calc _ ≤ ‖iteratedFDeriv ℝ 2 V q‖*∏ _ : Fin 2, ‖V q‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
         _ ≤ K*∏ _ : Fin 2, (M₁*r^2) := by
           apply mul_le_mul (jq.2 2 (by decide))
           · simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
             exact pow_le_pow_left₀ (norm_nonneg _) vel 2
           · positivity
           · exact K0
         _ = _ := by simp [Finset.prod_const]; ring
  have ch : ‖Cubic.chain V q‖≤K*M₂*r^4 := by
    unfold Cubic.chain
    calc _ ≤ ‖fderiv ℝ V q‖*‖fderiv ℝ V q (V q)‖ := ContinuousLinearMap.le_opNorm _ _
         _ ≤ K*(M₂*r^4) := mul_le_mul (by rw [← norm_iteratedFDeriv_one]; exact jq.2 1 (by decide))
            acc (norm_nonneg _) K0
         _ = _ := by ring
  let C := α*K*(M₁^2+M₂)
  have defbd : ‖Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q‖≤C*r^4 := by
    unfold Cubic.defect
    calc _ ≤ ‖Cubic.alpha T • Cubic.branched V q‖+
          ‖Cubic.beta T • Cubic.chain V q‖ := norm_add_le ..
         _ ≤ α*(K*M₁^2*r^4)+α*(K*M₂*r^4) := by
           rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
           exact add_le_add (mul_le_mul ca br (norm_nonneg _) α0)
             (mul_le_mul cb ch (norm_nonneg _) α0)
         _ = _ := by dsimp [C]; ring
  intro τ ht
  have atH : |τ|≤H := abs_le.mpr ht
  have eq : boxStages T V d τ q=s.stages τ := boxStages_path s (atH.trans (by linarith))
  have est := law τ ht
  rw [eq]
  change ‖s.out τ-γ τ‖≤_
  let D := Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q
  have b : |τ|^4≤H*|τ|^3 := by
    calc |τ|^4=|τ| * |τ|^3 := by ring
         _≤_ := mul_le_mul_of_nonneg_right atH (by positivity)
  have cb0 : 0≤cubicDefectBound K Bt H M₁ M₂ := by
    unfold cubicDefectBound
    have h1 := stageThirdDerivBound_nonneg K0 (zero_le_one.trans Bt1) Hp.le M10 M20
    have h2 : 0≤flowFourthDerivBound K H M₁ M₂ := by unfold flowFourthDerivBound; positivity
    positivity
  calc ‖s.out τ-γ τ‖=‖(s.out τ-γ τ-τ^3 • D)+τ^3 • D‖ := by rw [sub_add_cancel]
       _≤‖s.out τ-γ τ-τ^3 • D‖+‖τ^3 • D‖ := norm_add_le ..
       _≤cubicDefectBound K Bt H M₁ M₂*|τ|^4*r^4+|τ|^3*(C*r^4) := by
         rw [norm_smul,Real.norm_eq_abs,abs_pow]
         exact add_le_add est (mul_le_mul_of_nonneg_left defbd (by positivity))
       _≤cubicDefectBound K Bt H M₁ M₂*(H*|τ|^3)*r^4+|τ|^3*(C*r^4) :=
         add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b cb0) (by positivity)) le_rfl
       _=_ := by dsimp [physicalIncrementBudget,C]; ring

/-- Division of the real physical difference, paying the radius factor
only in the normal component. This is the exact coordinate change
in app-geom:divided-coordinate and not a Taylor defect in a chart RK rule. -/
theorem divided_endpoint_increment_bound {φ : ℝ→ℝ} {ν C P : ℝ}
    {z p q : Plane} (νp : 0<ν) (C0 : 0≤C) (P0 : 0≤P)
    (curve : |φ p.1-φ q.1|≤P*|p.1-q.1|)
    (physical : ‖p-q‖≤C) :
    ‖(dividedEndpoint φ ν z p-dividedEndpoint φ ν z q).1‖≤C ∧
      |(dividedEndpoint φ ν z p-dividedEndpoint φ ν z q).2|≤(1+P)*C/ν := by
  have xbd : |p.1-q.1|≤C := (norm_fst_le (p-q)).trans physical
  have ybd : |p.2-q.2|≤C := (norm_snd_le (p-q)).trans physical
  constructor
  · change ‖((p.1-q.1,z.2-z.2):Plane)‖≤C
    rw [sub_self,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,max_le_iff]
    exact ⟨xbd,C0⟩
  · change |(p.2-φ p.1)/ν-(q.2-φ q.1)/ν|≤_
    rw [← sub_div,show p.2-φ p.1-(q.2-φ q.1)=p.2-q.2-(φ p.1-φ q.1) by ring,abs_div,abs_of_pos νp]
    apply (div_le_div_iff_of_pos_right νp).mpr
    exact (abs_sub ..).trans ((add_le_add ybd (curve.trans (mul_le_mul_of_nonneg_left xbd P0))).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

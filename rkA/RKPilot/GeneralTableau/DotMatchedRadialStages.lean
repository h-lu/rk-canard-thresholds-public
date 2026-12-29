module
public import RKPilot.GeneralTableau.DotMatchedRadialColumns
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.AdmissionStageJets
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section


variable {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf B : ℝ} {X : FittedData ρ}
    {J : Data ρ} {r h : ℝ} {θ : F.Param} {w : Wing} {V : Plane → ℝ}

variable {ψ : ℝ → ℝ} {z : Plane} {n : ℕ} {T : Table n} {d τ : ℝ}

theorem radial_columns_unique {K : ℝ} (k0 : 0≤K)
    (row : A06.RowBound T.1 B) (small : |τ| * B*K ≤ 1/2)
    {P : Plane → Plane} {γ R : Plane} (lip : ∀ x y, ‖P x-P y‖ ≤ K*‖x-y‖)
    (line : ∀ a : ℝ, P (γ+a • R) = R)
    (D : Fin n → Plane) (eq : ∀ i, D i = γ + τ • ∑ j, T.1 i j • P (D j)) :
    ∀ i, P (D i) = R := by
  let u := fun i => P (D i)-R
  have each (i) : ‖u i‖ ≤ (1/2)*‖u‖ := by
    let q := γ + τ • ∑ j, T.1 i j • R
    have g : P q = R := by rw [show q=γ+(τ * ∑ j, T.1 i j) • R by
                                    unfold q; rw [mul_smul,Finset.sum_smul]]; exact line _
    have aux := weighted_sum (T.1 i) u (row i) (norm_nonneg _) (fun j => norm_le_pi_norm u j)
    have e : D i-q=τ • ∑ j, T.1 i j • u j := by
      unfold q u
      rw [eq i,add_sub_add_left_eq_sub,← smul_sub,← Finset.sum_sub_distrib]
      simp only [smul_sub]
    change ‖P (D i)-R‖ ≤ _
    rw [← g]
    apply (lip _ _).trans
    rw [e,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux (abs_nonneg _)) k0).trans
      (by linarith only [mul_le_mul_of_nonneg_right small (norm_nonneg u)])
  have b : ‖u‖≤(1/2)*‖u‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr each
  have a : u=0 := norm_le_zero_iff.mp (by linarith only [b])
  exact fun i => sub_eq_zero.mp (congrFun a i)

theorem radial_stage_derivative {K : ℝ} (k0 : 0≤K)
    (row : A06.RowBound T.1 B) (small : |τ| * B*K ≤ 1/2)
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint ψ z.1))
    (lip : ∀ x y, ‖radialVelocity J ψ z x-radialVelocity J ψ z y‖ ≤ K*‖x-y‖)
    (dφ : DifferentiableAt ℝ ψ z.1) (critical : ∀ᶠ x in 𝓝 z.1, (parts J 0 0 (x,ψ x)).1=0)
    (root : criticalNormal J ψ w z (collarGamma J ψ z)=0)
    {q : ℝ → Plane} (dq : HasDerivAt q (0,collarGamma J ψ z) 0)
    {s : ℝ → Fin n → Plane} (ds : DifferentiableAt ℝ s 0)
    (eq : ∀ᶠ t in 𝓝 (0:ℝ), Stages T.1 (vector J t (t*z.2)) τ (q t) (s t))
    (base : ∀ i, s 0 i = (z.1,ψ z.1)) :
    ∃ a : ℝ, HasDerivAt (fun t => stepOutput T.2.1 (vector J t (t*z.2)) τ (q t) (s t))
      ((0,collarGamma J ψ z) + a • ((1,deriv ψ z.1):Plane)) 0 := by
  let D := deriv s 0
  let P := radialVelocity J ψ z
  let γ : Plane := (0,collarGamma J ψ z)
  let a := criticalFast J ψ z (collarGamma J ψ z)
  let R := P γ
  have r : R = a • ((1,deriv ψ z.1):Plane) := by
    have sign : w.sign ≠ 0 := by cases w <;> simp [Wing.sign]
    have b := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_left sign)
    apply Prod.ext
    · change a = a * 1
      ring
    · exact b.trans (mul_comm ..)
  have line (u : ℝ) : P (γ+u • R) = R := by
    rw [r,← mul_smul]
    exact (radial_velocity_tangent reg dφ critical _).trans r
  have dv (i) : HasDerivAt (fun t => vector J t (t*z.2) (s t i)) (P (D i)) 0 :=
    radial_velocity_deriv reg (base i)
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => Plane) i).hasFDerivAt.comp_hasDerivAt 0 ds.hasDerivAt)
  have drow (b : Fin n → ℝ) : HasDerivAt
      (fun t => stepOutput b (vector J t (t*z.2)) τ (q t) (s t))
      (γ + τ • ∑ j, b j • P (D j)) 0 := by
    unfold stepOutput
    exact dq.add ((HasDerivAt.fun_sum (u:=Finset.univ)
      (A:=fun j t => b j • vector J t (t*z.2) (s t j)) (A':=fun j => b j • P (D j))
      (fun j _ => (dv j).const_smul (b j))).const_smul τ)
  have e (i) : D i = γ+τ • ∑ j, T.1 i j • P (D j) := by
    have di : HasDerivAt (fun t => s t i) (D i) 0 :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => Plane) i).hasFDerivAt.comp_hasDerivAt 0 ds.hasDerivAt
    exact di.unique ((drow (T.1 i)).congr_of_eventuallyEq (eq.mono fun _ e => e i))
  have same : ∀ i, P (D i)=R := radial_columns_unique k0 row small lip line D e
  refine ⟨(τ * ∑ j, T.2.1 j)*a,?_⟩
  have d := drow T.2.1
  simp_rw [same,← Finset.sum_smul,r,← mul_smul] at d
  rw [mul_assoc]; exact d

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

module
public import RKPilot.GeneralTableau.MatchedCommonFibreMapDerivative
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Close the actual R16 derivative recurrence using the R17
one-step residual and the ambient fibre variation. The two
numerical inverse sources stay distinct, and the order-h
deficit is used only after the order-h fibre factor is proved. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem corrected_reference_derivative_lip {Sf V : Plane→ℝ} {ν h B M : ℝ}
    (ν0 : 0≤ν) (ν1 : ν≤1) (hs : h^2≤1) (_B0 : 0≤B) (M0 : 0≤M)
    (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V) :
    let Sc := correctedReferenceGraph Sf V ν h
    ∀ z u, ‖fderiv ℝ Sc z-fderiv ℝ Sc u‖≤(B+M)*‖z-u‖ := by
  let Sc := correctedReferenceGraph Sf V ν h
  have j (z : Plane) : FiniteJetBound 2 (B+M) Sc z := by
    have f := jet_point (jet_mono' ref (by decide : 2≤6) le_rfl) z
    have v := (jet_point (jet_mono' vj (by decide : 2≤4) le_rfl) z).smul (ν*h^2)
    rw [abs_of_nonneg (show 0≤ν*h^2 by positivity)] at v
    refine ((f.add v).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · have a := mul_le_mul ν1 hs (sq_nonneg h) zero_le_one
      nlinarith only [mul_le_mul_of_nonneg_right a M0]
    · rfl
  dsimp only
  intro z u
  exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>((j x).regular.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
    (fun x _=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (j x).bound 2 le_rfl)
    (mem_univ u) (mem_univ z)

/-- Quantitative target and inverse-source shifts for the actual
two graphs. The old value comparison gains the ν-small
horizontal increment factor, even before any differentiation
of the inverse. -/
theorem actual_corrected_source_target_shift {P : State→State} {S Sc : Plane→ℝ}
    {σ τ : Plane→Plane} {ν h A D E : ℝ}
    (ν0 : 0≤ν) (h0 : 0≤h) (D0 : 0≤D) (_E0 : 0≤E)
    (capS : ∀ z, |S z|≤A+1) (capC : ∀ z, |Sc z|≤A+1)
    (val : ∀ z, |S z-Sc z|≤E*h^3*ν)
    (rightS : Function.RightInverse σ (numericalGraphBase P S))
    (leftC : Function.LeftInverse τ (numericalGraphBase P Sc))
    (lip : ∀ z u, ‖τ z-τ u‖≤2*‖z-u‖)
    (base : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p) :
    ∀ z, ‖numericalGraphBase P Sc (σ z)-z‖≤D*E*h^4*ν^2 ∧
      ‖σ z-τ z‖≤2*D*E*h^4*ν^2 := by
  intro z
  let s := σ z
  let p : State := (s,Sc s)
  let q : State := (s,S s)
  have d : ‖p-q‖≤E*h^3*ν := by
    change max ‖s-s‖ |Sc s-S s|≤_
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _),abs_sub_comm]
    exact val s
  have b := numerical_base_same_fibre_bound (p:=p) (q:=q) base (capC s) (capS s) (rfl : p.1=q.1)
  have eq : (P q).1=z := rightS z
  have t : ‖numericalGraphBase P Sc (σ z)-z‖≤D*E*h^4*ν^2 := by
    change ‖(P p).1-z‖≤_
    rw [←eq]
    exact b.trans ((mul_le_mul_of_nonneg_left d (show 0≤ν*D*h by positivity)).trans_eq (by ring))
  refine ⟨t,?_⟩
  have u := lip (numericalGraphBase P Sc (σ z)) z
  rw [leftC (σ z)] at u
  exact u.trans ((mul_le_mul_of_nonneg_left t zero_le_two).trans_eq (by ring))

def correctedFixedSlopeBudget (D L Cr Cf E lam : ℝ) : ℝ :=
  ((1+D*L)*Cr+L*Cf*E)/lam

set_option maxHeartbeats 3000000 in
/-- Absorb the actual uniform deficit in the derivative recurrence.
The supremum exists by the original slope bounds, not by any
assumption on second derivatives of the fixed graph. -/
theorem corrected_fixed_slope_absorb {P : State→State} {S Sc : Plane→ℝ}
    {σ τ : Plane→Plane} {ν h D L Cr Cf E lam β q : ℝ}
    (_ν0 : 0≤ν) (ν1 : ν≤1) (hp : 0<h) (h1 : h≤1)
    (D0 : 0≤D) (L0 : 0≤L) (_Cr0 : 0≤Cr) (Cf0 : 0≤Cf) (_E0 : 0≤E)
    (lamp : 0<lam) (q0 : 0≤q) (gap : lam*h≤β-q)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖) (cl : ∀ z u, |Sc z-Sc u|≤L*‖z-u‖)
    (val : ∀ z, |S z-Sc z|≤E*h^3*ν)
    (fibre : ∀ s, correctedFibreDerivativeVariation P S Sc s≤Cf*h*|S s-Sc s|)
    (resJet : ∀ z, FiniteJetBound 1 (Cr*h^4*ν)
      (fun u=>numericalGraphHeight P Sc τ u-Sc u) z)
    (pre : ∀ s, ‖fderiv ℝ (fun u=>relativeNormalOutput Sc P (u,Sc u)) s‖≤
      (1+ν*D*h*L)*‖fderiv ℝ (fun u=>numericalGraphHeight P Sc τ u-Sc u) (numericalGraphBase P Sc s)‖)
    (recurrence : ∀ z,
      β*‖fderiv ℝ (fun u=>S u-Sc u) z‖≤q*‖fderiv ℝ (fun u=>S u-Sc u) (σ z)‖+
        ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) (σ z)‖+
          L*correctedFibreDerivativeVariation P S Sc (σ z)) :
    ∀ z, ‖fderiv ℝ (fun u=>S u-Sc u) z‖≤correctedFixedSlopeBudget D L Cr Cf E lam*h^3*ν := by
  let e := fun u=>S u-Sc u
  let J := (1+D*L)*Cr+L*Cf*E
  let v := fun z=>‖fderiv ℝ e z‖
  let M := sSup (range v)
  have h0 := hp.le
  have βp : 0<β := by linarith only [gap,q0,mul_pos lamp hp]
  have el : LipschitzWith ⟨2*L,by positivity⟩ e :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [dist_eq_norm,Real.norm_eq_abs]
      change |S z-Sc z-(S u-Sc u)|≤2*L*‖z-u‖
      rw [show S z-Sc z-(S u-Sc u)=(S z-S u)-(Sc z-Sc u) by ring]
      exact (abs_sub ..).trans ((add_le_add (sl z u) (cl z u)).trans_eq (by ring))
  have bdd : BddAbove (range v) := ⟨2*L,fun x hx=>by
    obtain ⟨z,rfl⟩ := hx
    exact norm_fderiv_le_of_lipschitz ℝ el⟩
  have nonempty : (range v).Nonempty := range_nonempty _
  have leM (z : Plane) : v z≤M := le_csSup bdd (mem_range_self z)
  have M0 : 0≤M := (norm_nonneg _).trans (leM 0)
  have pj (s : Plane) : ‖fderiv ℝ (fun u=>relativeNormalOutput Sc P (u,Sc u)) s‖≤(1+D*L)*Cr*h^4*ν := by
    have r := (resJet (numericalGraphBase P Sc s)).bound 1 le_rfl
    rw [norm_iteratedFDeriv_one] at r
    have c : 1+ν*D*h*L≤1+D*L := by
      have a := mul_le_mul ν1 h1 h0 zero_le_one
      nlinarith only [mul_le_mul_of_nonneg_right a (show 0≤D*L by positivity)]
    exact (pre s).trans ((mul_le_mul c r (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have f (s : Plane) : L*correctedFibreDerivativeVariation P S Sc s≤L*Cf*E*h^4*ν :=
    (mul_le_mul_of_nonneg_left ((fibre s).trans (mul_le_mul_of_nonneg_left (val s) (show 0≤Cf*h by positivity))) L0)
      |>.trans_eq (by ring)
  have est (z : Plane) : β*v z≤q*M+J*h^4*ν := by
    have b := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (leM (σ z)) q0) (pj (σ z))) (f (σ z))
    exact (recurrence z).trans (b.trans_eq (by dsimp [J]; ring))
  have sup : M≤(q*M+J*h^4*ν)/β := by
    apply csSup_le nonempty
    intro x hx
    obtain ⟨z,rfl⟩ := hx
    apply (le_div_iff₀ βp).mpr
    rw [mul_comm]
    exact est z
  have a := (le_div_iff₀ βp).mp sup
  have b := mul_le_mul_of_nonneg_right gap M0
  have bound : lam*h*M≤J*h^4*ν := by nlinarith only [a,b]
  have fin : M≤(J/lam)*h^3*ν := by
    apply (le_of_mul_le_mul_left ?_ (mul_pos lamp hp))
    calc (lam*h)*M≤J*h^4*ν := bound
      _=(lam*h)*((J/lam)*h^3*ν) := by field_simp
  exact fun z=>(leM z).trans fin

/-- At a common target the physical corrected fixed-graph error is
exactly ν times the divided error, in the first joint base jet. -/
theorem physical_corrected_fixed_graph_first_jet {S Sc : Plane→ℝ} {ν C : ℝ}
    (φ : ℝ→ℝ) (ν0 : 0≤ν) {z : Plane}
    (j : FiniteJetBound 1 C (fun u=>S u-Sc u) z) :
    FiniteJetBound 1 (ν*C)
      (fun u=>(liftHeight φ ν u.1 (S u)).2-(liftHeight φ ν u.1 (Sc u)).2) z := by
  have b := j.smul ν
  rw [abs_of_nonneg ν0] at b
  refine b.congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
  change ν*(S u-Sc u)=φ u.1+ν*S u-(φ u.1+ν*Sc u)
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

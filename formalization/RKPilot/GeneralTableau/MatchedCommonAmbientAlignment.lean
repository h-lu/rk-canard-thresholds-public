module
public import RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Actual numerical inverse-base alignment, using the proved ν factor
of the ambient common map. No invariant numerical graph is assumed.
The secant estimate here concerns the inverse sources, not the
unproved normal contraction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def numericalGraphBase (P : State→State) (S : Plane→ℝ) (z : Plane) : Plane :=
  (P (z,S z)).1

theorem ambient_base_increment_lipschitz {P : State→State} {A C : ℝ}
    (jet : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 C (fun q=>(P q).1-q.1) p) :
    ∀ p q : State, |p.2|≤A+1 → |q.2|≤A+1 →
      ‖((P p).1-p.1)-((P q).1-q.1)‖≤C*‖p-q‖ := by
  let S : Set State := univ ×ˢ Icc (-(A+1)) (A+1)
  have cv : Convex ℝ S := (convex_univ : Convex ℝ (univ:Set Plane)).prod (convex_Icc ..)
  have sub (z : State) (hz : z∈S) : |z.2|<A+2 :=
    (abs_le.mpr hz.2).trans_lt (by linarith)
  intro p q hp hq
  exact cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(jet z (sub z hz)).regular.differentiableAt (by decide))
    (fun z hz=>by rw [←norm_iteratedFDeriv_one]; exact (jet z (sub z hz)).bound 1 le_rfl)
    (show q∈S from ⟨mem_univ _,abs_le.mp hq⟩) (show p∈S from ⟨mem_univ _,abs_le.mp hp⟩)

theorem numerical_graph_base_inverse {P : State→State} {A C L : ℝ} {S : Plane→ℝ}
    (C0 : 0≤C) (L1 : 1≤L) (small : C*L≤1/2)
    (cap : ∀ z, |S z|≤A+1)
    (slope : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (jet : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 C (fun q=>(P q).1-q.1) p) :
    ∃ σ : Plane→Plane, Function.LeftInverse σ (numericalGraphBase P S) ∧
      Function.RightInverse σ (numericalGraphBase P S) ∧
      (∀ z u, ‖z-u‖≤2*‖numericalGraphBase P S z-numericalGraphBase P S u‖) ∧
      ∀ z u, ‖σ z-σ u‖≤2*‖z-u‖ := by
  let T := numericalGraphBase P S
  let δ := fun z=>T z-z
  have lip (z u : Plane) : ‖δ z-δ u‖≤(1/2)*‖z-u‖ := by
    have d := ambient_base_increment_lipschitz jet (z,S z) (u,S u) (cap z) (cap u)
    have s : ‖((z,S z):State)-(u,S u)‖≤L*‖z-u‖ := by
      rw [norm_prod_le_iff,Real.norm_eq_abs]
      exact ⟨(le_mul_of_one_le_left (norm_nonneg _) L1),slope z u⟩
    calc _≤C*(L*‖z-u‖) := d.trans (mul_le_mul_of_nonneg_left s C0)
      _=(C*L)*‖z-u‖ := by ring
      _≤_ := mul_le_mul_of_nonneg_right small (norm_nonneg _)
  have lower (z u : Plane) : ‖z-u‖≤2*‖T z-T u‖ := by
    have eq : z-u=T z-T u-(δ z-δ u) := by dsimp [δ]; abel
    have b := norm_sub_le (T z-T u) (δ z-δ u)
    rw [←eq] at b
    linarith only [b,lip z u]
  have inj : Function.Injective T := by
    intro z u eq
    have b := lower z u
    rw [eq,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at b
    exact b
  have onto (z : Plane) : ∃ s, T s=z := by
    let f := fun u=>z-δ u
    have c : ContractingWith (1/2) f := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v=>?_⟩
      rw [dist_eq_norm,dist_eq_norm]
      have eq : f u-f v=-(δ u-δ v) := by dsimp [f]; abel
      rw [eq,norm_neg]
      exact lip u v
    obtain ⟨s,hs,_,_⟩ := c.exists_fixedPoint 0 (edist_ne_top (0:Plane) (f 0))
    have h : z-(T s-s)=s := hs
    refine ⟨s,?_⟩
    exact (show T s=z from by
      have e : T s=z- (f s-s) := by dsimp [f,δ]; abel
      rw [show f s=s from hs,sub_self,sub_zero] at e
      exact e)
  choose σ right using onto
  have left : Function.LeftInverse σ T := fun z=>inj (right (T z))
  refine ⟨σ,left,right,lower,fun z u=>?_⟩
  have e := lower (σ z) (σ u)
  rw [right,right] at e
  exact e

/-- The first aligned numerical secant estimate: changing the input
graph changes the actual inverse base source by at most 2C times
its uniform value difference. Here C is the actual ν h D budget.
This is a necessary part of fixed-target secant analysis; it does
not certify a normal multiplier gap. -/
theorem numerical_aligned_source_secant {P : State→State} {A C L E : ℝ} {S Y : Plane→ℝ}
    (C0 : 0≤C) (L1 : 1≤L) (small : C*L≤1/2)
    (capS : ∀ z, |S z|≤A+1) (capY : ∀ z, |Y z|≤A+1)
    (slopeS : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (slopeY : ∀ z u, |Y z-Y u|≤L*‖z-u‖)
    (diff : ∀ z, |S z-Y z|≤E)
    (jet : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 C (fun q=>(P q).1-q.1) p) :
    ∃ σ τ : Plane→Plane,
      Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
      Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
      (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
      ∀ z, ‖σ z-τ z‖≤2*C*E := by
  obtain ⟨σ,sl,sr,slo,si⟩ := numerical_graph_base_inverse C0 L1 small capS slopeS jet
  obtain ⟨τ,tl,tr,_,ti⟩ := numerical_graph_base_inverse C0 L1 small capY slopeY jet
  refine ⟨σ,τ,sl,sr,tl,tr,si,ti,fun z=>?_⟩
  let u := τ z
  have d := ambient_base_increment_lipschitz jet (u,Y u) (u,S u) (capY u) (capS u)
  have eq : ‖((u,Y u):State)-(u,S u)‖=|S u-Y u| := by
    change max ‖u-u‖ |Y u-S u|=_
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _),abs_sub_comm]
  rw [eq] at d
  have h : ‖numericalGraphBase P S (σ z)-numericalGraphBase P S (τ z)‖≤C*E := by
    have e := (d.trans (mul_le_mul_of_nonneg_left (diff u) C0))
    change ‖numericalGraphBase P Y u-u-(numericalGraphBase P S u-u)‖≤C*E at e
    rw [sub_sub_sub_cancel_right] at e
    have y : numericalGraphBase P Y u=z := tr z
    rw [y] at e
    have sr' : numericalGraphBase P S (σ z)=z := sr z
    rw [sr']
    exact e
  exact (slo (σ z) (τ z)).trans ((mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.MatchedCommonHermiteEndpointMotion
import all RKPilot.GeneralTableau.MatchedCommonActualHermiteQuadrature
import all RKPilot.GeneralTableau.MatchedCommonRetainedHermiteJointResidual

/-! R33. The true differentiated finite Green identity. The
multiplier times the actual gap is neither omitted nor replaced
by a continuous transport. The product derivative of the value
remainder is estimated separately from the R32 derivative mass. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open scoped Topology ContDiff BigOperators
noncomputable section

theorem retained_prefix_column_succ (A : RetainedHermiteMotion) (I : Set ℝ)
    (L : ℝ) (k : ℕ) (nonzero : A.m k L≠0) :
    retainedHermitePrefixColumn A I L (k+1)=
      retainedHermitePrefixColumn A I L k*A.m k L+
        retainedHermitePrefix A k L*derivWithin (A.m k) I L := by
  unfold retainedHermitePrefixColumn retainedHermitePrefix
  rw [prod_range_succ,sum_range_succ]
  field_simp [nonzero]

/-- Exact summation by parts of the actual multiplier variation.
Every e is the true divided gap at its own retained source.
This is an identity, not an absolute estimate or cancellation
hypothesis about the gap. -/
theorem retained_multiplier_gap_identity {A : RetainedHermiteMotion} {I : Set ℝ}
    {L : ℝ} {N : ℕ}
    (nonzero : ∀ k<N,A.m k L≠0)
    (cell : ∀ k<N,A.e k L=A.m k L*A.e (k+1) L+A.rho k L) :
    let P := fun k=>retainedHermitePrefix A k L
    let dP := retainedHermitePrefixColumn A I L
    (∑ k∈range N,P k*derivWithin (A.m k) I L*A.e (k+1) L)=
      dP N*A.e N L+∑ k∈range N,dP k*A.rho k L := by
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  have step (k : ℕ) (hk : k∈range N) :
      P k*derivWithin (A.m k) I L*A.e (k+1) L=
        (dP (k+1)*A.e (k+1) L-dP k*A.e k L)+dP k*A.rho k L := by
    rw [show dP (k+1)=dP k*A.m k L+P k*derivWithin (A.m k) I L from
      retained_prefix_column_succ A I L k (nonzero k (mem_range.mp hk))]
    rw [show A.e k L=A.m k L*A.e (k+1) L+A.rho k L from cell k (mem_range.mp hk)]
    ring
  change (∑ k∈range N,P k*derivWithin (A.m k) I L*A.e (k+1) L)=_
  rw [sum_congr rfl step,sum_add_distrib,sum_range_sub (fun k=>dP k*A.e k L) N]
  have z : dP 0=0 := by unfold dP retainedHermitePrefixColumn; simp
  rw [z,zero_mul,sub_zero]

structure RetainedHermiteGreenDerivative (A : RetainedHermiteMotion) (I : Set ℝ)
    (L H s gamma : ℝ) (N : ℕ) : Prop where
  gapIdentity :
    (∑ k∈range N,retainedHermitePrefix A k L*derivWithin (A.m k) I L*A.e (k+1) L)=
      retainedHermitePrefixColumn A I L N*A.e N L+
        ∑ k∈range N,retainedHermitePrefixColumn A I L k*A.rho k L
  total : derivWithin (A.e 0) I L=
    retainedHermitePrefix A N L*derivWithin (A.e N) I L+
      retainedHermitePrefixColumn A I L N*A.e N L+
      (∑ k∈range N,(retainedHermitePrefixColumn A I L k*A.rem k L+
        retainedHermitePrefix A k L*derivWithin (A.rem k) I L))-
      s*H^3*gamma*derivWithin (retainedHermiteQuadrature A H N) I L

/-- Use R28's exact finite differentiated recurrence, R32's true
residual derivative and R30's derivative of the *whole* Hermite
quadrature. No differentiation of a pointwise value inequality. -/
theorem retained_hermite_green_derivative {A : RetainedHermiteMotion} {I : Set ℝ}
    {L H s gamma : ℝ} {N : ℕ}
    (_Hp : 0<H) (uid : UniqueDiffWithinAt ℝ I L)
    (nonzero : ∀ k<N,A.m k L≠0)
    (cell : ∀ k<N,A.e k L=A.m k L*A.e (k+1) L+A.rho k L)
    (der : ∀ k<N,derivWithin (A.e k) I L=A.m k L*derivWithin (A.e (k+1)) I L+
      derivWithin (A.m k) I L*A.e (k+1) L+derivWithin (A.rho k) I L)
    (remEq : ∀ k<N, A.rem k=fun l=>A.rho k l+s*H^4*gamma*FoldResidual.hermite (A.X k l))
    (remD : ∀ k<N, HasDerivWithinAt (A.rem k) (derivWithin (A.rem k) I L) I L)
    (xD : ∀ k<N,HasDerivWithinAt (A.X k) (derivWithin (A.X k) I L) I L)
    (hermiteD : derivWithin (retainedHermiteQuadrature A H N) I L=
      H*(∑ k∈range N,(retainedHermitePrefixColumn A I L k*FoldResidual.hermite (A.X k L)+
        retainedHermitePrefix A k L*(2*A.X k L*derivWithin (A.X k) I L)))) :
    RetainedHermiteGreenDerivative A I L H s gamma N := by
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  let D := fun k=>derivWithin (A.e k) I L
  let dm := fun k=>derivWithin (A.m k) I L
  let dR := fun k=>derivWithin (A.rho k) I L
  let dQ := fun k=>derivWithin (A.rem k) I L
  let G := s*H^4*gamma
  have gap := retained_multiplier_gap_identity (I:=I) nonzero cell
  refine ⟨gap,?_⟩
  have greenEq : D 0=P N*D N+∑ k∈range N,P k*(dm k*A.e (k+1) L+dR k) :=
    endpoint_green (m:=fun k=>A.m k L) (rho:=fun k=>dm k*A.e (k+1) L+dR k)
      (d:=D) (fun k hk=>by linarith only [der k hk])
  have split : ∑ k∈range N,P k*(dm k*A.e (k+1) L+dR k)=
      (∑ k∈range N,P k*dm k*A.e (k+1) L)+(∑ k∈range N,P k*dR k) := by
    simp only [mul_add,sum_add_distrib,mul_assoc]
  rw [split,gap] at greenEq
  have rEq (k : ℕ) (hk : k<N) : A.rho k=fun l=>A.rem k l-G*FoldResidual.hermite (A.X k l) := by
    funext l
    rw [remEq k hk]
    simp only
    ring
  have rD (k : ℕ) (hk : k<N) :
      dR k=dQ k-G*(2*A.X k L*derivWithin (A.X k) I L) := by
    have hD : HasDerivWithinAt (fun l=>FoldResidual.hermite (A.X k l))
        (2*A.X k L*derivWithin (A.X k) I L) I L := by
      unfold FoldResidual.hermite
      convert ((xD k hk).pow 2).sub_const (1/4) using 1
      simp
    have d := (remD k hk).sub (hD.const_mul G)
    change derivWithin (A.rho k) I L=_
    rw [rEq k hk]
    exact d.derivWithin uid
  have combine : (∑ k∈range N,dP k*A.rho k L)+(∑ k∈range N,P k*dR k)=
      (∑ k∈range N,(dP k*A.rem k L+P k*dQ k))-
        s*H^3*gamma*derivWithin (retainedHermiteQuadrature A H N) I L := by
    rw [←sum_add_distrib]
    have term (k : ℕ) (hk : k∈range N) :
        dP k*A.rho k L+P k*dR k=
        (dP k*A.rem k L+P k*dQ k)-
          G*(dP k*FoldResidual.hermite (A.X k L)+P k*(2*A.X k L*derivWithin (A.X k) I L)) := by
      rw [rEq k (mem_range.mp hk),rD k (mem_range.mp hk)]
      simp only
      ring
    rw [sum_congr rfl term,sum_sub_distrib,←mul_sum,hermiteD]
    unfold G
    ring
  change D 0=P N*D N+dP N*A.e N L+
    (∑ k∈range N,(dP k*A.rem k L+P k*dQ k))-
      s*H^3*gamma*derivWithin (retainedHermiteQuadrature A H N) I L
  linarith only [greenEq,combine]

theorem actual_retained_hermite_green_derivative {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B Bmix K C Kmesh Cl Kflow Cmult Claunch Mv center : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hl : L∈Icc U.Llo U.Lhi)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (quad : ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult Claunch Mv b N p V center)
    (joint : ActualRetainedHermiteJointResidual (ρ:=ρ) T U f w d r h L Bmix Kflow Cl Kmesh N p) :
    RetainedHermiteGreenDerivative (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) (outward w) (FoldResidual.gamma T) N := by
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let I := Icc U.Llo U.Lhi
  let H := h*r
  have nonzero (k : ℕ) (hk : k<N) : A.m k L≠0 := (finite.2.1 k hk).1.ne'
  have remEq (k : ℕ) (_hk : k<N) :
      A.rem k=fun l=>A.rho k l+outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (A.X k l) := rfl
  have remD (k : ℕ) (hk : k<N) : HasDerivWithinAt (A.rem k) (derivWithin (A.rem k) I L) I L := by
    have e := joint k hk
    exact e.2.1.symm ▸ e.1
  obtain ⟨_,sharp,_,_,_,ADread,_,_,_⟩ := quad
  have xD (k : ℕ) (hk : k<N) : HasDerivWithinAt (A.X k) (derivWithin (A.X k) I L) I L :=
    (sharp k hk).2.2.2.2.1
  exact retained_hermite_green_derivative (mul_pos hp rp) (uniqueDiffOn_Icc valid.2.1 L hl)
    nonzero (fun k hk=>(finite.1 k hk).1) (fun k hk=>(finite.1 k hk).2) remEq remD xD ADread

/-- The product derivative of the *value* remainder. Its polynomial
degree is seven (the cubic residual times the fourth-degree actual
prefix derivative bound), not the R32 degree-24 derivative mass. -/
theorem retained_product_remainder_mass {A : RetainedHermiteMotion} {I : Set ℝ}
    {L H r C R Cm : ℝ} {N : ℕ} (b : Rates)
    (Hp : 0<H) (H1 : H≤1) (rp : 0<r) (C0 : 0≤C) (R0 : 0≤R) (Cm0 : 0≤Cm)
    (zero : A.z 0 L=0) (nodes : ∀ j≤N,0≤A.z j L)
    (mesh : ∀ k<N,A.z (k+1) L-A.z k L∈Icc (H/8) (3*H))
    (pre : ∀ j≤N,0<retainedHermitePrefix A j L ∧
      retainedHermitePrefix A j L≤transportAmplitude b*Real.exp (-b.exponent*(A.z j L)^2))
    (pD : ∀ j≤N, |retainedHermitePrefixColumn A I L j|≤16*Cm*r*retainedHermitePrefix A j L*(6+A.z j L)^4)
    (res : ∀ k<N, |A.rem k L|≤C*H^3*R*(6+A.z (k+1) L)^3) :
    (∑ k∈range N,|retainedHermitePrefixColumn A I L k*A.rem k L|)≤
      16*Cm*C*retainedPolynomialMass b 7*H^2*r*R := by
  let z := fun k=>A.z k L
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  have mass := retained_polynomial_mass (p:=7) (z:=z) (P:=P) b Hp H1 zero nodes mesh pre
  have bd (k : ℕ) (hk : k∈range N) :
      |dP k*A.rem k L|≤(16*Cm*C*H^2*r*R)*(H*(P k*(6+z (k+1))^7)) := by
    have hl := mem_range.mp hk
    have kn := nodes k hl.le
    have zn := nodes (k+1) (by omega)
    have mono := mesh_mono (z:=z) Hp mesh (by omega : k≤k+1) (by omega : k+1≤N)
    have pow := pow_le_pow_left₀ (show 0≤6+z k by positivity)
      (show 6+z k≤6+z (k+1) by linarith only [mono]) 4
    have pp := (pre k hl.le).1.le
    have d := (pD k hl.le).trans (mul_le_mul_of_nonneg_left pow (show 0≤16*Cm*r*P k by positivity))
    rw [abs_mul]
    exact (mul_le_mul d (res k hl) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have sum := sum_le_sum bd
  rw [←mul_sum,←mul_sum] at sum
  exact sum.trans ((mul_le_mul_of_nonneg_left mass (show 0≤16*Cm*C*H^2*r*R by positivity)).trans_eq (by ring))

def retainedJointColumnBudget (U : Uniform) (Bmix Kflow Cl Kmesh : ℝ) (b : Rates) : ℝ :=
  (2:ℝ)^24*jointHermiteResidualBudget U Bmix Kflow Cl Kmesh*jointHermiteMassBudget b

def retainedProductColumnBudget (U : Uniform) (B Cmult : ℝ) (b : Rates) : ℝ :=
  128*Cmult*hermiteResidualBudget U B*retainedPolynomialMass b 7

def retainedHermiteQuadratureColumnBudget (Cmult Kmesh Cl : ℝ) (b : Rates) : ℝ :=
  (16*Cmult+2*(2*Kmesh+2*Cl))*finiteHermiteSixthMass b

structure RetainedHermiteDerivativeMass (A : RetainedHermiteMotion) (I : Set ℝ)
    (L H r R Cjoint Cprod Cquad : ℝ) (N : ℕ) : Prop where
  productMass : (∑ k∈range N,|retainedHermitePrefixColumn A I L k*A.rem k L|)≤Cprod*H^2*r*R
  jointMass : (∑ k∈range N,retainedHermitePrefix A k L*|derivWithin (A.rem k) I L|)≤Cjoint*H^2*r
  quadratureRate : |derivWithin (retainedHermiteQuadrature A H N) I L|≤Cquad*r

theorem actual_retained_hermite_derivative_mass {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B Bmix K C Kmesh Cl Kflow Cmult Claunch Mv center E : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (B1 : 1≤B) (Bm1 : 1≤Bmix) (Km0 : 0≤Kmesh) (Cl0 : 0≤Cl) (Kf0 : 0≤Kflow) (Cm0 : 0≤Cmult)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (old : ActualRetainedHermiteComparison (ρ:=ρ) T U f w d r h L B Claunch Mv b N p V center E)
    (quad : ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult Claunch Mv b N p V center)
    (joint : ActualRetainedHermiteJointResidual (ρ:=ρ) T U f w d r h L Bmix Kflow Cl Kmesh N p) :
    RetainedHermiteDerivativeMass (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) (Icc U.Llo U.Lhi)
      L (h*r) r (hermiteValueScale r h L) (retainedJointColumnBudget U Bmix Kflow Cl Kmesh b)
      (retainedProductColumnBudget U B Cmult b) (retainedHermiteQuadratureColumnBudget Cmult Kmesh Cl b) N := by
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let R := hermiteValueScale r h L
  have Hp := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have B0 := (hermite_residual_budget_pos valid B1).le
  have R0 : 0≤R := by unfold R hermiteValueScale; positivity
  have val := actual_retained_hermite_value_forcing valid rp hp H1 B1 old quad
  have chart := quad.1
  have jointMass := actual_hermite_joint_forcing_mass b rp hp r1 h1
    (joint_hermite_residual_budget_nonneg (zero_le_one.trans Bm1) Kf0 Cl0 Km0) chart finite joint
  obtain ⟨_,_,_,pD,_,ADread,ADbound,_,_⟩ := quad
  have pder (j : ℕ) (hj : j≤N) : |retainedHermitePrefixColumn A I L j|≤
      16*Cmult*r*retainedHermitePrefix A j L*(6+A.z j L)^4 := (pD j hj).2
  have pre : ∀ j≤N,0<retainedHermitePrefix A j L ∧
      retainedHermitePrefix A j L≤transportAmplitude b*Real.exp (-b.exponent*(A.z j L)^2) := finite.2.2.1
  have prodMass := retained_product_remainder_mass (A:=A) (I:=I) b Hp H1 rp
    (show 0≤8*hermiteResidualBudget U B by positivity) R0 Cm0 chart.1 chart.2.1 chart.2.2.1 pre pder val.remainder
  refine ⟨prodMass.trans_eq (by unfold retainedProductColumnBudget; ring),jointMass,?_⟩
  change |derivWithin (retainedHermiteQuadrature A H N) I L|≤_
  exact ADread.symm ▸ ADbound

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusResidual

/-! R34. Replace the full residual quotient in the finite stopped
Green expression by its zero-step coefficient, retaining the actual
numeric prefix and the true moving terminal. No limit of either
the prefix or the stopping section is taken here. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open A06 FoldResidual
open scoped ContDiff Topology BigOperators
noncomputable section

def retainedFixedRadiusCoefficient {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) (p : ℕ→ℝ→Plane) (k : ℕ) (l : ℝ) : ℝ :=
  fixedRadiusActualCoefficient T U f w r ((p k l).1/r) l

def retainedFixedRadiusQuotient {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (p : ℕ→ℝ→Plane) (k : ℕ) : ℝ→ℝ :=
  actualFixedRadiusQuotient (ρ:=ρ) T U f w d r h (fun l=>(p k l).1)

def retainedFixedRadiusForcingError {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) (l : ℝ) : ℝ :=
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  (h*r)*(∑ k∈range N,retainedHermitePrefix A k l*
    (retainedFixedRadiusQuotient (ρ:=ρ) T U f w d r h p k l-retainedFixedRadiusCoefficient T U f w r p k l))

def retainedFixedRadiusStoppedExpression {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (l : ℝ) : ℝ :=
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  retainedHermitePrefix A N l*(retainedHermiteCorrection V w (p N) l-heightShift T)-
    outward w*(h*r)*(∑ k∈range N,retainedHermitePrefix A k l*retainedFixedRadiusCoefficient T U f w r p k l)

def ActualRetainedFixedRadiusResidual {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h L Cstar : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) : Prop :=
  ∀ k<N, FixedRadiusResidualComparison (ρ:=ρ) T U f w d r h L Cstar (fun l=>(p k l).1)

/-- The full quotient derivative is compared to the full coefficient
on every actual moving target of the original retained chain. -/
theorem actual_retained_fixed_radius_residual {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {d r h0 B Cl Kmesh Kflow : ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (upper : HermiteMixedFaces T U d r h0 B) :
    ∃ Cstar>0, ∀ (f : Selection) (w : Wing) (h L C Cx Cmult : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane),
      HermiteMixedFaces T U d r h B → h≤h0 →
      ActualFlowComparatorGeometry U f w r →
      (∀ z∈comparatorRectangle U, |comparatorFlowDetuning U f w z|≤Kflow*r^3) →
      ComparatorPhysicalCells (ρ:=ρ) T U d r h C →
      ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl →
      ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p →
      ActualRetainedFixedRadiusResidual (ρ:=ρ) T U f w d r h L Cstar N p := by
  obtain ⟨Cstar,Cp,one⟩ := actual_fixed_radius_residual_comparison (ρ:=ρ) valid region B1 ord rows inv weights Cl0 Km0 Kf0 upper
  refine ⟨Cstar,Cp,?_⟩
  intro f w h L C Cx Cmult N p faces hmax geom param cells inverse chart k hk
  exact one f w h L C Cx (p (k+1) L) (p k L) (fun l=>(p k l).1)
    faces hmax geom param cells inverse (chart.2.2.2 k hk).1

set_option maxHeartbeats 2000000 in
/-- Both product-derivative terms of the *full quotient error* are
summed with the actual multiplier. There is no Hermite subtraction
or small-radius tail replacement. -/
theorem actual_retained_fixed_radius_forcing_error {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B K C Kmesh Cl Cmult Claunch Mv Cstar center : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (hl : L∈Icc U.Llo U.Lhi) (Cs0 : 0≤Cstar) (Cm0 : 0≤Cmult)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (quad : ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult Claunch Mv b N p V center)
    (each : ActualRetainedFixedRadiusResidual (ρ:=ρ) T U f w d r h L Cstar N p) :
    let I := Icc U.Llo U.Lhi
    let H := h*r
    let F := retainedFixedRadiusForcingError (ρ:=ρ) T U f w d r h N p
    HasDerivWithinAt F (derivWithin F I L) I L ∧
    |F L|≤Cstar*H*retainedPolynomialMass b 0 ∧
    |derivWithin F I L|≤Cstar*H*(retainedPolynomialMass b 0+16*Cmult*r*retainedPolynomialMass b 4) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let z := fun k=>A.z k L
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  let F := retainedFixedRadiusForcingError (ρ:=ρ) T U f w d r h N p
  let E := fun k l=>retainedFixedRadiusQuotient (ρ:=ρ) T U f w d r h p k l-retainedFixedRadiusCoefficient T U f w r p k l
  let dE := fun k=>derivWithin (E k) I L
  let DF := H*(∑ k∈range N,(dP k*E k L+P k*dE k))
  have Hp : 0<H := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have pre : ∀ j≤N,0<P j ∧ P j≤transportAmplitude b*Real.exp (-b.exponent*(z j)^2) := finite.2.2.1
  obtain ⟨chart,_,_,pd,_,_,_,_,_⟩ := quad
  have pD (j : ℕ) (hj : j≤N) : HasDerivWithinAt (retainedHermitePrefix A j) (dP j) I L ∧
      |dP j|≤16*Cmult*r*P j*(6+z j)^4 := pd j hj
  have mass0 := retained_polynomial_mass (p:=0) (z:=z) (P:=P) b Hp H1 chart.1 chart.2.1 chart.2.2.1 pre
  simp only [pow_zero,mul_one] at mass0
  have mass4 := retained_polynomial_mass (p:=4) (z:=z) (P:=P) b Hp H1 chart.1 chart.2.1 chart.2.2.1 pre
  have eD (k : ℕ) (hk : k<N) : HasDerivWithinAt (E k) (dE k) I L ∧
      |E k L|≤Cstar*H ∧ |dE k|≤Cstar*H := by
    have e := each k hk
    have d := e.actualColumn.sub e.limitColumn
    have dd : HasDerivWithinAt (E k) _ I L := d
    have eq := dd.derivWithin uid
    change dE k=_ at eq
    refine ⟨?_,e.value,?_⟩
    · rw [eq]; exact dd
    · rw [eq]; exact e.derivative
  have fD : HasDerivWithinAt F DF I L := by
    have td (k : ℕ) (hk : k∈range N) : HasDerivWithinAt
        (fun l=>retainedHermitePrefix A k l*E k l) (dP k*E k L+P k*dE k) I L :=
      (pD k (mem_range.mp hk).le).1.mul (eD k (mem_range.mp hk)).1
    exact (HasDerivWithinAt.fun_sum (u:=range N) td).const_mul H
  have vb (k : ℕ) (hk : k∈range N) : |P k*E k L|≤Cstar*H*P k := by
    rw [abs_mul,abs_of_pos (pre k (mem_range.mp hk).le).1]
    exact (mul_le_mul_of_nonneg_left (eD k (mem_range.mp hk)).2.1 (pre k (mem_range.mp hk).le).1.le).trans_eq (by ring)
  have db (k : ℕ) (hk : k∈range N) : |dP k*E k L+P k*dE k|≤
      Cstar*H*(P k+16*Cmult*r*(P k*(6+z (k+1))^4)) := by
    have kn := mem_range.mp hk
    have mono := mesh_mono (z:=z) Hp chart.2.2.1 (by omega : k≤k+1) (by omega : k+1≤N)
    have p0 := (pre k kn.le).1.le
    have zd := chart.2.1 k kn.le
    have zn := chart.2.1 (k+1) (by omega)
    have e := (pD k kn.le).2
    have e' : |dP k|≤16*Cmult*r*P k*(6+z (k+1))^4 := e.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by change 0≤6+z k; have e : 0≤z k := zd; linarith only [e]) (by linarith only [mono]) 4) (by positivity))
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg p0]
    calc
      _≤(16*Cmult*r*P k*(6+z (k+1))^4)*(Cstar*H)+P k*(Cstar*H) := by
        gcongr <;> first | exact (eD k kn).2.1 | exact (eD k kn).2.2
      _=_ := by ring
  refine ⟨(fD.derivWithin uid).symm ▸ fD,?_,?_⟩
  · change |H*(∑ k∈range N,P k*E k L)|≤_
    rw [abs_mul,abs_of_pos Hp]
    have e := (abs_sum_le_sum_abs ..).trans (sum_le_sum vb)
    rw [←mul_sum] at e
    have e' := mul_le_mul_of_nonneg_left e Hp.le
    have m := mul_le_mul_of_nonneg_left mass0 (show 0≤Cstar*H by positivity)
    nlinarith only [e',m]
  · rw [fD.derivWithin uid]
    change |H*(∑ k∈range N,(dP k*E k L+P k*dE k))|≤_
    rw [abs_mul,abs_of_pos Hp]
    have e := (abs_sum_le_sum_abs ..).trans (sum_le_sum db)
    have rhs : (∑ k∈range N,(P k+16*Cmult*r*(P k*(6+z (k+1))^4)))=
        (∑ k∈range N,P k)+16*Cmult*r*(∑ k∈range N,P k*(6+z (k+1))^4) := by
      rw [sum_add_distrib,←mul_sum]
    rw [←mul_sum,rhs] at e
    have e' := mul_le_mul_of_nonneg_left e Hp.le
    have m0 := mul_le_mul_of_nonneg_left mass0 (show 0≤Cstar*H by positivity)
    have m4 := mul_le_mul_of_nonneg_left mass4 (show 0≤Cstar*H*(16*Cmult*r) by positivity)
    nlinarith only [e',m0,m4]


/-- Exact value and column of the normalized finite Green expression.
The formula includes the true multiplier-gap term: R28's differentiated
recurrence and R33's gap identity are used, not a differentiated bound. -/
theorem retained_fixed_radius_green_readback {A : RetainedHermiteMotion} {I : Set ℝ}
    {L H : ℝ} {N : ℕ} {cn : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (hl : L∈I)
    (center : HermiteCenterReadback A I L H cn)
    (nonzero : ∀ k<N,A.m k L≠0)
    (cell : ∀ k<N,A.e k L=A.m k L*A.e (k+1) L+A.rho k L)
    (der : ∀ k<N,derivWithin (A.e k) I L=A.m k L*derivWithin (A.e (k+1)) I L+
      derivWithin (A.m k) I L*A.e (k+1) L+derivWithin (A.rho k) I L)
    (pD : ∀ j≤N,HasDerivWithinAt (retainedHermitePrefix A j) (retainedHermitePrefixColumn A I L j) I L)
    (eD : HasDerivWithinAt (A.e N) (derivWithin (A.e N) I L) I L)
    (rD : ∀ k<N,HasDerivWithinAt (A.rho k) (derivWithin (A.rho k) I L) I L) :
    let G := fun l=>(retainedHermitePrefix A N l*A.e N l+
      ∑ k∈range N,retainedHermitePrefix A k l*A.rho k l)/H^2
    cn L=G L ∧ HasDerivWithinAt G (derivWithin cn I L) I L := by
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  let D := fun k=>derivWithin (A.e k) I L
  let dR := fun k=>derivWithin (A.rho k) I L
  let G := fun l=>(retainedHermitePrefix A N l*A.e N l+
    ∑ k∈range N,retainedHermitePrefix A k l*A.rho k l)/H^2
  have val : A.e 0 L=P N*A.e N L+∑ k∈range N,P k*A.rho k L := endpoint_green cell
  have v : cn L=G L := by
    rw [←center.germ.eq_of_nhdsWithin hl]
    rw [val]
  have g := retained_multiplier_gap_identity (I:=I) nonzero cell
  have dg : D 0=P N*D N+∑ k∈range N,P k*(derivWithin (A.m k) I L*A.e (k+1) L+dR k) :=
    endpoint_green (m:=fun k=>A.m k L) (rho:=fun k=>derivWithin (A.m k) I L*A.e (k+1) L+dR k)
      (d:=D) (fun k hk=>by linarith only [der k hk])
  have split : (∑ k∈range N,P k*(derivWithin (A.m k) I L*A.e (k+1) L+dR k))=
      (∑ k∈range N,P k*derivWithin (A.m k) I L*A.e (k+1) L)+∑ k∈range N,P k*dR k := by
    simp only [mul_add,sum_add_distrib,mul_assoc]
  rw [split,g] at dg
  have term (k : ℕ) (hk : k∈range N) : HasDerivWithinAt
      (fun l=>retainedHermitePrefix A k l*A.rho k l) (dP k*A.rho k L+P k*dR k) I L :=
    (pD k (mem_range.mp hk).le).mul (rD k (mem_range.mp hk))
  have Gd : HasDerivWithinAt G ((dP N*A.e N L+P N*D N+
      ∑ k∈range N,(dP k*A.rho k L+P k*dR k))/H^2) I L :=
    (((pD N le_rfl).mul eD).add (HasDerivWithinAt.fun_sum (u:=range N) term)).div_const (H^2)
  refine ⟨v,?_⟩
  rw [center.column.derivWithin uid]
  change HasDerivWithinAt G (D 0/H^2) I L
  rw [dg]
  convert Gd using 1
  rw [sum_add_distrib]
  ring

set_option maxHeartbeats 2500000 in
/-- At the true selected center, the fixed-r full cubic coefficient
can replace every quotient in the stopped Green formula. The actual
moving correction V at the inherited terminal is retained in the
comparison. Its launch error is O(h) after normalization. -/
theorem actual_retained_fixed_radius_stopped_center {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B K C Kmesh Cl Cmult Claunch Mv Cstar : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ} {center E : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (hl : L∈Icc U.Llo U.Lhi) (Cs0 : 0≤Cstar) (Cm0 : 0≤Cmult)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (quad : ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult Claunch Mv b N p V (center L))
    (each : ActualRetainedFixedRadiusResidual (ρ:=ρ) T U f w d r h L Cstar N p)
    (centerData : HermiteCenterReadback (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) (normalizedHermiteCenter T f w r h center))
    (endData : HermiteTerminalReadback (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) r (heightShift T) Claunch h Mv Kmesh U.δ N
      (retainedHermiteCorrection V w (p N)) E) :
    let I := Icc U.Llo U.Lhi
    let H := h*r
    let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
    let P := fun k=>retainedHermitePrefix A k L
    let dP := retainedHermitePrefixColumn A I L
    let cn := normalizedHermiteCenter T f w r h center
    let F0 := retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h N p V
    HasDerivWithinAt F0 (derivWithin F0 I L) I L ∧
    |cn L-F0 L|≤Cstar*H*retainedPolynomialMass b 0+P N*Claunch*h ∧
    |derivWithin cn I L-derivWithin F0 I L|≤
      Cstar*H*(retainedPolynomialMass b 0+16*Cmult*r*retainedPolynomialMass b 4)+
      (P N+|dP N|)*Claunch*h := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  let cn := normalizedHermiteCenter T f w r h center
  let F0 := retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h N p V
  let F := retainedFixedRadiusForcingError (ρ:=ρ) T U f w d r h N p
  let q := heightShift T
  let v := retainedHermiteCorrection V w (p N)
  let s := outward w
  let G := fun l=>(retainedHermitePrefix A N l*A.e N l+
    ∑ k∈range N,retainedHermitePrefix A k l*A.rho k l)/H^2
  let J := fun l=>retainedHermitePrefix A N l*E l/(h^2*r^4)
  let dJ := (dP N*E L+P N*derivWithin E I L)/(h^2*r^4)
  have Hp : 0<H := mul_pos hp rp
  have Hn := ne_of_gt Hp
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have sa : |s|=1 := outward_abs w
  have sq : s^2=1 := by rw [←sq_abs,sa]; norm_num
  have ss := actual_retained_fixed_radius_forcing_error valid rp hp r1 h1 hl Cs0 Cm0 finite quad each
  have pre : ∀ j≤N,0<P j ∧ _ := finite.2.2.1
  have pD (j : ℕ) (hj : j≤N) : HasDerivWithinAt (retainedHermitePrefix A j) (dP j) I L :=
    (quad.2.2.2.1 j hj).1
  have rhoEq (k : ℕ) : A.rho k=fun l=>-s*H^3*retainedFixedRadiusQuotient (ρ:=ρ) T U f w d r h p k l := by
    funext l
    change A.rho k l=-s*H^3*(-s*A.rho k l/H^3)
    field_simp [Hn]
    linear_combination -(A.rho k l)*sq
  have rD (k : ℕ) (hk : k<N) : HasDerivWithinAt (A.rho k) (derivWithin (A.rho k) I L) I L := by
    have e := (each k hk).actualColumn
    have de : HasDerivWithinAt (retainedFixedRadiusQuotient (ρ:=ρ) T U f w d r h p k) _ I L := e
    rw [rhoEq]
    exact (de.const_mul (-s*H^3)).differentiableWithinAt.hasDerivWithinAt
  have green := retained_fixed_radius_green_readback (A:=A) (H:=H) uid hl centerData
    (fun k hk=>ne_of_gt (finite.2.1 k hk).1) (fun k hk=>(finite.1 k hk).1)
    (fun k hk=>(finite.1 k hk).2) pD endData.column.differentiableWithinAt.hasDerivWithinAt rD
  have Jd : HasDerivWithinAt J dJ I L := ((pD N le_rfl).mul endData.launchColumn).div_const (h^2*r^4)
  have eq : F0=ᶠ[𝓝[I] L] fun l=>G l-J l+s*F l := by
    filter_upwards [endData.germ] with l he
    let Pₗ := fun k=>retainedHermitePrefix A k l
    let R := fun k=>retainedFixedRadiusQuotient (ρ:=ρ) T U f w d r h p k l
    let Q := fun k=>retainedFixedRadiusCoefficient T U f w r p k l
    change Pₗ N*(v l-q)-s*H*(∑ k∈range N,Pₗ k*Q k)=
      (Pₗ N*A.e N l+∑ k∈range N,Pₗ k*A.rho k l)/H^2-
        Pₗ N*E l/(h^2*r^4)+s*(H*(∑ k∈range N,Pₗ k*(R k-Q k)))
    change A.e N l=H^2*(v l-q)+E l/r^2 at he
    rw [he]
    have re : (∑ k∈range N,Pₗ k*A.rho k l)=-s*H^3*(∑ k∈range N,Pₗ k*R k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [rhoEq]
      change Pₗ k*(-s*H^3*R k)=_
      ring
    rw [re]
    have de : (∑ k∈range N,Pₗ k*(R k-Q k))=(∑ k∈range N,Pₗ k*R k)-(∑ k∈range N,Pₗ k*Q k) := by
      simp only [mul_sub,sum_sub_distrib]
    rw [de]
    unfold H
    field_simp [hp.ne',rp.ne']
    ring
  have atL := eq.eq_of_nhdsWithin hl
  have sd : HasDerivWithinAt F0 (derivWithin cn I L-dJ+s*derivWithin F I L) I L :=
    ((green.2.sub Jd).add (ss.1.const_mul s)).congr_of_eventuallyEq eq atL
  have pp := (pre N le_rfl).1
  have Jb : |J L|≤P N*Claunch*h := by
    unfold J
    rw [abs_div,abs_of_pos (show 0<h^2*r^4 by positivity),abs_mul,abs_of_pos pp,
      div_le_iff₀ (show 0<h^2*r^4 by positivity)]
    exact (mul_le_mul_of_nonneg_left endData.launchValue pp.le).trans_eq (by ring)
  have dJb : |dJ|≤(P N+|dP N|)*Claunch*h := by
    unfold dJ
    rw [abs_div,abs_of_pos (show 0<h^2*r^4 by positivity),div_le_iff₀ (show 0<h^2*r^4 by positivity)]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos pp]
    calc
      _≤|dP N| *(Claunch*h^3*r^4)+P N*(Claunch*h^3*r^4) :=
        add_le_add (mul_le_mul_of_nonneg_left endData.launchValue (abs_nonneg _))
          (mul_le_mul_of_nonneg_left endData.launchRate pp.le)
      _=_ := by ring
  refine ⟨sd.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · change |cn L-F0 L|≤_
    have gl : cn L=G L := green.1
    rw [atL,←gl]
    rw [show cn L-(cn L-J L+s*F L)=J L-s*F L by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,sa,one_mul]
    exact (add_le_add Jb ss.2.1).trans_eq (by ring)
  · change |derivWithin cn I L-derivWithin F0 I L|≤_
    rw [sd.derivWithin uid]
    rw [show derivWithin cn I L-(derivWithin cn I L-dJ+s*derivWithin F I L)=
      dJ-s*derivWithin F I L by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,sa,one_mul]
    exact (add_le_add dJb ss.2.2).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

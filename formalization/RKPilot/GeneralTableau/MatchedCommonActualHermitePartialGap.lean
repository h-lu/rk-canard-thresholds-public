module
public import RKPilot.GeneralTableau.MatchedCommonRetainedHermiteJointResidual
import all RKPilot.GeneralTableau.MatchedCommonHermiteCenterTransport
import all RKPilot.GeneralTableau.MatchedCommonHermiteQuadratureSum
import all RKPilot.GeneralTableau.SharpChain

/-! R33. The *actual* finite gap at any retained node, with its
original moving launch kept separate. The R29 value recurrence,
not a derivative estimate, controls the multiplier forcing. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Literal functions on one retained fixed-count parameter chart.
The node height gap is in divided, not normalized, height. -/
structure RetainedHermiteMotion where
  z : ℕ→ℝ→ℝ
  e : ℕ→ℝ→ℝ
  m : ℕ→ℝ→ℝ
  rho : ℕ→ℝ→ℝ
  X : ℕ→ℝ→ℝ
  rem : ℕ→ℝ→ℝ

def actualRetainedHermiteMotion {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (p : ℕ→ℝ→Plane) : RetainedHermiteMotion :=
  ⟨fun k l=>(p k l).1/r, fun k=>movingFiniteError T f w r h (p k),
    fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k),
    fun k=>movingFiniteResidual (ρ:=ρ) T U f w d r h (p k),
    fun k l=>movingAlignedSource (ρ:=ρ) T U f w d r h (p k) l/r,
    fun k=>retainedHermiteRemainder (ρ:=ρ) T U f w d r h (p k)⟩

def retainedHermitePrefix (A : RetainedHermiteMotion) (j : ℕ) (l : ℝ) : ℝ :=
  ∏ k∈range j,A.m k l

def retainedHermitePrefixColumn (A : RetainedHermiteMotion) (I : Set ℝ) (L : ℝ) (j : ℕ) : ℝ :=
  retainedHermitePrefix A j L*(∑ k∈range j,derivWithin (A.m k) I L/A.m k L)

def retainedHermiteQuadrature (A : RetainedHermiteMotion) (H : ℝ) (N : ℕ) (l : ℝ) : ℝ :=
  H*(∑ k∈range N,retainedHermitePrefix A k l*FoldResidual.hermite (A.X k l))

def retainedHermiteSegment (A : RetainedHermiteMotion) (L : ℝ) (i j : ℕ) : ℝ :=
  segmentWeight (fun k=>A.m k L) i j

def hermiteValueScale (r h L : ℝ) : ℝ := r^2+r*|L|+(h*r)^2

def hermiteRawResidualBudget {n : ℕ} (T : Table n) (U : Uniform) (B r h L : ℝ) : ℝ :=
  8*hermiteResidualBudget U B*hermiteValueScale r h L+(h*r)*|FoldResidual.gamma T|

def hermiteTerminalBudget {n : ℕ} (T : Table n) (h Claunch Mv : ℝ) : ℝ :=
  Mv+|heightShift T|+Claunch*h

def retainedPolynomialMass (b : Rates) (p : ℕ) : ℝ :=
  transportAmplitude b*6^p*momentBudget b.exponent p

theorem retained_polynomial_mass_nonneg (b : Rates) (p : ℕ) :
    0≤retainedPolynomialMass b p := by
  have ap : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have := (momentBudget_pos ap p).le
  have A0 : 0≤transportAmplitude b := (Real.exp_pos _).le
  unfold retainedPolynomialMass
  positivity

/-- The degree may increase when multiplying two already proved
polynomial weights. This is the R28 Gaussian on the actual mesh. -/
theorem retained_polynomial_mass {N p : ℕ} {H : ℝ} {z P : ℕ→ℝ}
    (b : Rates) (Hp : 0<H) (H1 : H≤1) (zero : z 0=0)
    (nodes : ∀ j≤N,0≤z j) (mesh : ∀ j<N,z (j+1)-z j∈Icc (H/8) (3*H))
    (pre : ∀ j≤N,0<P j ∧ P j≤transportAmplitude b*Real.exp (-b.exponent*(z j)^2)) :
    H*(∑ k∈range N,P k*(6+z (k+1))^p)≤retainedPolynomialMass b p := by
  have ap : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have A0 : 0≤transportAmplitude b := (Real.exp_pos _).le
  have a := mesh_gaussian_sum ap Hp H1 zero nodes mesh p
  have bd (k : ℕ) (hk : k∈range N) : P k*(6+z (k+1))^p≤
      (transportAmplitude b*6^p)*(Real.exp (-b.exponent*(z k)^2)*(1+z (k+1))^p) := by
    have z0 := nodes (k+1) (by have := mem_range.mp hk; omega)
    have v := pow_le_pow_left₀ (show 0≤6+z (k+1) by positivity)
      (show 6+z (k+1)≤6*(1+z (k+1)) by linarith only [z0]) p
    exact (mul_le_mul (pre k (mem_range.mp hk).le).2 v (by positivity) (by positivity)).trans_eq
      (by rw [mul_pow]; ring)
  have s := sum_le_sum bd
  rw [←mul_sum] at s
  have c := mul_le_mul_of_nonneg_left s Hp.le
  have d := mul_le_mul_of_nonneg_left a (show 0≤transportAmplitude b*6^p by positivity)
  unfold retainedPolynomialMass
  nlinarith only [c,d]

/-- Degree-three value residuals with the literal moving inverse
abscissa. Both the Hermite term and the smaller value remainder
come from R29. -/
structure RetainedHermiteValueForcing (A : RetainedHermiteMotion)
    (L H C R gamma : ℝ) (N : ℕ) : Prop where
  remainder : ∀ k<N, |A.rem k L|≤C*H^3*R*(6+A.z (k+1) L)^3
  raw : ∀ k<N, |A.rho k L|≤(C*R+H*|gamma|)*H^3*(6+A.z (k+1) L)^3

theorem actual_retained_hermite_value_forcing {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B K C Kmesh Cl Cmult Claunch Mv center E : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (H1 : h*r≤1) (B1 : 1≤B)
    (old : ActualRetainedHermiteComparison (ρ:=ρ) T U f w d r h L B Claunch Mv b N p V center E)
    (quad : ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult Claunch Mv b N p V center) :
    RetainedHermiteValueForcing (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      L (h*r) (8*hermiteResidualBudget U B) (hermiteValueScale r h L) (FoldResidual.gamma T) N := by
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let H := h*r
  let Bv := hermiteResidualBudget U B
  let R := hermiteValueScale r h L
  have H0 := (mul_pos hp rp).le
  have B0 := (hermite_residual_budget_pos valid B1).le
  have R0 : 0≤R := by unfold R hermiteValueScale; positivity
  have x0 (k : ℕ) (hk : k<N) : 0≤A.X k L := div_nonneg (old.1 k hk).1.1.le rp.le
  have nodes (k : ℕ) (hk : k≤N) : 0≤A.z k L := quad.1.2.1 k hk
  have gap (k : ℕ) (hk : k<N) : |A.X k L-A.z (k+1) L|≤5*H := (quad.2.1 k hk).2.2.2.1
  have rem (k : ℕ) (hk : k<N) : |A.rem k L|≤8*Bv*H^3*R*(6+A.z (k+1) L)^3 := by
    have e := (old.1 k hk).2.2.2
    change |A.rem k L|≤Bv*H^3*(1+2*A.X k L)^3*R at e
    have b : 1+2*A.X k L≤2*(6+A.z (k+1) L) := by linarith only [(abs_le.mp (gap k hk)).2,H1]
    have p := pow_le_pow_left₀ (show 0≤1+2*A.X k L by have := x0 k hk; positivity) b 3
    exact e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p
      (show 0≤Bv*H^3 by positivity)) R0).trans_eq (by ring))
  refine ⟨rem,?_⟩
  intro k hk
  have z0 := nodes (k+1) (by omega)
  let t := 6+A.z (k+1) L
  have t1 : 1≤t := by unfold t; linarith only [z0]
  have hb := hermite_abs_weight H1 (x0 k hk) z0 (gap k hk)
  have hb3 : |FoldResidual.hermite (A.X k L)|≤t^3 :=
    hb.trans (pow_le_pow_right₀ t1 (by decide))
  have eq : A.rho k L=A.rem k L-outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (A.X k L) := by
    unfold A actualRetainedHermiteMotion retainedHermiteRemainder H
    simp only
    ring
  rw [eq]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,outward_abs,one_mul,abs_of_nonneg (pow_nonneg H0 _)]
  exact (add_le_add (rem k hk) (mul_le_mul_of_nonneg_left hb3 (show 0≤H^4*|FoldResidual.gamma T| by positivity))).trans_eq
    (by unfold t; ring)

/-- Actual positive segment weights and the partial-chain gap.
The endpoint is kept with its exact segment multiplier, not
bounded initially by a step-independent arbitrary-graph error. -/
structure RetainedHermitePartialGap (A : RetainedHermiteMotion)
    (L H C T0 : ℝ) (b : Rates) (N : ℕ) : Prop where
  segment : ∀ i≤N, ∀ j∈Set.Icc i N,
    0<retainedHermiteSegment A L i j ∧
    retainedHermiteSegment A L i j≤transportAmplitude b*Real.exp (-b.exponent*((A.z j L)^2-(A.z i L)^2))
  terminal : |A.e N L|≤H^2*T0
  gap : ∀ i≤N,
    |A.e i L|≤C*retainedPolynomialMass b 3*H^2*(1+A.z i L)^3+
      retainedHermiteSegment A L i N*H^2*T0

theorem retained_hermite_partial_gap {A : RetainedHermiteMotion} {L H C T0 : ℝ} {N : ℕ}
    (b : Rates) (blo : b.lower=1/8) (bhi : b.upper=3)
    (Hp : 0<H) (H1 : H≤1) (C0 : 0≤C)
    (nodes : ∀ j≤N,0≤A.z j L)
    (mesh : ∀ j<N,A.z (j+1) L-A.z j L∈Icc (H/8) (3*H))
    (cell : ∀ k<N,A.e k L=A.m k L*A.e (k+1) L+A.rho k L)
    (factor : ∀ k<N,0<A.m k L ∧ Real.log (A.m k L)≤-b.decay*H*A.z (k+1) L+b.loss*H)
    (res : ∀ k<N, |A.rho k L|≤C*H^3*(6+A.z (k+1) L)^3)
    (term : |A.e N L|≤H^2*T0) :
    RetainedHermitePartialGap A L H C T0 b N := by
  let z := fun k=>A.z k L
  let m := fun k=>A.m k L
  let e := fun k=>A.e k L
  let R := fun k=>A.rho k L
  let S := retainedHermiteSegment A L
  have ap : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have A0 : 0≤transportAmplitude b := (Real.exp_pos _).le
  have seg (i : ℕ) (hi : i≤N) (j : ℕ) (hj : j∈Set.Icc i N) :
      0<S i j ∧ S i j≤transportAmplitude b*Real.exp (-b.exponent*(z j^2-z i^2)) := by
    have e := gaussian_segment b Hp (z:=z) (M:=m) hj.1 (nodes i hi)
      (fun k hk=>by
        have e := mesh k ((Finset.mem_Ico.mp hk).2.trans_le hj.2)
        rw [blo,bhi]
        exact ⟨by linarith only [e.1],e.2⟩)
      (fun k hk=>factor k ((Finset.mem_Ico.mp hk).2.trans_le hj.2))
    change 0<S i j ∧ S i j≤_ at e
    unfold Rates.envelope at e
    rw [sub_eq_add_neg,Real.exp_add,←transportAmplitude] at e
    simpa only [neg_mul] using e
  refine ⟨seg,term,?_⟩
  intro i hi
  have eq := suffix_green (A:=m) (rho:=R) (e:=e) hi cell
  change e i=S i N*e N+∑ j∈Finset.Ico i N,S i j*R j at eq
  have termB : |S i N*e N|≤S i N*H^2*T0 := by
    rw [abs_mul,abs_of_pos (seg i hi N ⟨hi,le_rfl⟩).1]
    exact (mul_le_mul_of_nonneg_left term (seg i hi N ⟨hi,le_rfl⟩).1.le).trans_eq (by ring)
  have cellB (j : ℕ) (hj : j∈Finset.Ico i N) :
      |S i j*R j|≤(C*transportAmplitude b*6^3*H^2)*
        (H*(Real.exp (-b.exponent*(z j^2-z i^2))*(1+z (j+1))^3)) := by
    have h := Finset.mem_Ico.mp hj
    have z0 := nodes (j+1) (by omega)
    have p := pow_le_pow_left₀ (show 0≤6+z (j+1) by positivity)
      (show 6+z (j+1)≤6*(1+z (j+1)) by linarith only [z0]) 3
    rw [abs_mul,abs_of_pos (seg i hi j ⟨h.1,h.2.le⟩).1]
    calc
      _≤(transportAmplitude b*Real.exp (-b.exponent*(z j^2-z i^2)))*(C*H^3*(6+z (j+1))^3) :=
        mul_le_mul (seg i hi j ⟨h.1,h.2.le⟩).2 (res j h.2) (abs_nonneg _) (by positivity)
      _≤(transportAmplitude b*Real.exp (-b.exponent*(z j^2-z i^2)))*(C*H^3*(6*(1+z (j+1)))^3) := by gcongr
      _=_ := by rw [mul_pow]; ring
  have sum := sum_le_sum cellB
  rw [←mul_sum,←mul_sum] at sum
  have mass := mesh_gaussian_suffix ap Hp H1 hi nodes mesh 3
  have bulk : ∑ j∈Finset.Ico i N,|S i j*R j|≤C*retainedPolynomialMass b 3*H^2*(1+z i)^3 :=
    sum.trans ((mul_le_mul_of_nonneg_left mass (show 0≤C*transportAmplitude b*6^3*H^2 by positivity)).trans_eq
      (by unfold retainedPolynomialMass; ring))
  change |e i|≤C*retainedPolynomialMass b 3*H^2*(1+z i)^3+S i N*H^2*T0
  rw [eq]
  linarith only [(abs_add_le (S i N*e N) (∑ j∈Finset.Ico i N,S i j*R j)),termB,
    (abs_sum_le_sum_abs (fun j=>S i j*R j) (Finset.Ico i N)).trans bulk]

/-- Apply the partial-chain proof to the same R29/R30 value data,
including their actual corrected moving launch. -/
theorem actual_retained_hermite_partial_gap {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B K C Kmesh Cl Cmult Claunch Mv center E : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (H1 : h*r≤1) (B1 : 1≤B)
    (blo : b.lower=1/8) (bhi : b.upper=3)
    (VB : ∀ z, |V z|≤Mv)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (old : ActualRetainedHermiteComparison (ρ:=ρ) T U f w d r h L B Claunch Mv b N p V center E)
    (quad : ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult Claunch Mv b N p V center) :
    RetainedHermitePartialGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      L (h*r) (hermiteRawResidualBudget T U B r h L) (hermiteTerminalBudget T h Claunch Mv) b N := by
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let H := h*r
  let q := heightShift T
  let Cρ := hermiteRawResidualBudget T U B r h L
  let T0 := hermiteTerminalBudget T h Claunch Mv
  have B0 := (hermite_residual_budget_pos valid B1).le
  have C0 : 0≤Cρ := by unfold Cρ hermiteRawResidualBudget hermiteValueScale; positivity
  have value := actual_retained_hermite_value_forcing valid rp hp H1 B1 old quad
  obtain ⟨_,_,_,_,_,endEq,endBd,_,_,_,_⟩ := old
  change A.e N L=H^2*(V (outward w*(p N L).1,L)-q)+E/r^2 at endEq
  have t : |A.e N L|≤H^2*T0 := by
    rw [endEq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg H),abs_div,abs_of_nonneg (sq_nonneg r)]
    have a : |V (outward w*(p N L).1,L)-q|≤Mv+|q| :=
      (abs_sub ..).trans (add_le_add (VB _) le_rfl)
    have b : |E|/r^2≤Claunch*h*H^2 := (div_le_iff₀ (sq_pos_of_pos rp)).mpr
      (endBd.trans_eq (by unfold H; ring))
    exact (add_le_add (mul_le_mul_of_nonneg_left a (sq_nonneg H)) b).trans_eq
      (by unfold T0 hermiteTerminalBudget q; ring)
  exact retained_hermite_partial_gap b blo bhi (mul_pos hp rp) H1 C0
    quad.1.2.1 quad.1.2.2.1 (fun k hk=>(finite.1 k hk).1)
    (fun k hk=>⟨(finite.2.1 k hk).1,(finite.2.1 k hk).2.1⟩) value.raw t

/-- The number of full retained cells is controlled by the real
mesh, with no inverse-step loss in a sum containing H. -/
theorem retained_hermite_mesh_count {z : ℕ→ℝ} {H : ℝ} {N : ℕ}
    (zero : z 0=0) (mesh : ∀ k<N,z (k+1)-z k∈Icc (H/8) (3*H)) :
    ∀ j≤N,H*(j:ℝ)≤8*z j := by
  intro j hj
  induction j with
  | zero => simp [zero]
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [ih (by omega),(mesh j (by omega)).1]

/-- The *absolute* multiplier forcing uses the true localized
gap. Its bulk is O(H²r) with the R29 value coefficient. The terminal
contribution carries the full prefix to the same original launch,
not an additional step-independent error. -/
theorem retained_hermite_multiplier_mass {A : RetainedHermiteMotion} {I : Set ℝ}
    {L H r C T0 Cm : ℝ} {N : ℕ}
    (b : Rates) (Hp : 0<H) (H1 : H≤1) (rp : 0<r) (C0 : 0≤C) (Cm0 : 0≤Cm)
    (zero : A.z 0 L=0) (nodes : ∀ j≤N,0≤A.z j L)
    (mesh : ∀ k<N,A.z (k+1) L-A.z k L∈Icc (H/8) (3*H))
    (pre : ∀ j≤N,0<retainedHermitePrefix A j L ∧
      retainedHermitePrefix A j L≤transportAmplitude b*Real.exp (-b.exponent*(A.z j L)^2))
    (mlo : ∀ k<N,(1/2:ℝ)≤A.m k L)
    (mder : ∀ k<N, |derivWithin (A.m k) I L|≤Cm*H*r*(6+A.z (k+1) L)^3)
    (loc : RetainedHermitePartialGap A L H C T0 b N) :
    (∑ k∈range N,retainedHermitePrefix A k L*|derivWithin (A.m k) I L*A.e (k+1) L|)≤
      Cm*C*retainedPolynomialMass b 3*retainedPolynomialMass b 6*H^2*r+
        retainedHermitePrefix A N L*H^2*T0*(16*Cm*r*(6+A.z N L)^4) := by
  let z := fun k=>A.z k L
  let P := fun k=>retainedHermitePrefix A k L
  let m := fun k=>A.m k L
  let dm := fun k=>derivWithin (A.m k) I L
  let e := fun k=>A.e k L
  let S := retainedHermiteSegment A L
  let B := C*retainedPolynomialMass b 3*H^2
  have T00 : 0≤T0 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans loc.terminal) (sq_pos_of_pos Hp)
  have M3 := retained_polynomial_mass_nonneg b 3
  have B0 : 0≤B := by unfold B; positivity
  have count := retained_hermite_mesh_count (z:=z) zero mesh N le_rfl
  have mass := retained_polynomial_mass (p:=6) (z:=z) (P:=P) b Hp H1 zero nodes mesh pre
  have prod (k : ℕ) (hk : k<N) : P k*S (k+1) N=P N/m k := by
    have mp : 0<m k := lt_of_lt_of_le (by norm_num) (mlo k hk)
    have eq : P (k+1)*S (k+1) N=P N := prod_range_mul_prod_Ico m (by omega)
    have succ : P (k+1)=P k*m k := prod_range_succ _ _
    apply (eq_div_iff mp.ne').mpr
    rw [succ] at eq
    linear_combination eq
  have ratio (k : ℕ) (hk : k<N) : |dm k|/m k≤2*Cm*H*r*(6+z N)^3 := by
    have mp : 0<m k := lt_of_lt_of_le (by norm_num) (mlo k hk)
    have zn := nodes (k+1) (by omega)
    have mono := mesh_mono (z:=z) Hp mesh (by omega : k+1≤N) le_rfl
    have power := pow_le_pow_left₀ (show 0≤6+z (k+1) by positivity)
      (show 6+z (k+1)≤6+z N by linarith only [mono]) 3
    apply (div_le_iff₀ mp).mpr
    have kB := (mder k hk).trans (mul_le_mul_of_nonneg_left power (show 0≤Cm*H*r by positivity))
    have t := mul_le_mul_of_nonneg_right (mlo k hk) (show 0≤2*Cm*H*r*(6+z N)^3 by have := nodes N le_rfl; positivity)
    linarith only [kB,t]
  have step (k : ℕ) (hk : k∈range N) :
      P k*|dm k*e (k+1)|≤(Cm*B*r)*(H*(P k*(6+z (k+1))^6))+
        (P N*H^2*T0)*(2*Cm*H*r*(6+z N)^3) := by
    have kl := mem_range.mp hk
    have pp := (pre k kl.le).1.le
    have pn := (pre N le_rfl).1.le
    have gap := loc.gap (k+1) (by omega)
    have z0 := nodes (k+1) (by omega)
    have pow := pow_le_pow_left₀ (show 0≤1+z (k+1) by positivity)
      (show 1+z (k+1)≤6+z (k+1) by linarith) 3
    have bulk : P k*|dm k| *(B*(1+z (k+1))^3)≤Cm*B*r*(H*(P k*(6+z (k+1))^6)) := by
      calc
        _≤P k*(Cm*H*r*(6+z (k+1))^3)*(B*(6+z (k+1))^3) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (mder k kl) pp)
            (mul_le_mul_of_nonneg_left pow B0) (by positivity) (by positivity)
        _=_ := by ring
    have term : P k*|dm k| *(S (k+1) N*H^2*T0)≤
        (P N*H^2*T0)*(2*Cm*H*r*(6+z N)^3) := by
      calc
        _=(P k*S (k+1) N)*(|dm k| *(H^2*T0)) := by ring
        _=(P N*H^2*T0)*(|dm k|/m k) := by rw [prod k kl]; ring
        _≤_ := mul_le_mul_of_nonneg_left (ratio k kl) (by positivity)
    have bd : P k*(|dm k| *|e (k+1)|)≤P k*|dm k| *(B*(1+z (k+1))^3+S (k+1) N*H^2*T0) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left gap (by positivity)
    rw [abs_mul]
    exact bd.trans (by rw [mul_add]; exact add_le_add bulk term)
  have sum := sum_le_sum step
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_range,nsmul_eq_mul] at sum
  have lead : (Cm*B*r)*(H*∑ k∈range N,P k*(6+z (k+1))^6)≤
      Cm*C*retainedPolynomialMass b 3*retainedPolynomialMass b 6*H^2*r :=
    (mul_le_mul_of_nonneg_left mass (show 0≤Cm*B*r by positivity)).trans_eq (by unfold B; ring)
  have terminal : (P N*H^2*T0)*((N:ℝ)*(2*Cm*H*r*(6+z N)^3))≤
      P N*H^2*T0*(16*Cm*r*(6+z N)^4) := by
    have pn := (pre N le_rfl).1.le
    have zn := nodes N le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a := mul_le_mul_of_nonneg_right count (show 0≤2*Cm*r*(6+z N)^3 by positivity)
    have b := mul_le_mul_of_nonneg_right (show z N≤6+z N by linarith)
      (show 0≤16*Cm*r*(6+z N)^3 by positivity)
    nlinarith only [a,b]
  have term' : (N:ℝ)*(P N*H^2*T0*(2*Cm*H*r*(6+z N)^3))≤
      P N*H^2*T0*(16*Cm*r*(6+z N)^4) := by
    rw [show (N:ℝ)*(P N*H^2*T0*(2*Cm*H*r*(6+z N)^3))=
      P N*H^2*T0*((N:ℝ)*(2*Cm*H*r*(6+z N)^3)) by ring]
    exact terminal
  exact sum.trans (add_le_add lead term')

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

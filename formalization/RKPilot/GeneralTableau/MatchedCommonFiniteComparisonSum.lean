module
public import RKPilot.GeneralTableau.MatchedCommonFiniteSecantDamping
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack

/-! R28. Sum the differentiated *finite* two-input recurrence.
The multiplier-derivative forcing is summable with an additional
factor r; the aligned residual derivative remains explicit.
There is no assumed sharp residual estimate in this theorem. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit NumericRoot ParallelWeightedTransport Finset ActualDetuningReadback
open scoped Topology ContDiff BigOperators
noncomputable section

def finiteGapSup (N : ℕ) (d : ℕ→ℝ) : ℝ :=
  (range (N+1)).sup' (by simp) (fun k=>|d k|)

theorem finite_gap_sup_bound {N : ℕ} (d : ℕ→ℝ) {k : ℕ} (hk : k≤N) :
    |d k|≤finiteGapSup N d :=
  le_sup' (fun k=>|d k|) (mem_range.mpr (by omega))

def actualFiniteRates (U : Uniform) (Cjet : ℝ) (valid : U.valid) (Cj0 : 0≤Cjet) : Rates where
  lower := 1/8
  upper := 3
  decay := finiteDampingRate U
  loss := finiteDampingLoss U Cjet
  lower_pos := by norm_num
  upper_pos := by norm_num
  decay_pos := by unfold finiteDampingRate comparatorSpatialBudget; have := valid.1; have := detuningWidth_nonneg U; positivity
  loss_nonneg := by unfold finiteDampingLoss finiteSlopeLoss; have := detuningWidth_nonneg U; positivity

def finiteDetuningMassBudget (b : Rates) : ℝ :=
  32*9^3*transportAmplitude b*gaussianPowerBudget b.exponent

set_option maxHeartbeats 3500000 in
/-- One true summable forcing of the finite differentiated
recurrence. The other forcing is retained as its exact weighted
sum. The supremum is the actual finite height gap, not an
assumed error estimate. -/
theorem finite_chain_detuning_sum {N : ℕ} {H r C : ℝ}
    {z m dm d D rhoL : ℕ→ℝ}
    (b : Rates) (blo : b.lower=1/8) (bhi : b.upper=3)
    (Hp : 0<H) (H1 : H≤1) (rp : 0<r) (C0 : 0≤C)
    (zero : z 0=0) (nodes : ∀ j≤N,0≤z j)
    (mesh : ∀ j<N,z (j+1)-z j∈Icc (H/8) (3*H))
    (factor : ∀ j<N,0<m j ∧ Real.log (m j)≤ -b.decay*H*z (j+1)+b.loss*H)
    (derivative : ∀ j<N,|dm j|≤C*H*r*(6+z (j+1))^3)
    (law : ∀ j<N,D j=m j*D (j+1)+dm j*d (j+1)+rhoL j) :
    let P := fun j=>∏ k∈range j,m k
    (∀ j≤N,0<P j ∧ P j≤transportAmplitude b*Real.exp (-b.exponent*(z j)^2)) ∧
    H*(∑ k∈range N,P k*(6+z (k+1))^3)≤finiteDetuningMassBudget b ∧
    (∑ k∈range N,P k*|dm k*d (k+1)|)≤C*r*finiteGapSup N d*finiteDetuningMassBudget b ∧
    |D 0|≤P N*|D N|+(∑ k∈range N,P k*|rhoL k|)+C*r*finiteGapSup N d*finiteDetuningMassBudget b := by
  let P := fun j=>∏ k∈range j,m k
  let A := transportAmplitude b
  let g := gaussianPowerBudget b.exponent
  let E := finiteGapSup N d
  let B := finiteDetuningMassBudget b
  have bp : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have A0 : 0≤A := (Real.exp_pos _).le
  have g0 : 0≤g := by unfold g gaussianPowerBudget; positivity
  have E0 : 0≤E := (abs_nonneg (d 0)).trans (finite_gap_sup_bound d (Nat.zero_le N))
  have pre (j : ℕ) (hj : j≤N) : 0<P j ∧ P j≤A*Real.exp (-b.exponent*(z j)^2) := by
    have e := gaussian_segment b Hp (z:=z) (M:=m) (Nat.zero_le j) (by rw [zero])
      (fun k hk=>by
        have v := mesh k ((mem_Ico.mp hk).2.trans_le hj)
        rw [blo,bhi]
        exact ⟨by linarith only [v.1],v.2⟩)
      (fun k hk=>factor k ((mem_Ico.mp hk).2.trans_le hj))
    rw [Nat.Ico_zero_eq_range,zero] at e
    unfold Rates.envelope at e
    rw [zero_pow (by decide : (2:ℕ)≠0),sub_zero,sub_eq_add_neg,Real.exp_add] at e
    exact ⟨e.1,by simpa only [A,transportAmplitude,neg_mul] using e.2⟩
  have cell (k : ℕ) (hk : k<N) :
      P k*(6+z (k+1))^3≤A*9^3*g*(1/(1+z k)^2) := by
    have z0 := nodes k hk.le
    have z1 := nodes (k+1) (by omega)
    have bound : 6+z (k+1)≤9*(1+z k) := by linarith only [(mesh k hk).2,H1,z0]
    have b3 := pow_le_pow_left₀ (show 0≤6+z (k+1) by linarith) bound 3
    have b5 : (1+z k)^3≤(1+z k)^5 := pow_le_pow_right₀ (by linarith) (by decide)
    calc
      _≤(A*Real.exp (-b.exponent*(z k)^2))*(6+z (k+1))^3 :=
        mul_le_mul_of_nonneg_right (pre k hk.le).2 (by positivity)
      _≤(A*Real.exp (-b.exponent*(z k)^2))*(9*(1+z k))^3 :=
        mul_le_mul_of_nonneg_left b3 (by positivity)
      _=A*9^3*Real.exp (-b.exponent*(z k)^2)*(1+z k)^3 := by ring
      _≤A*9^3*Real.exp (-b.exponent*(z k)^2)*(1+z k)^5 := mul_le_mul_of_nonneg_left b5 (by positivity)
      _=A*9^3*(Real.exp (-b.exponent*(z k)^2)*(1+z k)^5) := by ring
      _≤A*9^3*(g/(1+z k)^2) := mul_le_mul_of_nonneg_left (gaussian_power_bound bp z0) (by positivity)
      _=_ := by ring
  have mass : H*(∑ k∈range N,P k*(6+z (k+1))^3)≤B := by
    have e := sum_le_sum fun k (hk : k∈range N)=>cell k (mem_range.mp hk)
    rw [←mul_sum] at e
    have count := reciprocal_mesh_sum Hp H1 zero nodes mesh
    have a := mul_le_mul_of_nonneg_left e Hp.le
    have b := mul_le_mul_of_nonneg_left count (show 0≤A*9^3*g by positivity)
    unfold B finiteDetuningMassBudget
    nlinarith only [a,b]
  have forc (k : ℕ) (hk : k<N) :
      P k*|dm k*d (k+1)|≤C*r*E*(H*(P k*(6+z (k+1))^3)) := by
    rw [abs_mul]
    have e := mul_le_mul (derivative k hk) (finite_gap_sup_bound d (show k+1≤N by omega))
      (abs_nonneg _) (by have := nodes (k+1) (show k+1≤N by omega); positivity)
    exact (mul_le_mul_of_nonneg_left e (pre k hk.le).1.le).trans_eq (by ring)
  have total : (∑ k∈range N,P k*|dm k*d (k+1)|)≤C*r*E*B := by
    have e := sum_le_sum fun k (hk : k∈range N)=>forc k (mem_range.mp hk)
    rw [←mul_sum,←mul_sum] at e
    exact e.trans (mul_le_mul_of_nonneg_left mass (by positivity))
  refine ⟨pre,mass,total,?_⟩
  have eq : D 0=P N*D N+∑ k∈range N,P k*(dm k*d (k+1)+rhoL k) :=
    endpoint_green (rho:=fun k=>dm k*d (k+1)+rhoL k) (fun k hk=>by linarith only [law k hk])
  rw [eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (pre N le_rfl).1]
  have b : |∑ k∈range N,P k*(dm k*d (k+1)+rhoL k)|≤
      (∑ k∈range N,P k*|dm k*d (k+1)|)+(∑ k∈range N,P k*|rhoL k|) := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro k hk
    rw [abs_mul,abs_of_pos (pre k (mem_range.mp hk).le).1]
    exact (mul_le_mul_of_nonneg_left (abs_add_le ..) (pre k (mem_range.mp hk).le).1.le).trans_eq (by ring)
  linarith only [b,total]

/-- The actual outward ordering reverses the retained inward
phase stack, using one fixed center chart throughout. -/
def ActualRetainedFiniteComparison {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h Cmult L : ℝ) (b : Rates) (N : ℕ) (p : ℕ→ℝ→Plane) : Prop :=
  let I := Icc U.Llo U.Lhi
  let z := fun k=>(p k L).1/r
  let e := fun k=>movingFiniteError T f w r h (p k) L
  let D := fun k=>derivWithin (movingFiniteError T f w r h (p k)) I L
  let M := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
  let rho := fun k=>movingFiniteResidual (ρ:=ρ) T U f w d r h (p k)
  let m := fun k=>M k L
  let dm := fun k=>derivWithin (M k) I L
  let rhoL := fun k=>derivWithin (rho k) I L
  let P := fun j=>∏ k∈range j,m k
  (∀ k<N,e k=m k*e (k+1)+rho k L ∧ D k=m k*D (k+1)+dm k*e (k+1)+rhoL k) ∧
  (∀ k<N,0<m k ∧ Real.log (m k)≤ -b.decay*(h*r)*z (k+1)+b.loss*(h*r) ∧
    |dm k|≤Cmult*(h*r)*r*(6+z (k+1))^3) ∧
  (∀ j≤N,0<P j ∧ P j≤transportAmplitude b*Real.exp (-b.exponent*(z j)^2)) ∧
  e 0=P N*e N+∑ k∈range N,P k*rho k L ∧
  (h*r)*(∑ k∈range N,P k*(6+z (k+1))^3)≤finiteDetuningMassBudget b ∧
  (∑ k∈range N,P k*|dm k*e (k+1)|)≤Cmult*r*finiteGapSup N e*finiteDetuningMassBudget b ∧
  |D 0|≤P N*|D N|+(∑ k∈range N,P k*|rhoL k|)+Cmult*r*finiteGapSup N e*finiteDetuningMassBudget b

set_option maxHeartbeats 3500000 in
theorem same_completed_finite_comparison_sum {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h C27 Cjet Kflow Csection Cpar Kseed Couter : ℝ}
    {f : Selection} {S V : Plane→ℝ} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Csec0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed)
    (small : C27*h*(1+comparatorSpatialBudget U)≤1/16) (jSmall : Cjet*h≤1/2)
    (aligned : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (jets : ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet)
    (data : SameCompletedFiniteDetuning (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed f S V Couter a N) :
    let I := Icc U.Llo U.Lhi
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Cmult := movingMultiplierBudget U C27 Cjet Kmesh (C27*(1+Kflow)) Kflow (numericalMovingBudget U Csection Cpar Kseed)
    ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
      (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      ∃ g : TargetChart (q (N L+1)) (t,L),
        (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
        FiniteJetBound 1 ((1+Kmesh*U.δ)*Couter*h^3*r^4)
          (movingCorrectedLaunchError q g w r h (f.m w) V) L ∧
        ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L (actualFiniteRates U Cjet valid Cj0)
          (N L+1) (fun k=>retainedMovingPoint q g (N L+1-k)) := by
  let I := Icc U.Llo U.Lhi
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Nv := numericalMovingBudget U Csection Cpar Kseed
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow Nv
  let b := actualFiniteRates U Cjet valid Cj0
  have δp := valid.1
  have W0 := detuningWidth_nonneg U
  have C0 : 0≤Cmult := by
    unfold Cmult movingMultiplierBudget finiteMultiplierDerivativeBudget movingComparatorSlopeBudget movingEndpointBudget Nv numericalMovingBudget
      Cl Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget comparatorSpatialBudget
    positivity
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,near,_,launch,nodes0,zero0,mesh0,edges⟩ := data.center L hl
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let j := N L+1
  let p := fun k=>retainedMovingPoint q g (j-k)
  let z := fun k=>(p k L).1/r
  let e := fun k=>movingFiniteError T f w r h (p k) L
  let D := fun k=>derivWithin (movingFiniteError T f w r h (p k)) I L
  let M := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
  let rho := fun k=>movingFiniteResidual (ρ:=ρ) T U f w d r h (p k)
  let m := fun k=>M k L
  let dm := fun k=>derivWithin (M k) I L
  let rhoL := fun k=>derivWithin (rho k) I L
  have atL (k : ℕ) : p k L=q (j-k) (t,L) := retained_moving_point_at g _
  have zz : z 0=0 := by unfold z; rw [atL,Nat.sub_zero]; exact div_eq_zero_iff.mpr (Or.inl zero0)
  have nodes (k : ℕ) (hk : k≤j) : 0≤z k := by unfold z; rw [atL]; exact div_nonneg (nodes0 _ (Nat.sub_le ..)) rp.le
  have meshes (k : ℕ) (hk : k<j) : z (k+1)-z k∈Icc (h*r/8) (3*(h*r)) := by
    have i : j-(k+1)<j := by omega
    have eq : j-(k+1)+1=j-k := by omega
    unfold z
    rw [atL,atL]
    have a := mesh0 (j-(k+1)) i
    rw [eq] at a
    exact a
  have edge (k : ℕ) (hk : k<j) :
      AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p (k+1) L) (p k L) (fun l=>(p k l).1) ∧
      MovingFiniteRecurrence (ρ:=ρ) T U f w d r h Cmult L (p (k+1)) (p k) := by
    have i : j-(k+1)<j := by omega
    have eq : j-(k+1)+1=j-k := by omega
    have a := edges (j-(k+1)) i
    dsimp only at a
    rw [show j-(k+1)+1=j-k from eq] at a
    exact a
  have law (k : ℕ) (hk : k<j) :
      e k=m k*e (k+1)+rho k L ∧ D k=m k*D (k+1)+dm k*e (k+1)+rhoL k := by
    have a := (edge k hk).2
    have ge : movingFiniteError T f w r h (p k)=ᶠ[𝓝[I] L] fun l=>M k l*movingFiniteError T f w r h (p (k+1)) l+rho k l := a.germ
    exact ⟨ge.eq_of_nhdsWithin hl,a.differentiated⟩
  have factor (k : ℕ) (hk : k<j) :
      0<m k ∧ Real.log (m k)≤ -b.decay*(h*r)*z (k+1)+b.loss*(h*r) ∧
      |dm k|≤Cmult*(h*r)*r*(6+z (k+1))^3 := by
    have a := actual_finite_comparator_damping valid rp r1 hp h1 C270 Cj0 small jSmall aligned.geometry aligned.cells jets (edge k hk).1
    have loss0 : 0≤finiteDampingLoss U Cjet := b.loss_nonneg
    have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
    have t := mul_le_mul_of_nonneg_left r2 (mul_nonneg loss0 hp.le)
    refine ⟨a.1,a.2.trans ?_,?_⟩
    · change -finiteDampingRate U*h*(p (k+1) L).1+finiteDampingLoss U Cjet*h*r^2≤
        -finiteDampingRate U*(h*r)*((p (k+1) L).1/r)+finiteDampingLoss U Cjet*(h*r)
      rw [show -finiteDampingRate U*(h*r)*((p (k+1) L).1/r)= -finiteDampingRate U*h*(p (k+1) L).1 by field_simp [rp.ne']]
      linarith only [t]
    · have m := (edge k hk).2.multiplier.2
      exact m.trans_eq (by unfold z; ring)
  have sum := finite_chain_detuning_sum (N:=j) (H:=h*r) (r:=r) (C:=Cmult) (z:=z) (m:=m) (dm:=dm) (d:=e) (D:=D) (rhoL:=rhoL)
    b rfl rfl (mul_pos hp rp) ((mul_le_of_le_one_left rp.le h1).trans r1) rp C0 zz nodes meshes
    (fun k hk=>⟨(factor k hk).1,(factor k hk).2.1⟩)
    (fun k hk=>(factor k hk).2.2) (fun k hk=>(law k hk).2)
  have val := endpoint_green (m:=m) (rho:=fun k=>rho k L) (d:=e) (N:=j) (fun k hk=>(law k hk).1)
  exact ⟨t,ht,zero,g,near,launch,law,factor,sum.1,val,sum.2.1,sum.2.2.1,sum.2.2.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMultiplierExpansion

/-! R37. Product estimate on the actual retained mesh, from the
local joint ratio comparison. Use the sum of absolute value and
column, rather than doubling a max norm at each of the O(1/H)
retained factors. The continuous product telescopes on the actual
moving nodes, including the fixed center germ. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual Finset
open scoped Topology ContDiff BigOperators
noncomputable section

def detuningJetMass (I : Set ℝ) (L : ℝ) (f : ℝ→ℝ) : ℝ :=
  |f L|+|derivWithin f I L|

theorem detuning_jet_mass_nonneg (I : Set ℝ) (L : ℝ) (f : ℝ→ℝ) : 0≤detuningJetMass I L f :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem detuning_jet_mass_add {I : Set ℝ} {L : ℝ} {f g : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L)
    (fd : HasDerivWithinAt f (derivWithin f I L) I L)
    (gd : HasDerivWithinAt g (derivWithin g I L) I L) :
    detuningJetMass I L (fun l=>f l+g l)≤detuningJetMass I L f+detuningJetMass I L g := by
  have d : HasDerivWithinAt (fun l=>f l+g l) (derivWithin f I L+derivWithin g I L) I L := fd.add gd
  unfold detuningJetMass
  rw [d.derivWithin uid]
  linarith only [abs_add_le (f L) (g L),abs_add_le (derivWithin f I L) (derivWithin g I L)]

theorem detuning_jet_mass_mul {I : Set ℝ} {L : ℝ} {f g : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L)
    (fd : HasDerivWithinAt f (derivWithin f I L) I L)
    (gd : HasDerivWithinAt g (derivWithin g I L) I L) :
    detuningJetMass I L (fun l=>f l*g l)≤detuningJetMass I L f*detuningJetMass I L g := by
  have d : HasDerivWithinAt (fun l=>f l*g l) (derivWithin f I L*g L+f L*derivWithin g I L) I L := fd.mul gd
  unfold detuningJetMass
  rw [d.derivWithin uid,abs_mul]
  have e := abs_add_le (derivWithin f I L*g L) (f L*derivWithin g I L)
  rw [abs_mul,abs_mul] at e
  nlinarith only [e,mul_nonneg (abs_nonneg (derivWithin f I L)) (abs_nonneg (derivWithin g I L))]

theorem detuning_mass_of_increment {I : Set ℝ} {L B H : ℝ} {f : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L)
    (b : DetuningJetBound I L (B*H) (fun l=>f l-1)) :
    HasDerivWithinAt f (derivWithin f I L) I L ∧ detuningJetMass I L f≤1+2*B*H := by
  have d : HasDerivWithinAt f (derivWithin (fun l=>f l-1) I L) I L := by
    have e := b.column.add_const 1
    rwa [show (fun l=>f l-1+1)=f by funext l; ring] at e
  have vf : |f L|≤1+B*H := by
    rw [show f L=(f L-1)+1 by ring]
    exact (abs_add_le ..).trans (by rw [abs_one]; linarith only [b.value])
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,?_⟩
  unfold detuningJetMass
  rw [d.derivWithin uid]
  nlinarith only [vf,b.rate]

def retainedContinuousNormalPrefix (U : Uniform) (f : Selection) (w : Wing) (r : ℝ)
    (p : ℕ→ℝ→Plane) (j : ℕ) (l : ℝ) : ℝ :=
  ∏ k∈range j,retainedContinuousNormalRatio U f w r (p (k+1)) (p k) l

theorem retained_continuous_normal_prefix_telescopes (U : Uniform) (f : Selection) (w : Wing)
    (r : ℝ) (p : ℕ→ℝ→Plane) (j : ℕ) (l : ℝ) :
    retainedContinuousNormalPrefix U f w r p j l=
      fixedRadiusNormalKernel U f w r ((p j l).1/r,l)/fixedRadiusNormalKernel U f w r ((p 0 l).1/r,l) := by
  let G := fun k=>fixedRadiusNormalKernel U f w r ((p k l).1/r,l)
  have pos (k : ℕ) : 0<G k := by unfold G fixedRadiusNormalKernel responseKernel; positivity
  induction j with
  | zero =>
    simp only [retainedContinuousNormalPrefix,range_zero]
    exact (div_self (pos 0).ne').symm
  | succ j ih =>
    unfold retainedContinuousNormalPrefix at *
    rw [prod_range_succ,ih]
    change G j/G 0*(G (j+1)/G j)=G (j+1)/G 0
    field_simp [(pos j).ne',(pos 0).ne']

def fixedRadiusPrefixComparisonBudget (U : Uniform) (r B C : ℝ) : ℝ :=
  16*(U.δ/r)*C*Real.exp (16*B*(U.δ/r))

set_option maxHeartbeats 2500000 in
/-- Actual numerical prefixes converge to the actual continuous
normal kernel at every retained node, with the moving total L
column. Both the product and its differentiation use the
finite two-source numerical multipliers. -/
theorem actual_retained_fixed_radius_multiplier_prefix {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh Cmult L B C : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hl : L∈Icc U.Llo U.Lhi) (B0 : 0≤B) (C0 : 0≤C)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (zero : (fun l=>(p 0 l).1/r)=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun _=>0)
    (cells : ∀ k<N,RetainedFixedRadiusMultiplierCell (ρ:=ρ) T U f w d r h L B C (p (k+1)) (p k)) :
    ∀ j≤N,DetuningJetBound (Icc U.Llo U.Lhi) L (fixedRadiusPrefixComparisonBudget U r B C*(h*r))
      (fun l=>retainedHermitePrefix (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) j l-
        fixedRadiusNormalKernel U f w r ((p j l).1/r,l)) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let R := fun k=>retainedContinuousNormalRatio U f w r (p (k+1)) (p k)
  let M := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
  let P := retainedHermitePrefix (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
  let Q := retainedContinuousNormalPrefix U f w r p
  let a := 1+2*B*H
  let E := 2*C*H^2
  let mass := detuningJetMass I L
  have Hp := mul_pos hp rp
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have a1 : 1≤a := by unfold a; nlinarith only [mul_nonneg B0 Hp.le]
  have a0 := zero_le_one.trans a1
  have E0 : 0≤E := by unfold E; positivity
  have pd (k : ℕ) (hk : k<N) : HasDerivWithinAt (M k) (derivWithin (M k) I L) I L ∧ mass (M k)≤a :=
    detuning_mass_of_increment uid (cells k hk).numerical
  have qd (k : ℕ) (hk : k<N) : HasDerivWithinAt (R k) (derivWithin (R k) I L) I L ∧ mass (R k)≤a :=
    detuning_mass_of_increment uid (cells k hk).continuous
  have dif (k : ℕ) (hk : k<N) : HasDerivWithinAt (fun l=>M k l-R k l)
      (derivWithin (fun l=>M k l-R k l) I L) I L ∧ mass (fun l=>M k l-R k l)≤E := by
    have e := (cells k hk).error
    exact ⟨e.column,by unfold mass detuningJetMass E; linarith only [e.value,e.rate]⟩
  have mulP (j : ℕ) : P (j+1)=fun l=>P j l*M j l := by
    funext l
    unfold P retainedHermitePrefix M actualRetainedHermiteMotion
    rw [prod_range_succ]
  have mulQ (j : ℕ) : Q (j+1)=fun l=>Q j l*R j l := by
    funext l
    unfold Q retainedContinuousNormalPrefix R
    rw [prod_range_succ]
  have fold (j : ℕ) (hj : j≤N) :
      HasDerivWithinAt (P j) (derivWithin (P j) I L) I L ∧
      HasDerivWithinAt (Q j) (derivWithin (Q j) I L) I L ∧
      mass (Q j)≤a^j ∧
      mass (fun l=>P j l-Q j l)≤E*(j:ℝ)*a^j := by
    induction j with
    | zero =>
      have p0 : P 0=fun _=>1 := by funext l; simp [P,retainedHermitePrefix]
      have q0 : Q 0=fun _=>1 := by funext l; simp [Q,retainedContinuousNormalPrefix]
      rw [p0,q0]
      have one := DetuningJetBound.const uid (1:ℝ)
      rw [abs_one] at one
      have d1 := (hasDerivWithinAt_const L I (1:ℝ)).derivWithin uid
      have d0 := (hasDerivWithinAt_const L I (0:ℝ)).derivWithin uid
      refine ⟨one.column,one.column,?_,?_⟩
      · unfold mass detuningJetMass
        simp [d1]
      · unfold mass detuningJetMass
        simp [d0]
    | succ j ih =>
      have hj' : j≤N := by omega
      have hk : j<N := by omega
      obtain ⟨pD,qD,qB,dB⟩ := ih hj'
      have mD := (pd j hk).1
      have rD := (qd j hk).1
      have dp : HasDerivWithinAt (P (j+1)) (derivWithin (P (j+1)) I L) I L := by
        rw [mulP]
        exact (pD.mul mD).differentiableWithinAt.hasDerivWithinAt
      have dq : HasDerivWithinAt (Q (j+1)) (derivWithin (Q (j+1)) I L) I L := by
        rw [mulQ]
        exact (qD.mul rD).differentiableWithinAt.hasDerivWithinAt
      refine ⟨dp,dq,?_,?_⟩
      · rw [mulQ]
        exact (detuning_jet_mass_mul uid qD rD).trans
          ((mul_le_mul qB (qd j hk).2 (detuning_jet_mass_nonneg ..) (pow_nonneg a0 _)).trans_eq (by rw [pow_succ]))
      · let f := fun l=>P j l-Q j l
        let e := fun l=>M j l-R j l
        have eq : (fun l=>P (j+1) l-Q (j+1) l)=fun l=>f l*M j l+Q j l*e l := by
          funext l; rw [mulP,mulQ]; unfold f e; ring
        have fd : HasDerivWithinAt f (derivWithin f I L) I L := (pD.sub qD).differentiableWithinAt.hasDerivWithinAt
        have ed := (dif j hk).1
        have d1 : HasDerivWithinAt (fun l=>f l*M j l) (derivWithin (fun l=>f l*M j l) I L) I L :=
          (fd.mul mD).differentiableWithinAt.hasDerivWithinAt
        have d2 : HasDerivWithinAt (fun l=>Q j l*e l) (derivWithin (fun l=>Q j l*e l) I L) I L :=
          (qD.mul ed).differentiableWithinAt.hasDerivWithinAt
        rw [eq]
        refine (detuning_jet_mass_add uid d1 d2).trans ?_
        have m1 := (detuning_jet_mass_mul uid fd mD).trans
          (mul_le_mul dB (pd j hk).2 (detuning_jet_mass_nonneg ..) (by positivity : 0≤E*(j:ℝ)*a^j))
        have m2 := (detuning_jet_mass_mul uid qD ed).trans
          (mul_le_mul qB (dif j hk).2 (detuning_jet_mass_nonneg ..) (pow_nonneg a0 _))
        have le : a^j≤a^(j+1) := pow_le_pow_right₀ a1 (by omega)
        calc
          _≤(E*(j:ℝ)*a^j)*a+a^j*E := add_le_add m1 m2
          _≤E*(j+1:ℕ)*a^(j+1) := by
            rw [Nat.cast_succ,pow_succ]
            have t := mul_le_mul_of_nonneg_right le E0
            rw [pow_succ] at t
            nlinarith only [t]
  intro j hj
  obtain ⟨pD,qD,_,bound⟩ := fold j hj
  have count := retained_hermite_mesh_count (z:=fun j=>(p j L).1/r) (H:=H) (N:=N) chart.1 chart.2.2.1 j hj
  have countB : H*(j:ℝ)≤8*(U.δ/r) := count.trans (mul_le_mul_of_nonneg_left (fixed_radius_retained_node_room valid rp chart j hj).2 (by norm_num))
  have expB : a^j≤Real.exp (16*B*(U.δ/r)) := by
    calc
      _≤(Real.exp (2*B*H))^j := pow_le_pow_left₀ a0 (by unfold a; linarith only [Real.add_one_le_exp (2*B*H)]) _
      _=Real.exp (2*B*H*(j:ℝ)) := by rw [←Real.exp_nat_mul]; ring_nf
      _≤_ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left countB (show 0≤2*B by positivity)])
  have total : mass (fun l=>P j l-Q j l)≤fixedRadiusPrefixComparisonBudget U r B C*H := by
    refine bound.trans ?_
    have b : E*(j:ℝ)≤16*(U.δ/r)*C*H := by
      unfold E
      nlinarith only [mul_le_mul_of_nonneg_right countB (show 0≤2*C*H by positivity)]
    have e := mul_le_mul b expB (pow_nonneg a0 _) (show 0≤16*(U.δ/r)*C*H by have := valid.1; positivity)
    unfold fixedRadiusPrefixComparisonBudget
    exact e.trans_eq (by ring)
  have d : HasDerivWithinAt (fun l=>P j l-Q j l) (derivWithin (fun l=>P j l-Q j l) I L) I L :=
    (pD.sub qD).differentiableWithinAt.hasDerivWithinAt
  have bd : DetuningJetBound I L (fixedRadiusPrefixComparisonBudget U r B C*H) (fun l=>P j l-Q j l) := by
    refine ⟨d,?_,?_⟩
    · exact (le_add_of_nonneg_right (abs_nonneg (derivWithin (fun l=>P j l-Q j l) I L))).trans total
    · exact (le_add_of_nonneg_left (abs_nonneg (P j L-Q j L))).trans total
  apply bd.congr hl
  filter_upwards [zero] with l hz
  have q := retained_continuous_normal_prefix_telescopes U f w r p j l
  change Q j l=fixedRadiusNormalKernel U f w r ((p j l).1/r,l)/fixedRadiusNormalKernel U f w r ((p 0 l).1/r,l) at q
  rw [show (p 0 l).1/r=0 from hz] at q
  have g0 : fixedRadiusNormalKernel U f w r (0,l)=1 := by simp [fixedRadiusNormalKernel,responseKernel]
  rw [g0,div_one] at q
  change P j l-fixedRadiusNormalKernel U f w r ((p j l).1/r,l)=P j l-Q j l
  rw [q]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

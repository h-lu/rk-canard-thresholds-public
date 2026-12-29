module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusChordColumns

/-! R37. Expand the actual finite two-source quotient. The
leading horizontal fibre column h and the leading vertical fibre
column 1 must be subtracted *before* differentiating. All the
denominators belong to the numerical chord; no normal ratio is
substituted for a numerical secant. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def fixedRadiusAlphaBudget (B : ℝ) : ℝ := 16*B*(B+1)

def fixedRadiusMultiplierExpansionBudget (B E : ℝ) : ℝ :=
  let A := fixedRadiusAlphaBudget B
  8*(1+2*(A+1)*E)*(B+2*(A+1)*B+2*A*E+4*(A+1)*E^2)

/-- A useful sharper denominator bound for the local scalar
calculus. The derivative of the denominator is part of its jet. -/
theorem DetuningJetBound.div_three_quarters {I : Set ℝ} {L A B : ℝ} {f g : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (a : DetuningJetBound I L A f) (b : DetuningJetBound I L B g)
    (B1 : 1≤B) (lower : (3/4:ℝ)≤g L) :
    DetuningJetBound I L (8*B*A) (fun l=>f l/g l) := by
  have gp : 0<g L := lt_of_lt_of_le (by norm_num) lower
  have h := a.div uid b (m:=3/4) (by norm_num) (by rw [abs_of_pos gp]; exact lower)
  apply h.mono
  apply mul_le_mul_of_nonneg_right _ a.nonneg
  norm_num
  linarith only [B1]

set_option maxHeartbeats 2500000 in
/-- Complete first-order expansion of the finite quotient as a
joint value/column estimate. The assumptions are precisely four
column expansions and a bounded actual averaged slope, later
supplied on the original retained numerical chord. -/
theorem finite_comparator_multiplier_first_order_column {I : Set ℝ} {L h B E : ℝ}
    {Tx Ty Vx Vy e : ℝ→ℝ}
    (hl : L∈I) (uid : UniqueDiffWithinAt ℝ I L) (hp : 0<h) (h1 : h≤1)
    (B1 : 1≤B) (E0 : 0≤E) (small : (B+1)*h*(1+E)≤1/16)
    (tx : DetuningJetBound I L (B*h) (fun l=>Tx l-1))
    (ty : DetuningJetBound I L (B*h^2) (fun l=>Ty l-h))
    (vx : DetuningJetBound I L (B*h) Vx)
    (vy : DetuningJetBound I L (B*h^2) (fun l=>Vy l-1))
    (es : DetuningJetBound I L E e) :
    DetuningJetBound I L (fixedRadiusMultiplierExpansionBudget B E*h^2)
      (fun l=>finiteComparatorMultiplier (Tx l) (Ty l) (Vx l) (Vy l) (e l)-(1-h*e l)) := by
  let A := fixedRadiusAlphaBudget B
  let α := fun l=> -Ty l/Tx l
  let D := fun l=>1-α l*e l
  let M := fun l=>finiteComparatorMultiplier (Tx l) (Ty l) (Vx l) (Vy l) (e l)
  let N := fun l=>(Vy l-1)+α l*Vx l+(α l+h)*e l-h*(α l*(e l*e l))
  let D0 := 1+2*(A+1)*E
  let N0 := B+2*(A+1)*B+2*A*E+4*(A+1)*E^2
  have B0 := zero_le_one.trans B1
  have A0 : 0≤A := by unfold A fixedRadiusAlphaBudget; positivity
  have h2 : h^2≤h := by nlinarith only [mul_le_mul_of_nonneg_right h1 hp.le]
  have one := DetuningJetBound.const uid (1:ℝ)
  rw [abs_one] at one
  have ch := DetuningJetBound.const uid h
  rw [abs_of_pos hp] at ch
  have TxB : DetuningJetBound I L (B+1) Tx := by
    have b := tx.add uid one
    rw [show (fun l=>Tx l-1+1)=Tx by funext l; ring] at b
    exact b.mono (by nlinarith only [mul_le_mul_of_nonneg_left h1 B0])
  have TyB : DetuningJetBound I L ((B+1)*h) Ty := by
    have b := ty.add uid ch
    rw [show (fun l=>Ty l-h+h)=Ty by funext l; ring] at b
    exact b.mono (by nlinarith only [mul_le_mul_of_nonneg_left h2 B0])
  have VxB : |Vx L|≤(B+1)*h := vx.value.trans (by nlinarith only [hp.le])
  have TxE : |Tx L-1|≤(B+1)*h := tx.value.trans (by nlinarith only [hp.le])
  have VyE : |Vy L-1|≤(B+1)*h := vy.value.trans (by nlinarith only [mul_le_mul_of_nonneg_left h2 B0,hp.le])
  have margins := finite_comparator_secant_margins (zero_le_one.trans (show 1≤B+1 by linarith only [B1])) hp.le E0 small
    TxE TyB.value VxB VyE es.value
  have xlo : (3/4:ℝ)≤Tx L := margins.1
  have dlo : (3/4:ℝ)≤D L := margins.2.1
  have xnear : ∀ᶠ l in 𝓝[I] L,Tx l≠0 :=
    ((continuousWithinAt_const.eventually_lt TxB.column.continuousWithinAt (show 0<Tx L by linarith only [xlo]))).mono
      (fun l h=>ne_of_gt h)
  have txh := tx.const_mul uid h
  rw [abs_of_pos hp] at txh
  have aNum := txh.sub uid ty
  have aErr0 := aNum.div_three_quarters uid TxB (by linarith only [B1]) xlo
  have ae : (fun l=>α l+h)=ᶠ[𝓝[I] L] fun l=>(h*(Tx l-1)-(Ty l-h))/Tx l := by
    filter_upwards [xnear] with l hn
    unfold α
    field_simp [hn]
    ring
  have aErr : DetuningJetBound I L (A*h^2) (fun l=>α l+h) := by
    apply (aErr0.congr hl ae).mono
    unfold A fixedRadiusAlphaBudget
    ring_nf
    rfl
  have ab : DetuningJetBound I L ((A+1)*h) α := by
    have b := aErr.sub uid ch
    rw [show (fun l=>α l+h-h)=α by funext l; ring] at b
    exact b.mono (by nlinarith only [mul_le_mul_of_nonneg_left h2 A0])
  have Djet : DetuningJetBound I L D0 D := by
    have b := one.sub uid (ab.mul uid es)
    apply b.mono
    unfold D0
    have eq : 0≤2*(A+1)*E := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h1 eq]
  have dn : ∀ᶠ l in 𝓝[I] L,D l≠0 :=
    ((continuousWithinAt_const.eventually_lt Djet.column.continuousWithinAt (show 0<D L by linarith only [dlo]))).mono
      (fun l h=>ne_of_gt h)
  have ee := es.mul uid es
  have aee := (ab.mul uid ee).const_mul uid h
  rw [abs_of_pos hp] at aee
  have n := ((vy.add uid (ab.mul uid vx)).add uid (aErr.mul uid es)).sub uid aee
  have nj : DetuningJetBound I L (N0*h^2) N := by
    apply n.mono
    unfold N0
    ring_nf
    rfl
  have Nd := nj.div_three_quarters uid Djet (by unfold D0; nlinarith only [mul_nonneg (show 0≤2*(A+1) by positivity) E0]) dlo
  have eq : (fun l=>M l-(1-h*e l))=ᶠ[𝓝[I] L] fun l=>N l/D l := by
    filter_upwards [dn] with l hn
    unfold M finiteComparatorMultiplier
    change (Vy l+α l*Vx l)/D l-(1-h*e l)=N l/D l
    field_simp [hn]
    unfold N D
    ring
  have out := Nd.congr hl eq
  apply out.mono
  unfold fixedRadiusMultiplierExpansionBudget D0 N0 A
  ring_nf
  rfl

def fixedRadiusMultiplierCellBudget (r B E Slope Ratio : ℝ) : ℝ :=
  fixedRadiusMultiplierExpansionBudget B E/r^2+Slope+Ratio

structure RetainedFixedRadiusMultiplierCell {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h L B C : ℝ) (p q : ℝ→Plane) : Prop where
  error : DetuningJetBound (Icc U.Llo U.Lhi) L (C*(h*r)^2)
    (fun l=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q l-retainedContinuousNormalRatio U f w r p q l)
  numerical : DetuningJetBound (Icc U.Llo U.Lhi) L (B*(h*r))
    (fun l=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q l-1)
  continuous : DetuningJetBound (Icc U.Llo U.Lhi) L (B*(h*r))
    (fun l=>retainedContinuousNormalRatio U f w r p q l-1)

set_option maxHeartbeats 2500000 in
/-- Literal one-step numerical chord multiplier versus literal
continuous normal ratio. The physical quotient is expanded
using its own moving columns. The two remainders are then
compared at the same numerical target, in value and total L
derivative. -/
theorem actual_fixed_radius_multiplier_cell {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h L B S Cs Cr : ℝ} {p q : ℝ→Plane}
    (valid : U.valid) (hl : L∈Icc U.Llo U.Lhi) (rp : 0<r) (r1 : r≤1)
    (hp : 0<h) (h1 : h≤1) (B1 : 1≤B) (S0 : 0≤S) (Cs0 : 0≤Cs)
    (small : (B+1)*h*(1+(S+Cs))≤1/16)
    (columns : RetainedFixedRadiusPhysicalColumns (ρ:=ρ) T U f w d r h L B p q)
    (slope : DetuningJetBound (Icc U.Llo U.Lhi) L S (retainedFixedRadiusFlowSlope U f w r q))
    (aligned : DetuningJetBound (Icc U.Llo U.Lhi) L (r*Cs*(h*r))
      (fun l=>retainedAveragedComparatorSlope (ρ:=ρ) T U f w d r h p q l-r*retainedFixedRadiusFlowSlope U f w r q l))
    (ratio : DetuningJetBound (Icc U.Llo U.Lhi) L (Cr*(h*r)^2)
      (fun l=>retainedContinuousNormalRatio U f w r p q l-(1-(h*r)*retainedFixedRadiusFlowSlope U f w r q l)))
    (ratioInc : DetuningJetBound (Icc U.Llo U.Lhi) L ((Cr+S)*(h*r))
      (fun l=>retainedContinuousNormalRatio U f w r p q l-1)) :
    let C := fixedRadiusMultiplierCellBudget r B (S+Cs) Cs Cr
    RetainedFixedRadiusMultiplierCell (ρ:=ρ) T U f w d r h L (C+Cr+S) C p q := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let e := retainedAveragedComparatorSlope (ρ:=ρ) T U f w d r h p q
  let s := retainedFixedRadiusFlowSlope U f w r q
  let E := S+Cs
  let R := retainedContinuousNormalRatio U f w r p q
  let M := movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q
  let C := fixedRadiusMultiplierCellBudget r B E Cs Cr
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have Hp := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have H2 : H^2≤H := by nlinarith only [mul_le_mul_of_nonneg_right H1 Hp.le]
  have eB : DetuningJetBound I L E e := by
    have sr := slope.const_mul uid r
    rw [abs_of_pos rp] at sr
    have b := aligned.add uid sr
    rw [show (fun l=>e l-r*s l+r*s l)=e by funext l; ring] at b
    apply b.mono
    have a := mul_le_of_le_one_right (show 0≤r*Cs by positivity) H1
    have c := mul_le_of_le_one_left Cs0 r1
    have d := mul_le_of_le_one_left S0 r1
    unfold E
    linarith only [a,c,d]
  have num := finite_comparator_multiplier_first_order_column hl uid hp h1 B1 (add_nonneg S0 Cs0) small
    columns.tx columns.ty columns.vx columns.vy eB
  have read : (fun l=>M l-(1-h*e l))=ᶠ[𝓝[I] L] fun l=>finiteComparatorMultiplier
      (retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h p q (.fst ℝ ℝ ℝ) l)
      (retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.fst ℝ ℝ ℝ) l)
      (retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h p q (.snd ℝ ℝ ℝ) l)
      (retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.snd ℝ ℝ ℝ) l)
      (e l)-(1-h*e l) := Eventually.of_forall fun l=>
        congrArg (fun a=>a-(1-h*e l)) (retained_actual_multiplier_column_readback (ρ:=ρ) T U f w d r h p q l)
  have nb : DetuningJetBound I L (fixedRadiusMultiplierExpansionBudget B E*h^2) (fun l=>M l-(1-h*e l)) :=
    num.congr hl read
  have al := aligned.const_mul uid h
  rw [abs_of_pos hp] at al
  have both := (nb.sub uid al).sub uid ratio
  have eq : (fun l=>M l-(1-h*e l)-h*(e l-r*s l)-(R l-(1-H*s l)))=fun l=>M l-R l := by
    funext l; unfold H; ring
  rw [eq] at both
  have err : DetuningJetBound I L (C*H^2) (fun l=>M l-R l) := by
    apply both.mono
    unfold C fixedRadiusMultiplierCellBudget H
    apply le_of_eq
    field_simp [rp.ne']
  have C0 := (abs_nonneg _).trans err.value
  have Cn : 0≤C := nonneg_of_mul_nonneg_left C0 (sq_pos_of_pos Hp)
  have mi := err.add uid ratioInc
  rw [show (fun l=>M l-R l+(R l-1))=fun l=>M l-1 by funext l; ring] at mi
  refine ⟨err,mi.mono ?_,ratioInc.mono ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left H2 Cn]
  · nlinarith only [mul_nonneg Cn Hp.le]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

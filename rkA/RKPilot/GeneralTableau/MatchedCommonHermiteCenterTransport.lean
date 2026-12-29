module
public import RKPilot.GeneralTableau.MatchedCommonActualHermiteResidual
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.MatchedCommonMovingFiniteRecurrence
import all RKPilot.GeneralTableau.MatchedCommonFiniteComparisonSum

/-! R29. Transport the first Hermite value remainder by the *actual*
R28 finite two-source weights. Retain the R09 correction at the
actual moving launch; the constant comparator shift does not
replace that characteristic correction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- The exact weighted value comparison, for the same local
fixed-count chart in detuning that supplies the R28 recurrences.
Both the terminal coefficient and its corrected finite-step error
are explicit. The derivative recurrence itself is not improved
by this value-only result. -/
def ActualRetainedHermiteComparison {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h L B Claunch Mv : ℝ)
    (b : Rates) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ)
    (center launchError : ℝ) : Prop :=
  let H := h*r
  let Q := heightShift T
  let ξ := fun k=>movingAlignedSource (ρ:=ρ) T U f w d r h (p k) L
  let e := fun k=>movingFiniteError T f w r h (p k) L
  let ρk := fun k=>movingFiniteResidual (ρ:=ρ) T U f w d r h (p k) L
  let m := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k) L
  let P := fun j=>∏ k∈Finset.range j,m k
  let Vₙ := V (outward w*(p N L).1,L)
  let G := H^2*FoldResidual.gamma T*(∑ k∈Finset.range N,P k*FoldResidual.hermite (ξ k/r))
  let R := r^2+r*|L|+H^2
  let C := 8*hermiteResidualBudget U B*finiteDetuningMassBudget b
  let shield := transportAmplitude b*Real.exp (-b.exponent*(3*U.δ/(4*r))^2)
  (∀ k<N,
    ξ k∈Ioo 0 U.δ ∧ ξ k≤15*U.δ/16 ∧
    shiftedFlowBase (ρ:=ρ) T f w d r h (ξ k,L)=(p k L).1 ∧
    |ρk k+outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (ξ k/r)|≤
      hermiteResidualBudget U B*H^3*(1+2*(ξ k/r))^3*R) ∧
  (p 0 L).1=0 ∧ 3*U.δ/4≤(p N L).1 ∧
  center=(p 0 L).2 ∧
  e 0=(center-f.u w 0 L)/r^2-H^2*Q ∧
  e N=H^2*(Vₙ-Q)+launchError/r^2 ∧
  |launchError|≤Claunch*h^3*r^4 ∧
  |e 0-P N*e N+outward w*H^2*G|≤C*H^2*R ∧
  |(center-f.u w 0 L)/(h^2*r^4)-Q-P N*(Vₙ-Q)+outward w*G|≤
    C*R+P N*Claunch*h ∧
  P N≤shield ∧
  |(center-f.u w 0 L)/(h^2*r^4)-Q+outward w*G|≤
    C*R+shield*(Mv+|Q|+Claunch*h)

/-- The actual selected center-chain with unchanged R28 finite
comparison and R29 value forcing. All retained detunings are covered;
the sharper frozen root-window bound follows from the explicit r|L| weight. -/
def SameCompletedHermiteTransport {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Cjet Kflow Csection Cpar Kseed B Mv : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop :=
  ∃ b : Rates,
    b.lower=1/8 ∧ b.upper=3 ∧ b.decay=finiteDampingRate U ∧ b.loss=finiteDampingLoss U Cjet ∧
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
        ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k)) ∧
        ActualRetainedHermiteComparison (ρ:=ρ) T U f w d r h L B ((1+Kmesh*U.δ)*Couter) Mv b (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k)) V
          (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L)
          (movingCorrectedLaunchError q g w r h (f.m w) V L)

set_option maxHeartbeats 4000000 in
theorem same_completed_hermite_transport {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h η K C C27 Cjet Kflow Csection Cpar Kseed B Mv Couter : ℝ}
    {f : Selection} {Pmap : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (B1 : 1≤B)
    (region : U.stageRegion=ball 0 d)
    (ord : orderTwo T) (rows : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B)
    (weights : ∑ i, |T.2.1 i|≤B)
    (flow : flowOK U φ (canonicalDatum ρ) r f)
    (VB : ∀ z, |V z|≤Mv)
    (launchRoom : 5*(h*r^2)≤U.δ/16)
    (paramSmall : r*detuningWidth U≤1)
    (envSmall : actualExcessBudget U*(r^2+r*detuningWidth U)≤1/8)
    (shiftSmall : |heightShift T| *(h*r)^2≤1/16)
    (tubeRoom : r*(1+2*U.δ)≤d/2)
    (stageSmall : h*B^2*(r+2*U.δ)≤1/32)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection Pmap S σ a N)
    (aligned : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (finite : SameCompletedFiniteTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed f S V Couter a N) :
    SameCompletedHermiteTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Mv f S V Couter a N := by
  let H := h*r
  let Q := heightShift T
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := (1+Kmesh*U.δ)*Couter
  let F := shiftedFlowBase (ρ:=ρ) T f w d r h
  let I := Icc U.Llo U.Lhi
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  have Hp : 0<H := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have δp := valid.1
  have A0 := (actual_excess_budget_pos valid).le
  have B0 := (hermite_residual_budget_pos valid B1).le
  obtain ⟨b,blo,bhi,bdec,bloss,compare⟩ := finite.comparison
  refine ⟨b,blo,bhi,bdec,bloss,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,launch,comparison⟩ := compare L hl
  refine ⟨t,ht,zero,g,germ,launch,comparison,?_⟩
  let j := N L+1
  let p := fun k=>retainedMovingPoint q g (j-k)
  let ξ := fun k=>movingAlignedSource (ρ:=ρ) T U f w d r h (p k) L
  let e := fun k=>movingFiniteError T f w r h (p k) L
  let ρk := fun k=>movingFiniteResidual (ρ:=ρ) T U f w d r h (p k) L
  let m := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k) L
  let P := fun k=>∏ i∈Finset.range k,m i
  let R := r^2+r*|L|+H^2
  let Cbudget := hermiteResidualBudget U B
  let Cmass := finiteDetuningMassBudget b
  let D := 8*Cbudget*Cmass
  let cn := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L
  let E := movingCorrectedLaunchError q g w r h (f.m w) V L
  let Vₙ := V (outward w*(p j L).1,L)
  let G := H^2*FoldResidual.gamma T*(∑ k∈Finset.range j,P k*FoldResidual.hermite (ξ k/r))
  let shield := transportAmplitude b*Real.exp (-b.exponent*(3*U.δ/(4*r))^2)
  have R0 : 0≤R := by unfold R; positivity
  have par : r*|L|≤1 := (mul_le_mul_of_nonneg_left (detuning_le_width hl) rp.le).trans paramSmall
  have env : actualExcessBudget U*(r^2+r*|L|)≤1/8 := by
    have e := mul_le_mul_of_nonneg_left (detuning_le_width hl) (show 0≤actualExcessBudget U*r by positivity)
    nlinarith only [e,envSmall]
  have atL (k : ℕ) : p k L=q (j-k) (t,L) := retained_moving_point_at g _
  have terminal : (p j L).1=t := by
    rw [atL,Nat.sub_self]
    exact radius_base w L t
  have zero' : (q j (t,L)).1=0 := by
    change outward w * _=0
    rw [zero,mul_zero]
  have atZero : (p 0 L).1=0 := by rw [atL,Nat.sub_zero,zero']
  have arc := ad.arcs L hl
  have st := same_completed_stack rp hp arc
  have bound (i : ℕ) (hi : i≤j) : (q i (t,L)).1∈Icc 0 (7*U.δ/8) := by
    have upper := st.earlier (i:=0) (j:=i) (Nat.zero_le i) hi ht
    change (q i (t,L)).1≤(q 0 (t,L)).1 at upper
    rw [show (q 0 (t,L)).1=t from radius_base w L t] at upper
    have lower := st.earlier (i:=i) (j:=j) hi le_rfl ht
    change (q j (t,L)).1≤(q i (t,L)).1 at lower
    rw [zero'] at lower
    exact ⟨lower,by linarith only [upper,ht.2,arc.range.2,launchRoom,δp]⟩
  have range (k : ℕ) (hk : k≤j) : (p k L).1∈Icc 0 (7*U.δ/8) := by
    rw [atL]; exact bound _ (Nat.sub_le ..)
  have order (k : ℕ) (hk : k<j) : (p k L).1≤(p (k+1) L).1 := by
    rw [atL,atL]
    exact st.earlier (by omega : j-(k+1)≤j-k) (Nat.sub_le ..) ht
  have targetMem (k : ℕ) (hk : k<j) : ((p k L).1,L)∈comparatorTargetRectangle U := ⟨range k hk.le,hl⟩
  have source (k : ℕ) (hk : k<j) := aligned.inverse.source _ (targetMem k hk)
  have cells (k : ℕ) (hk : k<j) :
      ξ k∈Ioo 0 U.δ ∧ ξ k≤15*U.δ/16 ∧ F (ξ k,L)=(p k L).1 ∧
      |ρk k+outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (ξ k/r)|≤
        Cbudget*H^3*(1+2*(ξ k/r))^3*R := by
    obtain ⟨inside,proj,mesh,_⟩ := source k hk
    change ξ k∈Ioo 0 U.δ at inside
    change F (ξ k,L)=(p k L).1 at proj
    change ξ k-(p k L).1∈Icc (h*r^2/64) (5*(h*r^2)) at mesh
    have bu : ξ k≤15*U.δ/16 := by linarith only [mesh.2,(range k hk.le).2,launchRoom]
    have tar : (p k L).1∈Icc 0 (ξ k) := ⟨(range k hk.le).1,by linarith only [mesh.1,mul_pos hp (sq_pos_of_pos rp)]⟩
    have point : (ξ k,L)∈comparatorRectangle U := ⟨Ioo_subset_Icc_self inside,hl⟩
    have room := aligned.inverse.projected.room _ point
    have law := aligned.cells.branchLaw w L hl _ room.le
    exact ⟨inside,bu,proj,actual_aligned_hermite_residual valid rp r1 hp h1 B1 region ord rows inv weights hl
      aligned.geometry par env shiftSmall tubeRoom stageSmall inside bu tar mesh.2 room proj law⟩
  have launchLow : 3*U.δ/4≤(p j L).1 := terminal ▸ ht.1
  have centerEq : cn=(p 0 L).2 := by
    have ge := germ.eq_of_nhdsWithin hl
    change cn=g.height (0,L) at ge
    have atT : target (q j) (t,L)=(0,L) := Prod.ext zero' rfl
    rw [ge,←atT,TargetChart.height,g.atTarget,atL,Nat.sub_zero]
    rfl
  have e0 : e 0=(cn-f.u w 0 L)/r^2-H^2*Q := by
    unfold e movingFiniteError dividedComparatorError shiftedFlowHeight
    rw [atZero,←centerEq]
    unfold orientedFlowHeight H Q
    rw [mul_zero]
    field_simp [rp.ne']; ring
  have launchIn : (p j L).1∈Icc (3*U.δ/4) (7*U.δ/8) := ⟨launchLow,(range j le_rfl).2⟩
  have pc : outward w*(p j L).1∈collar U.δ w := by
    cases w <;> simp only [outward,collar,neg_one_mul,one_mul,mem_Icc] <;>
      constructor <;> linarith only [launchIn.1,launchIn.2,δp]
  have pb : outward w*(p j L).1∈bridge U.δ w :=
    comparator_flow_spatial_mem w ⟨(range j le_rfl).1,by linarith only [launchIn.2,δp]⟩
  have read : orientedFlowHeight f w ((p j L).1,L)=f.m w (outward w*(p j L).1) L :=
    ((flow.1 w).1 _ ⟨pc,pb⟩ L hl).symm
  have err : E=(p j L).2-orientedFlowHeight f w ((p j L).1,L)-h^2*r^4*Vₙ := by
    rw [read]
    unfold E movingCorrectedLaunchError Vₙ p
    rw [Nat.sub_self]
    rfl
  have eN : e j=H^2*(Vₙ-Q)+E/r^2 := by
    unfold e movingFiniteError dividedComparatorError shiftedFlowHeight H Q
    rw [err]
    field_simp [rp.ne']; ring
  have Ebd : |E|≤Cl*h^3*r^4 := by
    simpa only [E,Cl,Kmesh,Real.norm_eq_abs] using launch.value
  -- Use the actual R28 finite Green identity and its mass; no
  -- replacement of multiplier, source, target or stop count.
  obtain ⟨_,_,pre,green,mass,_,_⟩ := comparison
  change (∀ k≤j,0<P k ∧ P k≤transportAmplitude b*Real.exp (-b.exponent*((p k L).1/r)^2)) at pre
  change e 0=P j*e j+∑ k∈Finset.range j,P k*ρk k at green
  change H*(∑ k∈Finset.range j,P k*(6+(p (k+1) L).1/r)^3)≤Cmass at mass
  have pWeight (k : ℕ) (hk : k<j) : (1+2*(ξ k/r))^3≤8*(6+(p (k+1) L).1/r)^3 := by
    obtain ⟨inside,_,mesh,_⟩ := source k hk
    change ξ k∈Ioo 0 U.δ at inside
    change ξ k-(p k L).1∈Icc (h*r^2/64) (5*(h*r^2)) at mesh
    have a : ξ k/r≤(p (k+1) L).1/r+5*H := by
      apply (div_le_iff₀ rp).mpr
      have ee : (p (k+1) L).1/r*r=(p (k+1) L).1 := by field_simp [rp.ne']
      nlinarith only [ee,mesh.2,order k hk]
    have hi : 1+2*(ξ k/r)≤2*(6+(p (k+1) L).1/r) := by linarith only [a,H1]
    exact (pow_le_pow_left₀ (by have := inside.1.le; positivity : 0≤1+2*(ξ k/r)) hi 3).trans_eq (by ring)
  have forceSum : |e 0-P j*e j+outward w*H^2*G|≤D*H^2*R := by
    have eq : e 0-P j*e j+outward w*H^2*G =
        ∑ k∈Finset.range j,P k*(ρk k+outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (ξ k/r)) := by
      rw [green]
      unfold G
      simp only [mul_add,Finset.sum_add_distrib]
      have c (k : ℕ) : P k*(outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (ξ k/r))=
          (outward w*H^2*(H^2*FoldResidual.gamma T))*(P k*FoldResidual.hermite (ξ k/r)) := by ring
      simp_rw [c,←Finset.mul_sum]
      ring
    rw [eq]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have bd (k : ℕ) (hk : k∈Finset.range j) :
        |P k*(ρk k+outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (ξ k/r))|≤
          (8*Cbudget*H^2*R)*(H*(P k*(6+(p (k+1) L).1/r)^3)) := by
      have h := Finset.mem_range.mp hk
      rw [abs_mul,abs_of_pos (pre k h.le).1]
      calc
        _≤P k*(Cbudget*H^3*(1+2*(ξ k/r))^3*R) := mul_le_mul_of_nonneg_left (cells k h).2.2.2 (pre k h.le).1.le
        _≤P k*(Cbudget*H^3*(8*(6+(p (k+1) L).1/r)^3)*R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pWeight k h) (show 0≤Cbudget*H^3 by positivity)) R0) (pre k h.le).1.le
        _=_ := by ring
    have sm := Finset.sum_le_sum bd
    rw [←Finset.mul_sum,←Finset.mul_sum] at sm
    exact sm.trans ((mul_le_mul_of_nonneg_left mass (show 0≤8*Cbudget*H^2*R by positivity)).trans_eq (by unfold D; ring))
  have normalized :
      |(cn-f.u w 0 L)/(h^2*r^4)-Q-P j*(Vₙ-Q)+outward w*G|≤D*R+P j*Cl*h := by
    let z := (cn-f.u w 0 L)/(h^2*r^4)-Q-P j*(Vₙ-Q)+outward w*G
    let err := e 0-P j*e j+outward w*H^2*G
    have eq : H^2*z=err+P j*(E/r^2) := by
      unfold z err
      rw [e0,eN]
      unfold H
      field_simp [hp.ne',rp.ne']; ring
    have launch : |P j*(E/r^2)|≤P j*Cl*h*H^2 := by
      rw [abs_mul,abs_of_pos (pre j le_rfl).1,abs_div,abs_of_nonneg (sq_nonneg r)]
      -- Rewrite the explicit physical launch estimate at its divided scale.
      have b : |E|/r^2≤Cl*h*H^2 := (div_le_iff₀ (sq_pos_of_pos rp)).mpr (by unfold H; convert Ebd using 1; ring)
      exact (mul_le_mul_of_nonneg_left b (pre j le_rfl).1.le).trans_eq (by ring)
    have a := (abs_add_le err (P j*(E/r^2))).trans (add_le_add forceSum launch)
    rw [←eq,abs_mul,abs_of_pos (sq_pos_of_pos Hp)] at a
    apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos Hp))
    change H^2*|z|≤H^2*(D*R+P j*Cl*h)
    linarith only [a]
  have shieldBound : P j≤shield := by
    have a : 3*U.δ/(4*r)≤(p j L).1/r := by
      have a := div_le_div_of_nonneg_right launchLow rp.le
      convert a using 1
      field_simp [rp.ne']
    have b2 := pow_le_pow_left₀ (show 0≤3*U.δ/(4*r) by positivity) a 2
    have ex : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
    apply (pre j le_rfl).2.trans
    unfold shield
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.exp_pos _).le
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left b2 ex.le)
  have last :
      |(cn-f.u w 0 L)/(h^2*r^4)-Q+outward w*G|≤D*R+shield*(Mv+|Q|+Cl*h) := by
    have v : |Vₙ-Q|≤Mv+|Q| := (abs_sub ..).trans (add_le_add (VB _) le_rfl)
    have z := abs_add_le ((cn-f.u w 0 L)/(h^2*r^4)-Q-P j*(Vₙ-Q)+outward w*G) (P j*(Vₙ-Q))
    rw [show (cn-f.u w 0 L)/(h^2*r^4)-Q-P j*(Vₙ-Q)+outward w*G+P j*(Vₙ-Q)=
      (cn-f.u w 0 L)/(h^2*r^4)-Q+outward w*G by ring,abs_mul,abs_of_pos (pre j le_rfl).1] at z
    have e := mul_le_mul_of_nonneg_left v (pre j le_rfl).1.le
    have Cl0 : 0≤Cl := nonneg_of_mul_nonneg_left (show 0≤Cl*(h^3*r^4) from (abs_nonneg E).trans (Ebd.trans_eq (by ring))) (by positivity)
    have cap := mul_le_mul_of_nonneg_right shieldBound (show 0≤Mv+|Q|+Cl*h by
      have := (abs_nonneg Vₙ).trans (VB (outward w*(p j L).1,L))
      positivity)
    linarith only [z,normalized,e,cap]
  exact ⟨cells,atZero,launchLow,centerEq,e0,eN,Ebd,forceSum,normalized,shieldBound,last⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

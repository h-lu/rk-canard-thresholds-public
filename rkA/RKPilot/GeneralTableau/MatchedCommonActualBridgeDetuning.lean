module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeCorrectedHessian
public import RKPilot.GeneralTableau.MatchedCommonBridgeInverseMesh
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.MatchedCommonSelectedCenterGerm

/-! R26. Detuning and inverse-mesh estimates on the exact R25
completed selections, with the same retained center readout.
Every R25 clause is retained; these are analytic prerequisites
for the differentiated, corrected flow-to-map comparison. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

/-- The estimates are joint in the physical target and L, with
each actual retained phase chart (including each seam face).
The center field refers to the actual selected glued graph,
not to a new inverse-phase choice or an exact hit by a prescribed
single orbit. The inverse-mesh estimate is a derivative of the
local fixed-count continuation, including at changes of count. -/
structure SameCompletedBridgeDetuning {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C Csection Kseed Cpar : ℝ)
    (S : Plane→ℝ) (f : Graph) (V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop where
  collar : ∀ z∈collar U.δ w×ˢ Icc U.Llo U.Lhi, |axisPartial (0,1) S z|≤Kseed*r^2
  retained : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L),
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let Cdet := retainedDetuningBudget U.δ Csection Cpar Kseed
    let Choriz := Cpar*(1+Cdet)
    RetainedDetuningData q (t,L) (cell T (canonicalDatum ρ) w d (r^2) h) (N L+1)
      r h (C*(1+Csection)) Cdet Choriz
  inverse : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L),
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let Choriz := Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)
    ∀ j≤N L+1, ∀ g : TargetChart (q j) (t,L),
      let u := fun i=>(q i (t,L)).1
      let D := fun i=>deriv (retainedBackwardRadius q g i) L
      (∀ i≤j, HasDerivAt (retainedBackwardRadius q g i) (D i) L ∧
        |D i|≤8*Choriz*r*(u i-u j)*Real.exp (16*Csection*(u i-u j))) ∧
      D j=0 ∧
      ∀ i<j, ∀ k : TargetChart (q i) (t,L),
        D (i+1)=baseFactor (q i) (q (i+1)) (t,L)*D i+
          horizontalColumn (cell T (canonicalDatum ρ) w d (r^2) h) k (0,1)
  center : let I := Icc U.Llo U.Lhi
    let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
    let Cdet := retainedDetuningBudget U.δ Csection Cpar Kseed
    let Kmesh := 8*Cpar*(1+Cdet)*Real.exp (16*Csection*U.δ)
    ∀ L∈I, |derivWithin center I L|≤Cdet*r^3 ∧
      ∃ t∈Icc (3*U.δ/4) (a L),
        (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
        let q := phaseImage T (canonicalDatum ρ) φ w d r h S
        ∃ g : TargetChart (q (N L+1)) (t,L),
          (center=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
          HasDerivWithinAt center (fderiv ℝ g.height (0,L) (0,1)) I L ∧
          (∀ i≤N L+1,
            let z := (q i (t,L)).1/r
            |deriv (fun l=>retainedBackwardRadius q g i l/r) L|≤Kmesh*r*z) ∧
          FiniteJetBound 1 ((1+Kmesh*U.δ)*Couter*h^3*r^4)
            (movingCorrectedLaunchError q g w r h f V) L

set_option maxHeartbeats 4000000 in
theorem same_completed_bridge_detuning
    {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
    {d r h η K C Csection Cpar Kseed Couter : ℝ} {f : Graph} {V : Plane→ℝ}
    {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (valid : U.valid) (η0 : 0≤η) (Cs0 : 0≤Csection) (Cp : 0≤Cpar) (Ks0 : 0≤Kseed)
    (room : 3*(h*r^2)≤U.δ/8) (small : C*(1+Csection)*r≤1/64) (kr : K*r≤1/128)
    (graph : U.graphRegion=ball 0 (d/2))
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (par : BridgeParameterColumns (ρ:=ρ) T U d r h Cpar)
    (data : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (sreg : ContDiff ℝ 2 S)
    (Couter0 : 0≤Couter)
    (err : ∀ z, FiniteJetBound 1 (Couter*h^3*r^4)
      (fun z=>(liftHeight φ (r^2) z.1 (S z)).2-f z.1 z.2-h^2*r^4*V z) z)
    (launch : ∀ z∈collar U.δ w×ˢ Icc U.Llo U.Lhi, |axisPartial (0,1) S z|≤Kseed*r^2)
    (stage : ∀ L∈Icc U.Llo U.Lhi, BranchRegular T (canonicalDatum ρ) U w d (r^2) h L)
    (reg : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    (centerGerm : ∀ L∈Icc U.Llo U.Lhi,
      ∃ t∈Icc (3*U.δ/4) (a L),
        (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
        ∃ g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L),
          sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun l=>g.height (0,l)) :
    SameCompletedBridgeDetuning (ρ:=ρ) T φ U w d r h C Csection Kseed Cpar S f V Couter a N := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let Cdet := retainedDetuningBudget U.δ Csection Cpar Kseed
  let Choriz := Cpar*(1+Cdet)
  have δp := valid.1
  have Cd0 : 0≤Cdet := by unfold Cdet retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Ch0 : 0≤Choriz := by unfold Choriz; positivity
  have seed (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (t : ℝ) (ht : t∈Icc (3*U.δ/4) (a L)) :
      |axisPartial (0,1) S (base w L t)|≤Kseed*r^2 := by
    have range := (data.arcs L hl).range
    have tb : t≤U.δ := by linarith only [ht.2,range.2,room,δp]
    apply launch
    refine ⟨?_,hl⟩
    cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;>
      constructor <;> linarith only [ht.1,tb,δp]
  have cert (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (t : ℝ) (ht : t∈Icc (3*U.δ/4) (a L)) :
      RetainedDetuningData q (t,L) (cell T (canonicalDatum ρ) w d (r^2) h) (N L+1)
        r h (C*(1+Csection)) Cdet Choriz :=
    same_completed_detuning_transport rp r1 hp h1 valid η0 Cs0 Cp Ks0 room small kr graph curve par data hl ht
      (stage L hl) (fun i hi=>reg L hl i hi t ht) sreg (seed L hl t ht)
  have inverse (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (t : ℝ) (ht : t∈Icc (3*U.δ/4) (a L))
      (j : ℕ) (hj : j≤N L+1) (g : TargetChart (q j) (t,L)) :=
    same_completed_inverse_mesh rp hp Cs0 Ch0 (data.arcs L hl) ht (stage L hl)
      (fun i hi=>reg L hl i hi t ht) (cert L hl t ht) hj g
  refine ⟨launch,cert,inverse,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,near⟩ := centerGerm L hl
  let j := N L+1
  let b : Plane := (t,L)
  let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
  let I := Icc U.Llo U.Lhi
  let u := fun i=>(q i b).1
  have uz : u j=0 := by change outward w * _=0; rw [zero,mul_zero]
  have atZ : target (q j) b=(0,L) := Prod.ext uz rfl
  have smooth : ContDiffAt ℝ 2 g.height (0,L) := atZ ▸ g.height_smooth (reg L hl j le_rfl t ht)
  have dl : HasDerivAt (fun l : ℝ=>(0,l)) ((0,1):Plane) L :=
    (hasDerivAt_const L 0).prodMk (hasDerivAt_id' L)
  have dh := (smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt L dl
  have dd : HasDerivWithinAt center (fderiv ℝ g.height (0,L) (0,1)) I L :=
    (dh.hasDerivWithinAt (s:=I)).congr_of_eventuallyEq near (near.eq_of_nhdsWithin hl)
  have bd := (cert L hl t ht).height j le_rfl g
  rw [atZ] at bd
  refine ⟨by rw [dd.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)]; exact bd, t,ht,zero,g,near,dd,?_,?_⟩
  · intro i hi
    obtain ⟨dri,est⟩ := (inverse L hl t ht j le_rfl g).1 i hi
    have range := (data.arcs L hl).range
    have up : u i≤U.δ := by
      have st := same_completed_stack rp hp (data.arcs L hl)
      have bound := st.earlier (i:=0) (j:=i) (Nat.zero_le _) hi ht
      change u i≤u 0 at bound
      rw [show u 0=t from radius_base w L t] at bound
      linarith only [bound,ht.2,range.2,room,δp]
    have low : 0≤u i := by
      by_cases e : i=j
      · rw [e,uz]
      · exact ((data.arcs L hl).arc.positive i (by dsimp [j] at e hi; omega) t ht).le
    have est' : |deriv (retainedBackwardRadius q g i) L|≤8*Choriz*r*u i*Real.exp (16*Csection*u i) := by
      change |deriv (retainedBackwardRadius q g i) L|≤8*Choriz*r*(u i-u j)*Real.exp (16*Csection*(u i-u j)) at est
      simpa only [uz,sub_zero] using est
    have lift := dri.div_const r
    rw [lift.deriv,abs_div,abs_of_pos rp,div_le_iff₀ rp]
    have ex : Real.exp (16*Csection*u i)≤Real.exp (16*Csection*U.δ) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left up (by positivity : 0≤16*Csection))
    have zEq : r*(u i/r)=u i := by field_simp
    calc
      _≤8*Choriz*r*u i*Real.exp (16*Csection*u i) := est'
      _≤8*Choriz*r*u i*Real.exp (16*Csection*U.δ) := mul_le_mul_of_nonneg_left ex (by positivity)
      _=8*Cpar*(1+Cdet)*Real.exp (16*Csection*U.δ)*r*(u i/r)*r := by
        rw [show 8*Cpar*(1+Cdet)*Real.exp (16*Csection*U.δ)*r*(u i/r)*r=
          8*Cpar*(1+Cdet)*Real.exp (16*Csection*U.δ)*(r*(u i/r))*r by ring,zEq]
        unfold Choriz
        ring
  · let Kmesh := 8*Choriz*Real.exp (16*Csection*U.δ)
    have K0 : 0≤Kmesh := by unfold Kmesh; positivity
    have est := ((inverse L hl t ht j le_rfl g).1 0 (Nat.zero_le j)).2
    change |deriv (retainedBackwardRadius q g 0) L|≤
      8*Choriz*r*(u 0-u j)*Real.exp (16*Csection*(u 0-u j)) at est
    have start : u 0=t := radius_base w L t
    rw [uz,sub_zero,start] at est
    have tp : 0≤t := by linarith only [ht.1,δp]
    have tb : t≤U.δ := by
      linarith only [ht.2,(data.arcs L hl).range.2,room,δp]
    have ex : Real.exp (16*Csection*t)≤Real.exp (16*Csection*U.δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left tb (by positivity))
    have motion : |deriv (retainedBackwardRadius q g 0) L|≤Kmesh*U.δ := by
      refine est.trans ?_
      unfold Kmesh
      calc
        _≤8*Choriz*r*t*Real.exp (16*Csection*U.δ) :=
          mul_le_mul_of_nonneg_left ex (by positivity)
        _≤8*Choriz*U.δ*Real.exp (16*Csection*U.δ) := by
          have p := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left tp r1).trans tb)
            (show 0≤8*Choriz by positivity)
          have q := mul_le_mul_of_nonneg_right p (Real.exp_nonneg (16*Csection*U.δ))
          nlinarith only [q]
        _=_ := by ring
    exact (moving_corrected_launch_jet Couter0 hp.le (mul_nonneg K0 δp.le) g
      (reg L hl 0 (Nat.zero_le _) t ht) err motion).mono le_rfl (le_of_eq (by unfold Kmesh Choriz Cdet; ring))

set_option maxHeartbeats 5000000 in
def ActualAmbientBridgeDetuning {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0, ∃ η>0, ∃ Cjoint>0, ∃ M₂>0, ∃ K23>0, ∃ Ch>0, ∃ K24>0,
    ∃ Jr25≥0, ∃ Cr25≥0, ∃ Jt25≥0, ∃ Cf25≥0, ∃ Ic25≥0, ∃ Ib25≥0, ∃ Cs25≥0, ∃ Cz25≥0,
    ∃ Cp25≥0, ∃ Ct25≥0, ∃ Ch25>0,
    ∃ Cpar>0, ∃ Kseed>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧ η≤U.δ/8 ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ ∧
            (∀ z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi, |axisPartial (1,0) S z|≤Klaunch*r^2) ∧
            SameCompletedSectionData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge Ccell Csection P S σ ∧
            ∃ (a : ℝ→ℝ) (N : ℝ→ℕ),
              SameCompletedWingAdmission (ρ:=ρ) (F.atParam θ) φ U' w d r h η Kbridge Ccell Csection P S σ a N ∧
              (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w),
                ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cjoint*h*‖p-q‖) ∧
              (∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤M₂*‖z-u‖) ∧
              (∀ z u, |S u-S z-fderiv ℝ S z (u-z)|≤M₂*‖u-z‖^2) ∧
              (∀ z u, |r^2*S u-r^2*S z-r^2*fderiv ℝ S z (u-z)|≤r^2*M₂*‖u-z‖^2) ∧
              (∀ p∈normalOpenStrip (Sf w), ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cjoint*h) ∧
              (∀ z, outward w*z.1-outward w*(numericalGraphBase P S z).1≥h*r^2/8) ∧
              (∀ z, 2*U.δ+2*m<outward w*z.1 → S z=Sf w z) ∧
              ContDiff ℝ 2 (S:Plane→ℝ) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 (S:Plane→ℝ) z‖≤M₂ ∧
                ‖iteratedFDeriv ℝ 2 (fun b=>r^2*S b) z‖≤r^2*M₂) ∧
              (∀ L∈Icc U'.Llo U'.Lhi,
                BranchRegular (F.atParam θ) J U' w d (r^2) h L ∧
                (∀ i≤N L+1, ∀ t∈Icc (3*U'.δ/4) (a L),
                  let q := phaseImage (F.atParam θ) J φ w d r h S i
                  ContDiffAt ℝ 2 q (t,L) ∧ Nonempty (TargetChart q (t,L))) ∧
                ∀ i≤N L,
                  let q := phaseImage (F.atParam θ) J φ w d r h S
                  ∀ (j : TargetChart (q i) (3*U'.δ/4,L)) (k : TargetChart (q (i+1)) (a L,L)),
                    TargetSeam j k) ∧
              min old.κ (7*U.δ/8)*h/4≤β^2-q ∧
              (∀ z, FiniteJetBound 3 (B+Mv) Sc z) ∧
              ContDiff ℝ 3 Sc ∧
              (∀ z, correctedHessianFibreVariation P S Sc z≤
                (1+(B+1))*‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖+
                correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint*Ccorr*h^4*r^2) ∧

              (∀ p∈normalOpenStrip (Sf w), ∀ t∈normalOpenStrip (Sf w), p.1=t.1 →
                ‖iteratedFDeriv ℝ 2 P p-iteratedFDeriv ℝ 2 P t‖≤Ch*h*‖p-t‖) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖≤Ch*Ccorr*h^4*r^2 ∧
                correctedHessianFibreVariation P S Sc z≤
                  ((1+(B+1))*Ch+correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint)*Ccorr*h^4*r^2) ∧
              (∃ τ : Plane→Plane,
                Function.LeftInverse τ (numericalGraphBase P Sc) ∧
                Function.RightInverse τ (numericalGraphBase P Sc) ∧
                ContDiff ℝ 2 τ ∧
                let Fc := numericalGraphBase P Sc
                let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
                ContDiff ℝ 2 res ∧
                (∀ z, FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z) ∧
                (∀ z, ‖iteratedFDeriv ℝ 2 pre z‖≤
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc z)‖+
                    (C17+Ct)*(Cjoint*(B+1)^2+r^2*D*(B+Mv))*h^5*r^2) ∧
                (∀ y, β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
                  (B+1)^2*(1+(B+1))*
                    ‖iteratedFDeriv ℝ 2 P (σ y,S (σ y))-iteratedFDeriv ℝ 2 P (σ y,Sc (σ y))‖+
                  K23*h^4*r^2) ∧
                (∀ y, β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
                  K24*h^4*r^2) ∧
                (∀ z∈tsupport (buf w).χ₀,
                  let T := oriented (F.atParam θ) w
                  let ξ := w.sign*h
                  FiniteJetBound 2 (Jr25*h) (fun u=>scaledStageOutput T (r^2) ξ (u,Sc u)) z ∧
                  FiniteJetBound 2 (r^2*Cr25*h^4)
                    (fun u=>scaledStageOutput T (r^2) ξ (u,Sc u)-
                      affineThirdPolynomial (r^2) ξ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) Sc u) z ∧
                  FiniteJetBound 2 (Jt25*h) (fun u=>affineTimeReadback (r^2) (u,Sc u) (time (u,Sc u))) z ∧
                  FiniteJetBound 2 (r^2*Cf25*h^4)
                    (fun u=>affineTimeReadback (r^2) (u,Sc u) (time (u,Sc u))-
                      affineThirdPolynomial (r^2) ξ (1/3) (1/6) Sc u) z) ∧
                (∀ t∈Icc 0 h, ∀ z, FiniteJetBound 2 (r^2*Cz25*t)
                  (fun u=>(g w (u,Sc u) t).1-u) z) ∧
                (∀ z,
                  let T := oriented (F.atParam θ) w
                  let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                    ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) (Cubic.alpha T) (Cubic.beta T) (Sf w) u
                  FiniteJetBound 2 (r^2*Ic25*h^4) R z ∧
                  FiniteJetBound 2 (r^4*Ib25*h^4) (fun u=>(R u).1) z ∧
                  FiniteJetBound 2 (r^2*Cs25*h^3) (fun u=>P (u,Sc u)-time (u,Sc u)) z ∧
                  FiniteJetBound 2 (r^4*Cs25*h^3) (fun u=>(P (u,Sc u)).1-(time (u,Sc u)).1) z) ∧
                let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                  (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
                ∀ z,
                  FiniteJetBound 2 (Cp25*h^4*r^2)
                    (correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ) z ∧
                  FiniteJetBound 2 (Ct25*h^4*r^2)
                    (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                  FiniteJetBound 2 ((Cp25+Ct25)*h^4*r^2) res z ∧
                  FiniteJetBound 2 (Ch25*h^3*r^2) Err z ∧
                  FiniteJetBound 2 (Ch25*h^3*r^4)
                    (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z) ∧
              let center := sameGluedGraph (ρ:=ρ) (F.atParam θ) φ U' w d r h S a N 0
              ContDiffOn ℝ 2 center (Icc U'.Llo U'.Lhi) ∧
              (∀ L∈Icc U'.Llo U'.Lhi,
                ∃ t∈Icc (3*U'.δ/4) (a L),
                  (arcPoint (F.atParam θ) J φ w d r h L S (N L+1) t).1=0 ∧
                  ∃ g : TargetChart (phaseImage (F.atParam θ) J φ w d r h S (N L+1)) (t,L),
                    center=ᶠ[𝓝[Icc U'.Llo U'.Lhi] L] fun l=>g.height (0,l)) ∧
              SameCompletedBridgeDetuning (ρ:=ρ) (F.atParam θ) φ U' w d r h Ccell Csection Kseed Cpar S (f.m w) (V w) C18 a N

set_option maxHeartbeats 18000000 in
/-- R26 extends the actual same-selection R25 construction, without
reselecting either graph, its h-independent correction, any
phase arc, stopping index, or physical section. The new transport
is for detuning and the inverse-source mesh, not yet a corrected
flow-minus-map remainder along the inner stack. -/
theorem theorem_a_ii_ambient_bridge_detuning {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeDetuning (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeDetuning
  have parent := theorem_a_ii_ambient_bridge_corrected_hessian hΩ F
  unfold ActualAmbientBridgeCorrectedHessian at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    Jr25,Jr0,Cr25,Cr0,Jt25,Jt0,Cf25,Cf0,Ic25,Ic0,Ib25,Ib0,Cs25,Cs0,Cz25,Cz0,Cp25,Cp0,Ct25,Ct0,Ch25,Ch25p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  have δp := valid.1
  have strip0 := zero_le_one.trans old.strip_one
  obtain ⟨Hpar,Hparp,Cpar,Cparp,Hpar1,columns⟩ := uniform_physical_parameter_columns (ρ:=ρ) F U' dp
  let Kseed := bridgeReferenceDetuningBudget U.δ old.strip B+Mv+C18
  have Kseedp : 0<Kseed := by unfold Kseed bridgeReferenceDetuningBudget; positivity
  let R' := min R (min 1 (min (1/(64*(Ccell*(1+Csection)))) (1/(128*Kbridge))))
  let H' := min H (min Hpar (min 1 (U.δ/24)))
  have R'p : 0<R' := by unfold R'; positivity
  have H'p : 0<H' := by unfold H'; positivity
  have rfaces : R'≤R ∧ R'≤1 ∧ R'≤1/(64*(Ccell*(1+Csection))) ∧ R'≤1/(128*Kbridge) := by
    have e : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using e
  have hfaces : H'≤H ∧ H'≤Hpar ∧ H'≤1 ∧ H'≤U.δ/24 := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  refine ⟨R',R'p,H',H'p,H₀,hfaces.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    Jr25,Jr0,Cr25,Cr0,Jt25,Jt0,Cf25,Cf0,Ic25,Ic0,Ib25,Ib0,Cs25,Cs0,Cz25,Cz0,Cp25,Cp0,Ct25,Ct0,Ch25,Ch25p,
    Cpar,Cparp,Kseed,Kseedp,U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,?_⟩
  intro r hr
  have rp := hr.1
  have r1 := hr.2.trans rfaces.2.1
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have small : Ccell*(1+Csection)*r≤1/64 := by
    have e := (le_div_iff₀ (show 0<64*(Ccell*(1+Csection)) by positivity)).mp (hr.2.trans rfaces.2.2.1)
    nlinarith only [e]
  have kr : Kbridge*r≤1/128 := by
    have e := (le_div_iff₀ (show 0<128*Kbridge by positivity)).mp (hr.2.trans rfaces.2.2.2)
    nlinarith only [e]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rfaces.1⟩
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
  have hp := hh.1
  have h1 := hh.2.trans hfaces.2.2.1
  have room : 3*(h*r^2)≤U'.δ/8 := by
    change 3*(h*r^2)≤U.δ/8
    linarith only [hh.2.trans hfaces.2.2.2,mul_le_of_le_one_right hp.le ν1]
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
    τdata,fixval,corrEntry,q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,
    md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,gap₂,sc3,scReg3,fibre2,mh,hb,corrected,centerReg,centerGerm⟩ :=
      maps h ⟨hp,hh.2.trans hfaces.1⟩ w
  have ref := (refs w).2.2.1
  have vjet := (Vbounded w).2.1
  have launch (z : Plane) (hz : z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi) :
      |axisPartial (0,1) S z|≤Kseed*r^2 := by
    have initial := canonical_reference_launch_detuning valid rp Bp.le mp curve ref (buf w) hz
    exact corrected_bridge_launch_detuning (sq_nonneg r) hp.le h1 Mvp.le C18p.le
      (ref.joint.1.differentiable (by decide) z) vjet initial ((sharp z).1)
  have errPhys (z : Plane) : FiniteJetBound 1 (C18*h^3*r^4)
      (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z :=
    (sharp z).2.2
  have reg (L : ℝ) (hl : L∈Icc U'.Llo U'.Lhi) (i : ℕ) (hi : i≤N L+1) (t : ℝ) (ht : t∈Icc (3*U'.δ/4) (a L)) :
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L) :=
    ((phase L hl).2.1 i hi t ht).1
  have newData : SameCompletedBridgeDetuning (ρ:=ρ) T φ U' w d r h Ccell Csection Kseed Cpar S (f.m w) (V w) C18 a N :=
    same_completed_bridge_detuning rp r1 hp h1 valid' ηp.le Csectionp.le Cparp.le Kseedp.le room small kr
      graph curve (columns r ⟨rp,r1⟩ h ⟨hp,hh.2.trans hfaces.2.1⟩ θ) admission s2 C18p.le errPhys launch
      (fun L hl=>(phase L hl).1) reg centerGerm
  exact ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
    τdata,fixval,corrEntry,q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,
    md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,gap₂,sc3,scReg3,fibre2,mh,hb,corrected,centerReg,centerGerm,newData⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

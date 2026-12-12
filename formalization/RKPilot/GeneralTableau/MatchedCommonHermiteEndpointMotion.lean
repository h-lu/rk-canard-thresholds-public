module
public import RKPilot.GeneralTableau.MatchedCommonActualHermitePartialGap
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeDetuning
import all RKPilot.GeneralTableau.MatchedCommonBridgeInverseMesh
import all RKPilot.GeneralTableau.MatchedCommonSelectedCenterGerm
import all RKPilot.GeneralTableau.MatchedCommonMovingFiniteRecurrence

/-! R33. Lock the physical center normalization and the actual
moving launch on the very same retained chart. The terminal
correction is the original h-independent V, not the constant
tableau shift. All identities used for differentiating it hold on
the within-detuning germ, not just at the base parameter. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open scoped Topology ContDiff BigOperators
noncomputable section

def normalizedHermiteCenter {n : ℕ} (T : Table n) (f : Selection) (w : Wing)
    (r h : ℝ) (center : ℝ→ℝ) : ℝ→ℝ :=
  fun l=>(center l-f.u w 0 l)/(h^2*r^4)-heightShift T

def retainedHermiteCorrection (V : Plane→ℝ) (w : Wing) (p : ℝ→Plane) : ℝ→ℝ :=
  fun l=>V (outward w*(p l).1,l)

structure HermiteTerminalRadius (u : ℝ→ℝ) (δ r Kmesh L : ℝ) : Prop where
  lower : 3*δ/4≤u L
  upper : u L≤7*δ/8
  derivative : HasDerivAt u (deriv u L) L
  motion : |deriv u L|≤Kmesh*r*u L

/-- R26's actual inverse-mesh estimate applies to the given
R32 chart itself. No independently selected center phase is used. -/
theorem actual_hermite_terminal_radius {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h η K C Csection Cpar Kseed Couter L t : ℝ}
    {f : Selection} {P : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (_hp : 0<h)
    (Cs0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed)
    (room : 5*(h*r^2)≤U.δ/16)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (detuning : SameCompletedBridgeDetuning (ρ:=ρ) T φ U w d r h C Csection Kseed Cpar S (f.m w) V Couter a N)
    (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L))
    (zero : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L)) :
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    HermiteTerminalRadius (retainedBackwardRadius q g 0) U.δ r Kmesh L := by
  let j := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let u := retainedBackwardRadius q g 0
  let Ch := Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)
  have δp := valid.1
  have atL : u L=t := (retained_backward_radius_at g 0).trans (radius_base w L t)
  have upper : u L≤7*U.δ/8 := by
    rw [atL]
    linarith only [ht.2,(ad.arcs L hl).range.2,room,δp]
  have lower : 3*U.δ/4≤u L := atL ▸ ht.1
  have hit : (q j (t,L)).1=0 := by change outward w * _=0; rw [zero,mul_zero]
  have read := (detuning.inverse L hl t ht j le_rfl g).1 0 (Nat.zero_le j)
  change HasDerivAt u (deriv u L) L ∧
    |deriv u L|≤8*Ch*r*((q 0 (t,L)).1-(q j (t,L)).1)*
      Real.exp (16*Csection*((q 0 (t,L)).1-(q j (t,L)).1)) at read
  rw [hit,sub_zero,show (q 0 (t,L)).1=t from radius_base w L t,←atL] at read
  have Ch0 : 0≤Ch := by unfold Ch retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have e : Real.exp (16*Csection*u L)≤Real.exp (16*Csection*U.δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [upper,δp]) (by positivity))
  have u0 : 0≤u L := by linarith only [lower,δp]
  have b := mul_le_mul_of_nonneg_left e (show 0≤8*Ch*r*u L by positivity)
  exact ⟨lower,upper,read.1,read.2.trans (b.trans_eq (by unfold Ch u; ring))⟩

/-- Literal normalized center function and its total derivative
read from the original center chart. The germ is valid at count
switches as well, because the inherited center germ is within I. -/
structure HermiteCenterReadback (A : RetainedHermiteMotion) (I : Set ℝ)
    (L H : ℝ) (cn : ℝ→ℝ) : Prop where
  germ : (fun l=>A.e 0 l/H^2)=ᶠ[𝓝[I] L] cn
  column : HasDerivWithinAt cn (derivWithin (A.e 0) I L/H^2) I L

theorem actual_hermite_center_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {w : Wing} {d r h L t : ℝ}
    {S : Plane→ℝ} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r)
    (zero : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L))
    (reg : ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L))
    (germ : sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[Icc U.Llo U.Lhi] L]
      fun l=>g.height (0,l)) :
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h
      (fun k=>retainedMovingPoint q g (N L+1-k))
    HermiteCenterReadback A (Icc U.Llo U.Lhi) L (h*r)
      (normalizedHermiteCenter T f w r h (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0)) := by
  let j := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (j-k)
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let c := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
  let cn := normalizedHermiteCenter T f w r h c
  have δp := valid.1
  have hit : (q j (t,L)).1=0 := by change outward w * _=0; rw [zero,mul_zero]
  have b : target (q j) (t,L)=(0,L) := Prod.ext hit rfl
  have cD := ((g.height_smooth reg).differentiableAt (by decide)).hasFDerivAt
  rw [b] at cD
  have gd := cD.comp_hasDerivAt L ((hasDerivAt_const L (0:ℝ)).prodMk (hasDerivAt_id' L))
  have gx : ∀ᶠ l in 𝓝[I] L,(p 0 l).1=0 := by
    have near := ((continuousAt_const (y:=(0:ℝ))).prodMk (continuousAt_id (x:=L))).tendsto.eventually (b ▸ g.right)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds] with l h
    unfold p retainedMovingPoint
    rw [Nat.sub_zero,hit]
    exact h
  have gy (l : ℝ) : (p 0 l).2=g.height (0,l) := by
    unfold p retainedMovingPoint TargetChart.height
    rw [Nat.sub_zero,hit]
  have eGerm : A.e 0=ᶠ[𝓝[I] L] fun l=>(g.height (0,l)-shiftedFlowHeight T f w r h (0,l))/r^2 := by
    filter_upwards [gx] with l hx
    change ((p 0 l).2-shiftedFlowHeight T f w r h ((p 0 l).1,l))/r^2=_
    rw [hx,gy]
  have fd := moving_shifted_flow_height_derivative (T:=T) (h:=h) (u:=fun _=>0)
    geom (show (0,L)∈comparatorRectangle U from ⟨⟨le_rfl,δp.le⟩,hl⟩)
    (by filter_upwards [self_mem_nhdsWithin (s:=I) (a:=L)] with l hl
        exact ⟨⟨le_rfl,δp.le⟩,hl⟩)
    (hasDerivWithinAt_const L I (0:ℝ))
  have ed := ((gd.hasDerivWithinAt.sub fd).div_const (r^2)).congr_of_eventuallyEq eGerm
    (eGerm.eq_of_nhdsWithin hl)
  have er : HasDerivWithinAt (A.e 0) (derivWithin (A.e 0) I L) I L :=
    (ed.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)) ▸ ed
  have link : (fun l=>A.e 0 l/H^2)=ᶠ[𝓝[I] L] cn := by
    filter_upwards [eGerm,germ] with l he hc
    change A.e 0 l/H^2=(c l-f.u w 0 l)/(h^2*r^4)-heightShift T
    rw [he]
    change c l=g.height (0,l) at hc
    rw [hc]
    unfold H shiftedFlowHeight orientedFlowHeight
    rw [mul_zero]
    field_simp [rp.ne',hp.ne']
    ring
  exact ⟨link,(er.div_const (H^2)).congr_of_eventuallyEq link.symm
    (link.eq_of_nhdsWithin hl).symm⟩

/-- Endpoint data in divided height, including genuine derivatives
of both the h-independent correction and the moving corrected launch.
The source base is in the interior of the original overlap germ. -/
structure HermiteTerminalReadback (A : RetainedHermiteMotion) (I : Set ℝ)
    (L H r q Claunch h Mv Kmesh δ : ℝ) (N : ℕ)
    (v E : ℝ→ℝ) : Prop where
  germ : A.e N=ᶠ[𝓝[I] L] fun l=>H^2*(v l-q)+E l/r^2
  value : A.e N L=H^2*(v L-q)+E L/r^2
  column : HasDerivWithinAt (A.e N)
    (H^2*derivWithin v I L+derivWithin E I L/r^2) I L
  correction : HasDerivWithinAt v (derivWithin v I L) I L
  correctionValue : |v L|≤Mv
  correctionRate : |derivWithin v I L|≤Mv*(1+Kmesh*δ)
  launchColumn : HasDerivWithinAt E (derivWithin E I L) I L
  launchValue : |E L|≤Claunch*h^3*r^4
  launchRate : |derivWithin E I L|≤Claunch*h^3*r^4
  radiusColumn : HasDerivWithinAt (A.z N) (derivWithin (A.z N) I L) I L
  radiusRate : |derivWithin (A.z N) I L|≤Kmesh*r*A.z N L
  radiusRoom : A.z N L∈Icc (3*δ/(4*r)) (δ/r)

theorem actual_hermite_terminal_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {w : Wing} {d r h L t Mv Kmesh Claunch : ℝ}
    {S V : Plane→ℝ} {j : ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (_hp : 0<h) (hl : L∈Icc U.Llo U.Lhi)
    (Km0 : 0≤Kmesh) (Mv0 : 0≤Mv)
    (flow : flowOK U φ (canonicalDatum ρ) r f) (VB : boundedJointJet 4 Mv V)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S j) (t,L))
    (radius : HermiteTerminalRadius (retainedBackwardRadius
      (phaseImage T (canonicalDatum ρ) φ w d r h S) g 0) U.δ r Kmesh L)
    (launch : FiniteJetBound 1 (Claunch*h^3*r^4)
      (movingCorrectedLaunchError (phaseImage T (canonicalDatum ρ) φ w d r h S) g w r h (f.m w) V) L) :
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let p := fun k=>retainedMovingPoint q g (j-k)
    let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
    HermiteTerminalReadback A (Icc U.Llo U.Lhi) L (h*r) r (heightShift T)
      Claunch h Mv Kmesh U.δ j (retainedHermiteCorrection V w (p j))
      (movingCorrectedLaunchError q g w r h (f.m w) V) := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (j-k)
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let u := retainedBackwardRadius q g 0
  let Vt := retainedHermiteCorrection V w (p j)
  let E := movingCorrectedLaunchError q g w r h (f.m w) V
  let B := fun l : ℝ=>(outward w*u l,l)
  have δp := valid.1
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have ud : HasDerivAt u (deriv u L) L := radius.derivative
  have box : U.δ/2<u L ∧ u L<U.δ := by
    constructor <;> linarith only [radius.lower,radius.upper,δp]
  have near : ∀ᶠ l in 𝓝[I] L,u l∈Ioo (U.δ/2) U.δ := by
    exact ((continuousAt_const.eventually_lt ud.continuousAt box.1).and
      (ud.continuousAt.eventually_lt continuousAt_const box.2)).filter_mono nhdsWithin_le_nhds
  have room (l : ℝ) (hu : u l∈Ioo (U.δ/2) U.δ) :
      outward w*u l∈collar U.δ w∩bridge U.δ w := by
    cases w <;> simp only [outward,collar,bridge,neg_one_mul,one_mul,mem_inter_iff,mem_Icc] <;>
      constructor <;> constructor <;> linarith only [hu.1,hu.2,δp]
  have ue (l : ℝ) : (p j l).1=u l := by unfold p u retainedMovingPoint retainedBackwardRadius; rw [Nat.sub_self]
  have vEq : Vt=V∘B := by
    funext l
    change V (outward w*(p j l).1,l)=V (outward w*u l,l)
    rw [ue]
  have eqE (l : ℝ) : E l=(p j l).2-f.m w (outward w*u l) l-h^2*r^4*Vt l := by
    unfold E movingCorrectedLaunchError Vt retainedHermiteCorrection p retainedMovingPoint u retainedBackwardRadius
    rw [Nat.sub_self]
  have eGerm : A.e j=ᶠ[𝓝[I] L] fun l=>H^2*(Vt l-heightShift T)+E l/r^2 := by
    filter_upwards [near,self_mem_nhdsWithin (s:=I) (a:=L)] with l hu hl
    have same := (flow.1 w).1 (outward w*u l) (room l hu) l hl
    change ((p j l).2-shiftedFlowHeight T f w r h ((p j l).1,l))/r^2=_
    rw [ue,eqE,shiftedFlowHeight,orientedFlowHeight,←same]
    unfold H
    field_simp [rp.ne']
    ring
  have Bd : HasDerivAt B ((outward w*deriv u L,1):Plane) L :=
    (ud.const_mul (outward w)).prodMk (hasDerivAt_id' L)
  have Bnorm : ‖((outward w*deriv u L,1):Plane)‖≤1+Kmesh*U.δ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_one,abs_mul,outward_abs,one_mul]
    have bound := radius.motion
    have u0 : 0≤u L := by linarith only [radius.lower,δp]
    have b := mul_le_mul_of_nonneg_left r1 (show 0≤Kmesh*u L by positivity)
    have uδ : u L≤U.δ := by linarith only [radius.upper,δp]
    have c := mul_le_mul_of_nonneg_left uδ Km0
    exact max_le (by nlinarith only [bound,b,c]) (by linarith only [mul_nonneg Km0 δp.le])
  have vd := (VB.1.differentiable (by decide) (B L)).hasFDerivAt.comp_hasDerivAt L Bd
  change HasDerivAt (V∘B) (fderiv ℝ V (B L) ((outward w*deriv u L,1):Plane)) L at vd
  rw [←vEq] at vd
  have vD : HasDerivWithinAt Vt (derivWithin Vt I L) I L := vd.differentiableAt.differentiableWithinAt.hasDerivWithinAt
  have Vval : |Vt L|≤Mv := by rw [vEq]; simpa only [Function.comp_apply,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using VB.2 (B L) 0 (by decide)
  have vB : |derivWithin Vt I L|≤Mv*(1+Kmesh*U.δ) := by
    rw [vd.hasDerivWithinAt.derivWithin uid,←Real.norm_eq_abs]
    have b : ‖fderiv ℝ V (B L)‖≤Mv := by rw [←norm_iteratedFDeriv_one]; exact VB.2 (B L) 1 (by decide)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul b Bnorm (norm_nonneg _) Mv0)
  have eD : HasDerivWithinAt E (derivWithin E I L) I L :=
    (launch.regular.differentiableAt (by decide)).differentiableWithinAt.hasDerivWithinAt
  have Eb : |E L|≤Claunch*h^3*r^4 := by simpa only [Real.norm_eq_abs] using launch.value
  have EdB : |derivWithin E I L|≤Claunch*h^3*r^4 := by
    rw [(launch.regular.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin uid,←Real.norm_eq_abs]
    rw [norm_deriv_eq_norm_fderiv,←norm_iteratedFDeriv_one]
    exact launch.bound 1 le_rfl
  have termD := ((vD.sub_const (heightShift T)).const_mul (H^2)).add (eD.div_const (r^2))
  have term := termD.congr_of_eventuallyEq eGerm (eGerm.eq_of_nhdsWithin hl)
  have zEq : A.z j=fun l=>u l/r := by funext l; change (p j l).1/r=u l/r; rw [ue]
  have zd : HasDerivWithinAt (A.z j) (deriv u L/r) I L := by rw [zEq]; exact ud.hasDerivWithinAt.div_const r
  have zD : HasDerivWithinAt (A.z j) (derivWithin (A.z j) I L) I L := (zd.derivWithin uid) ▸ zd
  have zB : |derivWithin (A.z j) I L|≤Kmesh*r*A.z j L := by
    rw [zd.derivWithin uid,abs_div,abs_of_pos rp,zEq]
    rw [show Kmesh*r*(u L/r)=Kmesh*r*u L/r by ring]
    exact div_le_div_of_nonneg_right radius.motion rp.le
  have zroom : A.z j L∈Icc (3*U.δ/(4*r)) (U.δ/r) := by
    rw [zEq]
    refine ⟨?_,div_le_div_of_nonneg_right (by linarith only [radius.upper,δp]) rp.le⟩
    rw [show 3*U.δ/(4*r)=(3*U.δ/4)/r by ring]
    exact div_le_div_of_nonneg_right radius.lower rp.le
  exact ⟨eGerm,eGerm.eq_of_nhdsWithin hl,term,vD,Vval,vB,eD,Eb,EdB,zD,zB,zroom⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

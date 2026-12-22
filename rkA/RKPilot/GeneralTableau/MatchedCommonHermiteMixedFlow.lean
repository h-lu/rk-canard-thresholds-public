module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeHermiteQuadratureTransport
import all RKPilot.GeneralTableau.FlowMixedDerivative
import all RKPilot.GeneralTableau.MatchedCommonMovingChordColumns

/-! R31. Spatial Taylor columns of the literal R27 comparator, including
the detuning column at the closed L faces. The detuning column solves a
differentiated graph equation with the true signed affine parameter.
No differentiation of the R29 value remainder is involved. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open scoped Topology ContDiff
noncomputable section

/-- Higher spatial columns, constructed from the actual two first columns.
The parameter column is in divided height and its direction is L (not
the unscaled physical detuning lambda). -/
structure InnerComparatorColumns where
  Y : ℝ→ℝ
  a : ℝ→ℝ
  p : ℝ→ℝ
  b : ℝ→ℝ
  c : ℝ→ℝ
  d : ℝ→ℝ
  Q : ℝ→ℝ
  Q₁ : ℝ→ℝ
  Q₂ : ℝ→ℝ
  Q₃ : ℝ→ℝ

def innerComparatorColumns (U : Uniform) (f : Selection) (w : Wing) (r L : ℝ) :
    InnerComparatorColumns :=
  let Y := fun z=>orientedFlowHeight f w (r*z,L)/r^2
  let a := fun z=>z^2-Y z
  let p := fun z=>(z-outward w*r*L)/a z
  let b := fun z=>(1-(2*z-p z)*p z)/a z
  let c := fun z=>(-(2-b z)*p z-2*(2*z-p z)*b z)/a z
  let d := fun z=>(c z*p z-3*(2-b z)*b z-3*(2*z-p z)*c z)/a z
  let Q := fun z=>comparatorFlowDetuning U f w (r*z,L)/r^2
  let Q₁ := fun z=>(p z*Q z-outward w*r)/a z
  let Q₂ := fun z=>(b z*Q z+(2*p z-2*z)*Q₁ z)/a z
  let Q₃ := fun z=>(c z*Q z+(3*b z-2)*Q₁ z+(3*p z-4*z)*Q₂ z)/a z
  ⟨Y,a,p,b,c,d,Q,Q₁,Q₂,Q₃⟩

/-- The differentiated continuous graph equation, read on the same
physical comparator. Equality of the two mixed slots is obtained by the
closed-rectangle partial derivative lemma; no joint C² limit is presumed. -/
theorem actual_comparator_detuning_spatial {U : Uniform} {f : Selection} {w : Wing}
    {r L u : ℝ} (valid : U.valid)
    (geom : ActualFlowComparatorGeometry U f w r)
    (hu : u∈Icc 0 U.δ) (hl : L∈Icc U.Llo U.Lhi) :
    HasDerivWithinAt (fun s=>comparatorFlowDetuning U f w (s,L))
      (comparatorSlopeL U f w r (u,L)) (Icc 0 U.δ) u := by
  obtain ⟨dj,dc⟩ := actual_comparator_slope_differential geom
  have lc : ContinuousOn (comparatorSlopeL U f w r) (comparatorRectangle U) := by
    have e := dc.clm_apply (g:=fun _ : Plane=>(0,1)) continuousOn_const
    simpa [comparatorSlopeDifferential, Function.comp_def] using e
  apply mixed_from_continuous_partial valid.2.1
    (Y:=orientedFlowHeight f w) (Q:=comparatorFlowSlope f w r)
    (V:=comparatorFlowDetuning U f w) (R:=comparatorSlopeL U f w r)
    (fun z hz l hl=>geom.spatial (z,l) ⟨hz,hl⟩)
    (fun z hz l hl=>geom.detuning (z,l) ⟨hz,hl⟩) ?_ lc hu hl
  intro z hz l hl
  have e := (dj (z,l) ⟨hz,hl⟩).comp_hasDerivWithinAt l
    ((hasDerivAt_const l z).prodMk (hasDerivAt_id' l)).hasDerivWithinAt
    (fun t ht=>show (z,t)∈comparatorRectangle U from ⟨hz,ht⟩)
  simpa [comparatorSlopeDifferential, Function.comp_def] using e

/-- Exact derivative chains on the original closed bridge. Q is the
actual total-L column at a *fixed* abscissa; the moving source and target
terms will be added by the chain rule, not conflated with Q. -/
structure ActualInnerComparatorDerivatives (U : Uniform) (f : Selection) (w : Wing)
    (r L : ℝ) : Prop where
  physical : ∀ z∈Icc 0 (U.δ/r),
    let j := innerComparatorColumns U f w r L
    j.a z=comparatorFast f w r (r*z,L) ∧
    j.p z=comparatorFlowSlope f w r (r*z,L)/r ∧
    j.a z∈Icc (1/16:ℝ) 3
  spatial : ∀ z∈Icc 0 (U.δ/r),
    let I := Icc 0 (U.δ/r)
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt j.Y (j.p z) I z ∧
    HasDerivWithinAt j.p (j.b z) I z ∧
    HasDerivWithinAt j.b (j.c z) I z ∧
    HasDerivWithinAt j.c (j.d z) I z
  mixed : ∀ z∈Icc 0 (U.δ/r),
    let I := Icc 0 (U.δ/r)
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt j.Q (j.Q₁ z) I z ∧
    HasDerivWithinAt j.Q₁ (j.Q₂ z) I z ∧
    HasDerivWithinAt j.Q₂ (j.Q₃ z) I z
  identities : ∀ z∈Icc 0 (U.δ/r),
    let j := innerComparatorColumns U f w r L
    j.a z*j.p z=z-outward w*r*L ∧
    j.a z*j.b z+(2*z-j.p z)*j.p z=1 ∧
    j.a z*j.c z+(2-j.b z)*j.p z+2*(2*z-j.p z)*j.b z=0 ∧
    j.a z*j.Q₁ z=j.p z*j.Q z-outward w*r ∧
    j.a z*j.Q₂ z=j.b z*j.Q z+(2*j.p z-2*z)*j.Q₁ z

set_option maxHeartbeats 4000000 in
theorem actual_inner_comparator_derivatives {U : Uniform} {f : Selection} {w : Wing}
    {r L : ℝ} (valid : U.valid) (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r) :
    ActualInnerComparatorDerivatives U f w r L := by
  let j := innerComparatorColumns U f w r L
  let I := Icc 0 (U.δ/r)
  let ell := outward w*r*L
  let s := outward w*r
  have mem (z : ℝ) (hz : z∈I) : r*z∈Icc 0 U.δ :=
    ⟨mul_nonneg rp.le hz.1, by
      have h := (le_div_iff₀ rp).mp hz.2
      linarith only [h]⟩
  have aeq (z : ℝ) : j.a z=comparatorFast f w r (r*z,L) := by
    unfold j innerComparatorColumns comparatorFast
    dsimp only
    field_simp [rp.ne']
  have an (z : ℝ) (hz : z∈I) : j.a z∈Icc (1/16:ℝ) 3 :=
    (aeq z) ▸ geom.fast (r*z,L) ⟨mem z hz,hl⟩
  have ap (z : ℝ) (hz : z∈I) : 0<j.a z := (by norm_num : (0:ℝ)<1/16).trans_le (an z hz).1
  have peq (z : ℝ) (hz : z∈I) : j.p z=comparatorFlowSlope f w r (r*z,L)/r := by
    change (z-outward w*r*L)/j.a z=_
    rw [aeq,comparatorFlowSlope]
    dsimp only
    field_simp [rp.ne',show comparatorFast f w r (r*z,L)≠0 from (aeq z) ▸ (ap z hz).ne']
  have pLaw (z : ℝ) (hz : z∈I) : j.a z*j.p z=z-ell := by
    change j.a z*((z-ell)/j.a z)=_
    field_simp [(ap z hz).ne']
  have bLaw (z : ℝ) (hz : z∈I) : j.a z*j.b z+(2*z-j.p z)*j.p z=1 := by
    change j.a z*((1-(2*z-j.p z)*j.p z)/j.a z)+(2*z-j.p z)*j.p z=1
    field_simp [(ap z hz).ne']; ring
  have cLaw (z : ℝ) (hz : z∈I) : j.a z*j.c z+(2-j.b z)*j.p z+2*(2*z-j.p z)*j.b z=0 := by
    change j.a z*((-(2-j.b z)*j.p z-2*(2*z-j.p z)*j.b z)/j.a z)+_+_=0
    field_simp [(ap z hz).ne']; ring
  have qLaw (z : ℝ) (hz : z∈I) : j.a z*j.Q₁ z=j.p z*j.Q z-s := by
    change j.a z*((j.p z*j.Q z-s)/j.a z)=_
    field_simp [(ap z hz).ne']
  have q2Law (z : ℝ) (hz : z∈I) : j.a z*j.Q₂ z=j.b z*j.Q z+(2*j.p z-2*z)*j.Q₁ z := by
    change j.a z*((j.b z*j.Q z+(2*j.p z-2*z)*j.Q₁ z)/j.a z)=_
    field_simp [(ap z hz).ne']
  have yd (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.Y (j.p z) I z := by
    have line : HasDerivWithinAt (fun t : ℝ=>r*t) r I z := by
      simpa using ((hasDerivAt_id' z).const_mul r).hasDerivWithinAt
    have h := ((geom.spatial (r*z,L) ⟨mem z hz,hl⟩).comp z line (fun u hu=>mem u hu)).div_const (r^2)
    rw [peq z hz]
    convert h using 1
    · rfl
    · field_simp [rp.ne']
  have ad (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.a (2*z-j.p z) I z := by
    convert ((hasDerivAt_id' z).pow 2).hasDerivWithinAt.sub (yd z hz) using 1
    · rfl
    · norm_num
  have pd (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.p (j.b z) I z := by
    have h := (((hasDerivAt_id' z).sub_const ell).hasDerivWithinAt.div (ad z hz) (ap z hz).ne')
    convert h using 1
    · rfl
    change (1-(2*z-j.p z)*j.p z)/j.a z=_
    rw [show z-ell=j.a z*j.p z from (pLaw z hz).symm]
    field_simp [(ap z hz).ne']
  have sd (z : ℝ) (hz : z∈I) : HasDerivWithinAt (fun u=>2*u-j.p u) (2-j.b z) I z := by
    convert (((hasDerivAt_id' z).const_mul 2).hasDerivWithinAt.sub (pd z hz)) using 1; ring
  have bd (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.b (j.c z) I z := by
    have h := (((sd z hz).mul (pd z hz)).const_sub 1).div (ad z hz) (ap z hz).ne'
    convert h using 1
    · rfl
    change (-(2-j.b z)*j.p z-2*(2*z-j.p z)*j.b z)/j.a z=_
    simp only [Pi.mul_apply] 
    have eq := bLaw z hz
    have e : 1-(2*z-j.p z)*j.p z=j.a z*j.b z := by linarith only [eq]
    rw [e]
    field_simp [(ap z hz).ne']; ring
  have cd (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.c (j.d z) I z := by
    have numer := (((bd z hz).const_sub 2).mul (pd z hz)).neg.sub
      (((sd z hz).mul (bd z hz)).const_mul 2)
    have h := numer.div (ad z hz) (ap z hz).ne'
    convert h using 1
    · funext u
      change (-(2-j.b u)*j.p u-2*(2*u-j.p u)*j.b u)/j.a u=(-( (2-j.b u)*j.p u)-2*((2*u-j.p u)*j.b u))/j.a u
      ring
    change (j.c z*j.p z-3*(2-j.b z)*j.b z-3*(2*z-j.p z)*j.c z)/j.a z=_
    simp only [Pi.mul_apply,Pi.neg_apply,Pi.sub_apply]
    have eq := cLaw z hz
    have e : -((2-j.b z)*j.p z)-2*((2*z-j.p z)*j.b z)=j.a z*j.c z := by linarith only [eq]
    rw [e]
    field_simp [(ap z hz).ne']; ring
  have qd (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.Q (j.Q₁ z) I z := by
    have line : HasDerivWithinAt (fun t : ℝ=>r*t) r I z := by
      simpa using ((hasDerivAt_id' z).const_mul r).hasDerivWithinAt
    have e := ((actual_comparator_detuning_spatial valid geom (mem z hz) hl).comp z line (fun u hu=>mem u hu)).div_const (r^2)
    convert e using 1
    · rfl
    change (j.p z*j.Q z-s)/j.a z = comparatorSlopeL U f w r (r*z,L)*r/r^2
    rw [peq z hz,aeq]
    unfold comparatorSlopeL
    change (comparatorFlowSlope f w r (r*z,L)/r*(comparatorFlowDetuning U f w (r*z,L)/r^2)-s)/
      comparatorFast f w r (r*z,L)=_
    unfold comparatorFlowSlope s
    dsimp only
    field_simp [rp.ne',show comparatorFast f w r (r*z,L)≠0 from (aeq z) ▸ (ap z hz).ne']; ring
  have q1d (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.Q₁ (j.Q₂ z) I z := by
    have h := (((pd z hz).mul (qd z hz)).sub_const s).div (ad z hz) (ap z hz).ne'
    convert h using 1
    · rfl
    change (j.b z*j.Q z+(2*j.p z-2*z)*j.Q₁ z)/j.a z=_
    simp only [Pi.mul_apply]
    rw [show j.p z*j.Q z-s=j.a z*j.Q₁ z from (qLaw z hz).symm]
    field_simp [(ap z hz).ne']; ring
  have q2d (z : ℝ) (hz : z∈I) : HasDerivWithinAt j.Q₂ (j.Q₃ z) I z := by
    have m := ((pd z hz).const_mul 2).sub (((hasDerivAt_id' z).const_mul 2).hasDerivWithinAt)
    have h := (((bd z hz).mul (qd z hz)).add (m.mul (q1d z hz))).div (ad z hz) (ap z hz).ne'
    convert h using 1
    · rfl
    change (j.c z*j.Q z+(3*j.b z-2)*j.Q₁ z+(3*j.p z-4*z)*j.Q₂ z)/j.a z=_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    rw [show j.b z*j.Q z+(2*j.p z-2*z)*j.Q₁ z=j.a z*j.Q₂ z from (q2Law z hz).symm]
    field_simp [(ap z hz).ne']; ring
  exact ⟨fun z hz=>⟨aeq z,peq z hz,an z hz⟩,
    fun z hz=>⟨yd z hz,pd z hz,bd z hz,cd z hz⟩,
    fun z hz=>⟨qd z hz,q1d z hz,q2d z hz⟩,
    fun z hz=>⟨pLaw z hz,bLaw z hz,cLaw z hz,qLaw z hz,q2Law z hz⟩⟩

def mixedFlowColumnBudget (U : Uniform) (Kflow : ℝ) : ℝ :=
  16*(1+detuningWidth U)+Kflow+4

private theorem abs_div_sixteenth {a u K : ℝ} (lo : 1/16≤a) (bound : |u|≤K) :
    |u/a|≤16*K := by
  have ap : 0<a := (by norm_num : (0:ℝ)<1/16).trans_le lo
  rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
  nlinarith only [bound,mul_le_mul_of_nonneg_right lo (show 0≤16*K by linarith only [bound,abs_nonneg u])]

set_option maxHeartbeats 4000000 in
/-- Uniform polynomial control of the spatial and mixed columns. In
particular every one of the first three spatial derivatives of the
divided detuning column retains one factor r. -/
theorem actual_inner_comparator_column_bounds {U : Uniform} {f : Selection} {w : Wing}
    {r L Kflow z : ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (hl : L∈Icc U.Llo U.Lhi) (hz : z∈Icc 0 (U.δ/r))
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) :
    let j := innerComparatorColumns U f w r L
    let B := mixedFlowColumnBudget U Kflow
    let W := B*(1+z)
    1≤B ∧ |j.p z|≤W ∧ |j.b z|≤32*W^2 ∧ |j.c z|≤1600*W^3 ∧ |j.d z|≤160000*W^4 ∧
    |j.Q z|≤B*r ∧ |j.Q₁ z|≤32*B*r*W ∧ |j.Q₂ z|≤1600*B*r*W^2 ∧ |j.Q₃ z|≤160000*B*r*W^3 := by
  let j := innerComparatorColumns U f w r L
  let B := mixedFlowColumnBudget U Kflow
  let W := B*(1+z)
  let ell := outward w*r*L
  let s := outward w*r
  have D := actual_inner_comparator_derivatives valid rp hl geom
  have ⟨ae,pe,ab⟩ := D.physical z hz
  have aLo := ab.1
  have width0 := detuningWidth_nonneg U
  have B1 : 1≤B := by unfold B mixedFlowColumnBudget; linarith only [width0,Kf0]
  have B0 := zero_le_one.trans B1
  have z0 := hz.1
  have R1 : 1≤1+z := by linarith only [z0]
  have W1 : 1≤W := by
    unfold W
    nlinarith only [mul_le_mul B1 R1 zero_le_one B0]
  have W0 := zero_le_one.trans W1
  have W2 : 1≤W^2 := one_le_pow₀ W1
  have sp : |s|=r := by unfold s; rw [abs_mul,outward_abs,one_mul,abs_of_pos rp]
  have eℓ : |ell|≤detuningWidth U := by
    unfold ell
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
    simpa only [one_mul] using mul_le_mul r1 (detuning_le_width hl) (abs_nonneg L) zero_le_one
  have num : |z-ell|≤(1+detuningWidth U)*(1+z) := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg z0]
    nlinarith only [eℓ,mul_nonneg width0 z0]
  have pb : |j.p z|≤16*((1+detuningWidth U)*(1+z)) :=
    abs_div_sixteenth aLo num
  have pB : |j.p z|≤W := by
    unfold W B mixedFlowColumnBudget
    nlinarith only [pb,mul_nonneg Kf0 (show 0≤1+z by positivity),z0]
  have aB : |2*z-j.p z|≤W := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤2*z)]
    unfold W B mixedFlowColumnBudget
    nlinarith only [pb,mul_nonneg Kf0 (show 0≤1+z by positivity),z0]
  have bb : |j.b z|≤32*W^2 := by
    have num : |1-(2*z-j.p z)*j.p z|≤2*W^2 := by
      refine (abs_sub ..).trans ?_
      rw [abs_one,abs_mul]
      have e := mul_le_mul aB pB (abs_nonneg _) W0
      nlinarith only [e,W2]
    exact (abs_div_sixteenth aLo num).trans_eq (by ring)
  have a2 : |2-j.b z|≤34*W^2 := by
    refine (abs_sub ..).trans ?_
    norm_num
    linarith only [bb,W2]
  have cb : |j.c z|≤1600*W^3 := by
    have e1 : |-(2-j.b z)*j.p z|≤34*W^3 := by
      rw [abs_mul,abs_neg]
      exact (mul_le_mul a2 pB (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have e2 : |2*(2*z-j.p z)*j.b z|≤64*W^3 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith only [mul_le_mul aB bb (abs_nonneg _) W0]
    have num : |-(2-j.b z)*j.p z-2*(2*z-j.p z)*j.b z|≤98*W^3 :=
      ((abs_sub ..).trans (add_le_add e1 e2)).trans_eq (by ring)
    change |(-(2-j.b z)*j.p z-2*(2*z-j.p z)*j.b z)/j.a z|≤_
    exact (abs_div_sixteenth aLo num).trans (by nlinarith only [show 0≤W^3 by positivity])
  have db : |j.d z|≤160000*W^4 := by
    have e1 : |j.c z*j.p z|≤1600*W^4 := by
      rw [abs_mul]
      exact (mul_le_mul cb pB (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have e2 : |3*(2-j.b z)*j.b z|≤3264*W^4 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      nlinarith only [mul_le_mul a2 bb (abs_nonneg _) (by positivity : 0≤34*W^2)]
    have e3 : |3*(2*z-j.p z)*j.c z|≤4800*W^4 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      nlinarith only [mul_le_mul aB cb (abs_nonneg _) W0]
    have num : |j.c z*j.p z-3*(2-j.b z)*j.b z-3*(2*z-j.p z)*j.c z|≤9664*W^4 :=
      ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add e1 e2)) e3)).trans_eq (by ring)
    change |(j.c z*j.p z-3*(2-j.b z)*j.b z-3*(2*z-j.p z)*j.c z)/j.a z|≤_
    exact (abs_div_sixteenth aLo num).trans (by nlinarith only [show 0≤W^4 by positivity])
  have qB : |j.Q z|≤B*r := by
    change |comparatorFlowDetuning U f w (r*z,L)/r^2|≤_
    rw [abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)]
    have mem : (r*z,L)∈comparatorRectangle U :=
      ⟨⟨mul_nonneg rp.le z0,by have e := (le_div_iff₀ rp).mp hz.2; linarith only [e]⟩,hl⟩
    have b := param _ mem
    have kB : Kflow≤B := by unfold B mixedFlowColumnBudget; linarith only [width0]
    nlinarith only [b,mul_le_mul_of_nonneg_right kB (pow_nonneg rp.le 3)]
  have q1B : |j.Q₁ z|≤32*B*r*W := by
    have e : |j.p z*j.Q z-s|≤2*B*r*W := by
      refine (abs_sub ..).trans ?_
      rw [abs_mul,sp]
      have m := mul_le_mul pB qB (abs_nonneg _) W0
      have n := mul_le_mul B1 W1 zero_le_one B0
      nlinarith only [m,mul_le_mul_of_nonneg_right n rp.le]
    exact (abs_div_sixteenth aLo e).trans_eq (by ring)
  have da : |2*j.p z-2*z|≤2*W := by
    have e := abs_sub (j.p z) (2*z-j.p z)
    have eq : j.p z-(2*z-j.p z)=2*j.p z-2*z := by ring
    rw [eq] at e
    linarith only [e,pB,aB]
  have q2B : |j.Q₂ z|≤1600*B*r*W^2 := by
    have e1 : |j.b z*j.Q z|≤32*B*r*W^2 := by
      rw [abs_mul]
      exact (mul_le_mul bb qB (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have e2 : |(2*j.p z-2*z)*j.Q₁ z|≤64*B*r*W^2 := by
      rw [abs_mul]
      exact (mul_le_mul da q1B (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have num := (abs_add_le (j.b z*j.Q z) ((2*j.p z-2*z)*j.Q₁ z)).trans (add_le_add e1 e2)
    change |(j.b z*j.Q z+(2*j.p z-2*z)*j.Q₁ z)/j.a z|≤_
    exact (abs_div_sixteenth aLo num).trans (by nlinarith only [show 0≤B*r*W^2 by positivity])
  have d3 : |3*j.p z-4*z|≤3*W := by
    have e := abs_sub (j.p z) (2*(2*z-j.p z))
    rw [show j.p z-2*(2*z-j.p z)=3*j.p z-4*z by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at e
    linarith only [e,pB,aB]
  have b3 : |3*j.b z-2|≤98*W^2 := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [bb,W2]
  have q3B : |j.Q₃ z|≤160000*B*r*W^3 := by
    have e1 : |j.c z*j.Q z|≤1600*B*r*W^3 := by
      rw [abs_mul]
      exact (mul_le_mul cb qB (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have e2 : |(3*j.b z-2)*j.Q₁ z|≤3136*B*r*W^3 := by
      rw [abs_mul]
      exact (mul_le_mul b3 q1B (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have e3 : |(3*j.p z-4*z)*j.Q₂ z|≤4800*B*r*W^3 := by
      rw [abs_mul]
      exact (mul_le_mul d3 q2B (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have num := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add e1 e2)) e3)
    change |(j.c z*j.Q z+(3*j.b z-2)*j.Q₁ z+(3*j.p z-4*z)*j.Q₂ z)/j.a z|≤_
    exact (abs_div_sixteenth aLo num).trans (by nlinarith only [show 0≤B*r*W^3 by positivity])
  exact ⟨B1,pB,bb,cb,db,qB,q1B,q2B,q3B⟩

/-- Closed-segment Taylor estimate using only the stated derivative
chain, so the lower endpoint may be the actual center face. -/
private theorem closed_second_taylor {f f₁ f₂ f₃ : ℝ→ℝ} {x y B : ℝ}
    (hy : y≤x) (B0 : 0≤B)
    (d₁ : ∀ u∈Icc y x, HasDerivWithinAt f (f₁ u) (Icc y x) u)
    (d₂ : ∀ u∈Icc y x, HasDerivWithinAt f₁ (f₂ u) (Icc y x) u)
    (d₃ : ∀ u∈Icc y x, HasDerivWithinAt f₂ (f₃ u) (Icc y x) u)
    (bound : ∀ u∈Icc y x, |f₃ u|≤B) :
    |f y-f x-f₁ x*(y-x)-f₂ x*(y-x)^2/2|≤B*|y-x|^3 := by
  let I := Icc y x
  let Δ := x-y
  have Δ0 : 0≤Δ := sub_nonneg.mpr hy
  have hx : x∈I := ⟨hy,le_rfl⟩
  have hy' : y∈I := ⟨le_rfl,hy⟩
  have dis (u : ℝ) (hu : u∈I) : |u-x|≤Δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
    unfold Δ
    linarith only [hu.1]
  have v₂ (u : ℝ) (hu : u∈I) : |f₂ u-f₂ x|≤B*Δ := by
    have h := (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le d₃
      (fun u hu=>by simpa only [Real.norm_eq_abs] using bound u hu) hx hu
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (dis u hu) B0)
  let g := fun u=>f₁ u-f₁ x-f₂ x*(u-x)
  have dg (u : ℝ) (hu : u∈I) : HasDerivWithinAt g (f₂ u-f₂ x) I u := by
    convert ((d₂ u hu).sub_const (f₁ x)).sub (((hasDerivAt_id' u).sub_const x).const_mul (f₂ x)).hasDerivWithinAt using 1; ring
  have gx : g x=0 := by unfold g; ring
  have gb (u : ℝ) (hu : u∈I) : |g u|≤B*Δ^2 := by
    have e := (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le dg
      (fun v hv=>by simpa only [Real.norm_eq_abs] using v₂ v hv) hx hu
    rw [Real.norm_eq_abs,Real.norm_eq_abs,gx,sub_zero] at e
    exact e.trans ((mul_le_mul_of_nonneg_left (dis u hu) (mul_nonneg B0 Δ0)).trans_eq (by ring))
  let G := fun u=>f u-f x-f₁ x*(u-x)-f₂ x*(u-x)^2/2
  have dG (u : ℝ) (hu : u∈I) : HasDerivWithinAt G (g u) I u := by
    have lin := ((hasDerivAt_id' u).sub_const x)
    have e := ((d₁ u hu).sub_const (f x)).sub (lin.const_mul (f₁ x)).hasDerivWithinAt
    have q := (((lin.pow 2).const_mul (f₂ x)).div_const 2).hasDerivWithinAt (s:=I)
    convert e.sub q using 1; unfold g; norm_num; ring
  have Gx : G x=0 := by unfold G; ring
  have e := (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le dG
    (fun u hu=>by simpa only [Real.norm_eq_abs] using gb u hu) hx hy'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Gx,sub_zero] at e
  change |G y|≤B*|y-x|^3
  rw [abs_of_nonpos (sub_nonpos.mpr hy)]
  have eq : |y-x|=Δ := by unfold Δ; rw [abs_of_nonpos (sub_nonpos.mpr hy)]; ring
  rw [eq] at e
  exact e.trans_eq (by unfold Δ; ring)

/-- The two Taylor remainders needed for the differentiated aligned
residual: the spatial tangent and the actual fixed-abscissa detuning
column. The latter has the crucial factor r uniformly in h and r. -/
theorem actual_inner_comparator_mixed_taylor {U : Uniform} {f : Selection} {w : Wing}
    {r L Kflow x y : ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (hl : L∈Icc U.Llo U.Lhi) (hx : x∈Icc 0 (U.δ/r)) (hy : y∈Icc 0 x)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) :
    let j := innerComparatorColumns U f w r L
    let B := mixedFlowColumnBudget U Kflow
    let W := B*(1+x)
    |j.p y-j.p x-j.b x*(y-x)-j.c x*(y-x)^2/2|≤160000*W^4*|y-x|^3 ∧
    |j.Q y-j.Q x-j.Q₁ x*(y-x)-j.Q₂ x*(y-x)^2/2|≤160000*B*r*W^3*|y-x|^3 := by
  let j := innerComparatorColumns U f w r L
  let B := mixedFlowColumnBudget U Kflow
  let W := B*(1+x)
  have D := actual_inner_comparator_derivatives valid rp hl geom
  have sub : Icc y x⊆Icc 0 (U.δ/r) := Icc_subset_Icc hy.1 hx.2
  have B1 : 1≤B := by unfold B mixedFlowColumnBudget; have := detuningWidth_nonneg U; linarith
  have B0 := zero_le_one.trans B1
  have W0 : 0≤W := by unfold W; have := hx.1; positivity
  have wb (u : ℝ) (hu : u∈Icc y x) : 0≤B*(1+u) ∧ B*(1+u)≤W := by
    have u0 := hy.1.trans hu.1
    exact ⟨by positivity,mul_le_mul_of_nonneg_left (by linarith only [hu.2]) B0⟩
  have bd (u : ℝ) (hu : u∈Icc y x) : |j.d u|≤160000*W^4 := by
    have e := (actual_inner_comparator_column_bounds valid rp r1 Kf0 hl (sub hu) geom param).2.2.2.2.1
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wb u hu).1 (wb u hu).2 4) (by norm_num))
  have bq (u : ℝ) (hu : u∈Icc y x) : |j.Q₃ u|≤160000*B*r*W^3 := by
    have e := (actual_inner_comparator_column_bounds valid rp r1 Kf0 hl (sub hu) geom param).2.2.2.2.2.2.2.2
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wb u hu).1 (wb u hu).2 3) (by positivity))
  exact ⟨closed_second_taylor hy.2 (by positivity)
    (fun u hu=>(D.spatial u (sub hu)).2.1.mono sub)
    (fun u hu=>(D.spatial u (sub hu)).2.2.1.mono sub)
    (fun u hu=>(D.spatial u (sub hu)).2.2.2.mono sub) bd,
    closed_second_taylor hy.2 (by positivity)
    (fun u hu=>(D.mixed u (sub hu)).1.mono sub)
    (fun u hu=>(D.mixed u (sub hu)).2.1.mono sub)
    (fun u hu=>(D.mixed u (sub hu)).2.2.mono sub) bq⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

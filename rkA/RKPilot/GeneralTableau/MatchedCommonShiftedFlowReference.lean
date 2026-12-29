module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeDetuning
public import RKPilot.GeneralTableau.FlowResponseLocalization
public import RKPilot.GeneralTableau.FlowGaussianMoments
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns
import all RKPilot.GeneralTableau.MatchedCollarDefect
import all RKPilot.GeneralTableau.IndependentWingGeometry

/-! R27: the parameter column of the actual admitted real-flow
comparison graph. The finite difference in detuning satisfies the
canonical graph ODE, with a genuine terminal datum in the original
overlap. No flow selection from a different construction is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit IndependentWings
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def comparatorRectangle (U : Uniform) : Set Plane :=
  Icc 0 U.δ ×ˢ Icc U.Llo U.Lhi

/-- Physical ordinate of the already selected continuous bridge,
in outward physical abscissa and detuning. -/
def orientedFlowHeight (f : Selection) (w : Wing) (p : Plane) : ℝ :=
  f.u w (outward w*p.1) p.2

def comparatorFast (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  (p.1^2-orientedFlowHeight f w p)/r^2

def comparatorFlowSlope (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  (p.1-outward w*r^2*p.2)/comparatorFast f w r p

def comparatorFlowDetuning (U : Uniform) (f : Selection) (w : Wing) (p : Plane) : ℝ :=
  derivWithin (fun l=>orientedFlowHeight f w (p.1,l)) (Icc U.Llo U.Lhi) p.2

structure ActualFlowComparatorGeometry (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) : Prop where
  continuous : ContinuousOn (orientedFlowHeight f w) (comparatorRectangle U)
  fast : ∀ p∈comparatorRectangle U, comparatorFast f w r p∈Icc (1/16:ℝ) 3
  spatial : ∀ p∈comparatorRectangle U,
    HasDerivWithinAt (fun u=>orientedFlowHeight f w (u,p.2)) (comparatorFlowSlope f w r p) (Icc 0 U.δ) p.1
  detuning : ∀ p∈comparatorRectangle U,
    HasDerivWithinAt (fun l=>orientedFlowHeight f w (p.1,l)) (comparatorFlowDetuning U f w p) (Icc U.Llo U.Lhi) p.2
  detuningCont : ContinuousOn (comparatorFlowDetuning U f w) (comparatorRectangle U)

theorem comparator_flow_spatial_mem {U : Uniform} {u : ℝ} (w : Wing) (hu : u∈Icc 0 U.δ) :
    outward w*u∈bridge U.δ w := by
  cases w <;> simp only [outward,bridge,neg_one_mul,one_mul,mem_Icc] at * <;> constructor <;> linarith only [hu.1,hu.2]

theorem comparator_bridge_unique {U : Uniform} (valid : U.valid) (w : Wing) : UniqueDiffOn ℝ (bridge U.δ w) := by
  cases w <;> unfold bridge <;> apply uniqueDiffOn_Icc <;> linarith only [valid.1]

set_option maxHeartbeats 1500000 in
/-- Read the true tangency and both slice derivatives of the actual
flowOK bridge, including the two spatial and detuning faces.
The positive fast divisor comes from the frozen drift admission. -/
theorem actual_flow_comparator_geometry {ρ : Radii} {U : Uniform} {f : Selection} {w : Wing}
    {φ : ℝ→ℝ} {r : ℝ}
    (valid : U.valid) (rp : 0<r) (lo : U.driftLo=1/16) (hi : U.driftHi=3)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2) (ad : flowOK U φ (canonicalDatum ρ) r f) :
    ActualFlowComparatorGeometry U f w r := by
  let I := Icc 0 U.δ
  let J := Icc U.Llo U.Lhi
  let K := bridge U.δ w
  let Y := orientedFlowHeight f w
  let A := comparatorFast f w r
  let x := fun p : Plane=>(outward w*p.1,p.2)
  have map : MapsTo x (comparatorRectangle U) (K×ˢ J) :=
    fun p hp=>⟨comparator_flow_spatial_mem w hp.1,hp.2⟩
  have xc : Continuous x := by unfold x; fun_prop
  have νp := sq_pos_of_pos rp
  have sq (u : ℝ) : (outward w*u)^2=u^2 := by cases w <;> simp [outward]
  have hj := (ad.1 w).2.2.2
  have cc : ContinuousOn Y (comparatorRectangle U) := by
    have e := (hj 0 (by decide) 0 (by decide)).1
    change ContinuousOn (fun p : Plane=>f.u w (outward w*p.1) p.2) (comparatorRectangle U)
    simpa [mixed,x,Function.comp_def,Function.uncurry] using e.comp xc.continuousOn map
  have fast (p : Plane) (hp : p∈comparatorRectangle U) : A p∈Icc (1/16:ℝ) 3 := by
    have hx := (map hp).1
    have e := (ad.2 w (x p).1 (Or.inr hx) p.2 hp.2).2
    rw [paste_on_bridge ad.1 w hx hp.2,canonical_parts,lo,hi] at e
    change (1/16)*r^2≤(outward w*p.1)^2-Y p ∧ (outward w*p.1)^2-Y p≤3*r^2 at e
    rw [sq] at e
    exact ⟨(le_div_iff₀ νp).mpr e.1,(div_le_iff₀ νp).mpr e.2⟩
  have φreg : ContDiffOn ℝ (4:ℕ∞ω) φ (collar U.δ w) := by
    have e : ContDiff ℝ (4:ℕ∞ω) (fun x : ℝ=>x^2) := by fun_prop
    apply e.contDiffOn.congr
    intro x hx
    exact curve x ((collar_coordinate_bound valid w hx).trans (by linarith only [valid.1]))
  have sp (p : Plane) (hp : p∈comparatorRectangle U) :
      HasDerivWithinAt (fun u=>Y (u,p.2)) (comparatorFlowSlope f w r p) I p.1 := by
    let xp := outward w*p.1
    have hx : xp∈K := (map hp).1
    let slope := derivWithin (f.paste U.δ w · p.2) (collar U.δ w∪K) xp
    have pr := contDiffOn_paste_of_admittedGraphs (w:=w) valid ad.1 φreg hp.2
    have pd : HasDerivWithinAt (f.paste U.δ w · p.2) slope (collar U.δ w∪K) xp :=
      ((pr.differentiableOn (by decide)) xp (Or.inr hx)).hasDerivWithinAt
    have fd : HasDerivWithinAt (f.u w · p.2) slope K xp := by
      apply (pd.mono subset_union_right).congr
      · intro z hz; exact (paste_on_bridge ad.1 w hz hp.2).symm
      · exact (paste_on_bridge ad.1 w hx hp.2).symm
    have line : HasDerivWithinAt (fun u : ℝ=>outward w*u) (outward w) I p.1 := by
      simpa using ((hasDerivAt_id' p.1).const_mul (outward w)).hasDerivWithinAt
    have der := fd.comp p.1 line (fun u hu=>comparator_flow_spatial_mem w hu)
    have tan := (ad.2 w xp (Or.inr hx) p.2 hp.2).1
    rw [paste_on_bridge ad.1 w hx hp.2,canonical_parts] at tan
    change r^2*(xp-r^2*p.2)=slope*(xp^2-Y p) at tan
    rw [show xp^2=p.1^2 from sq p.1] at tan
    have eqA : p.1^2-Y p=r^2*A p := by unfold A comparatorFast Y; field_simp [rp.ne']
    rw [eqA] at tan
    have rel : xp-r^2*p.2=slope*A p := by nlinarith only [tan,mul_pos νp (show (1:ℝ)>0 by norm_num)]
    have sg : outward w*outward w=1 := by cases w <;> norm_num [outward]
    have eq : slope*outward w=comparatorFlowSlope f w r p := by
      unfold comparatorFlowSlope
      apply (eq_div_iff (show A p≠0 from ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (fast p hp).1))).mpr
      change slope*outward w*A p=p.1-outward w*r^2*p.2
      calc
        _=outward w*(slope*A p) := by ring
        _=outward w*(xp-r^2*p.2) := by rw [rel]
        _=_ := by dsimp [xp]; rw [mul_sub,←mul_assoc,sg,one_mul]; ring
    exact eq ▸ der
  refine ⟨cc,fast,sp,?_,?_⟩
  · intro p hp
    exact (((hj 0 (by decide) 0 (by decide)).2 (x p).1 (map hp).1 p.2 hp.2).2.2 rfl (by decide)).hasDerivWithinAt
  · have e := (hj 0 (by decide) 1 (by decide)).1
    change ContinuousOn (fun p : Plane=>derivWithin (f.u w (outward w*p.1)) J p.2) (comparatorRectangle U)
    simpa [mixed,Function.iterate_one,dL,x,Function.comp_def,
      Function.uncurry] using e.comp xc.continuousOn map

/-- A positive Gaussian mass, independent of the terminal position. -/
def comparatorGaussianMass : ℝ :=
  ∫ s in Ioi (0:ℝ), Real.exp (-s^2/144)

theorem comparatorGaussianMass_nonneg : 0≤comparatorGaussianMass :=
  integral_nonneg fun _=>Real.exp_nonneg _

theorem comparator_gaussian_mass_bound {t : ℝ} (t0 : 0≤t) :
    (∫ s in 0..t, Real.exp (-s^2/144))≤comparatorGaussianMass := by
  have g : IntegrableOn (fun s : ℝ=>Real.exp (-s^2/144)) (Ioi 0) := by
    convert (integrable_exp_neg_mul_sq (by norm_num : 0<(1:ℝ)/144)).integrableOn (s:=Ioi 0) using 1
    funext s; congr 1; ring
  rw [intervalIntegral.integral_of_le t0]
  exact setIntegral_mono_set g (Eventually.of_forall fun _=>Real.exp_nonneg _)
    (Eventually.of_forall fun s hs=>hs.1)

/-- The continuous finite response on any *translated* inward
interval. Uniformity is from the actual positive normal rate
at large distance and the integrable Gaussian, not a terminal
tail dropped without its input datum. -/
theorem translated_comparator_response {a b y : ℝ→ℝ} {t r δ C M F : ℝ}
    (rp : 0<r) (Cp : 0≤C) (_Mp : 0≤M) (Fp : 0≤F)
    (t0 : 0≤t) (cap : t≤δ/r)
    (ac : ContinuousOn a (Icc 0 t)) (bc : ContinuousOn b (Icc 0 t))
    (yc : ContinuousOn y (Icc 0 t))
    (var : ∀ s∈Icc 0 t, HasDerivWithinAt y (a s*y s+b s) (Icc 0 t) s)
    (low : ∀ s∈Icc 0 t, s/72-C*r≤a s)
    (force : ∀ s∈Icc 0 t, |b s|≤F) (seed : |y t|≤M) :
    |y 0|≤Real.exp (C*δ)*(M+comparatorGaussianMass*F) := by
  let k := responseKernel a
  let E := Real.exp (C*δ)
  have key (s : ℝ) (hs : s∈Icc 0 t) : k s≤E*Real.exp (-s^2/144) := by
    have d := gaussian_integrated_rate (δ:=2*δ) rp Cp hs.1 (by
      have e := hs.2.trans cap; convert e using 1; ring) (ac.mono (Icc_subset_Icc le_rfl hs.2))
      (fun z hz=>low z ⟨hz.1,hz.2.trans hs.2⟩)
    exact d.trans_eq (by unfold E; congr 1; congr 1; ring)
  have rel := inward_response t0 ac bc yc var (show t∈Icc 0 t from ⟨t0,le_rfl⟩)
  have kt : k t≤E := (key t ⟨t0,le_rfl⟩).trans (by
    have e : Real.exp (-t^2/144)≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg t])
    simpa using mul_le_mul_of_nonneg_left e (Real.exp_nonneg _))
  have aint : IntegrableOn a (uIcc 0 t) := by rw [uIcc_of_le t0]; exact ac.integrableOn_compact isCompact_Icc
  have kc : ContinuousOn k (Icc 0 t) := by
    have e := intervalIntegral.continuousOn_primitive_interval aint
    rw [uIcc_of_le t0] at e
    exact Real.continuous_exp.comp_continuousOn e.neg
  have cint : IntervalIntegrable (fun s=>|k s*b s|) volume 0 t :=
    (show ContinuousOn (fun s=>|k s*b s|) (uIcc 0 t) by rw [uIcc_of_le t0]; exact (kc.mul bc).abs).intervalIntegrable
  have gcont : Continuous (fun s : ℝ=>E*F*Real.exp (-s^2/144)) := by fun_prop
  have bd (s : ℝ) (hs : s∈Icc 0 t) : |k s*b s|≤E*F*Real.exp (-s^2/144) := by
    rw [abs_mul,abs_of_nonneg (responseKernel_positive a s).le]
    exact (mul_le_mul (key s hs) (force s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ib := intervalIntegral.integral_mono_on t0 cint (gcont.intervalIntegrable ..) bd
  rw [intervalIntegral.integral_const_mul] at ib
  have mass := comparator_gaussian_mass_bound t0
  have int : |∫ s in 0..t, k s*b s|≤E*F*comparatorGaussianMass :=
    (intervalIntegral.abs_integral_le_integral_abs t0).trans (ib.trans
      (mul_le_mul_of_nonneg_left mass (by positivity)))
  rw [rel]
  have tri := abs_sub (k t*y t) (∫ s in 0..t, k s*b s)
  rw [abs_mul,abs_of_pos (responseKernel_positive a t)] at tri
  have term := mul_le_mul kt seed (abs_nonneg _) (Real.exp_nonneg _)
  exact tri.trans (by unfold E at *; nlinarith only [term,int])

/-- The collar seed is taken at the original overlap endpoint δ,
where the actual f.m and f.u agree. This includes both L faces. -/
theorem comparator_terminal_detuning {ρ : Radii} {F : Family} {U U' : Uniform} {w : Wing}
    {φ : ℝ→ℝ} {r d B m : ℝ} {old : TransitionCompletion U} {Sf : Plane→ℝ}
    {f : Selection}
    (valid : U.valid) (rp : 0<r) (B0 : 0≤B) (mp : 0<m) (sameδ : U'.δ=U.δ)
    (sameL : U'.Llo=U.Llo ∧ U'.Lhi=U.Lhi)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B old Sf)
    (buf : CompletionBuffer U w m) (ad : flowOK U' φ (canonicalDatum ρ) r f)
    (read : f.m w=(fun x L=>φ x+r^2*Sf (x,L))) :
    ∀ l∈Icc U'.Llo U'.Lhi, ∀ k∈Icc U'.Llo U'.Lhi,
      |orientedFlowHeight f w (U'.δ,l)-orientedFlowHeight f w (U'.δ,k)|≤
        bridgeReferenceDetuningBudget U.δ old.strip B*r^4*|l-k| := by
  let x := outward w*U.δ
  let I := Icc U.Llo U.Lhi
  have hx : x∈collar U.δ w := by
    cases w <;> simp only [x,collar,outward,neg_one_mul,one_mul,mem_Icc] <;>
      constructor <;> linarith only [valid.1]
  have xb : x∈bridge U'.δ w := by rw [sameδ]; exact comparator_flow_spatial_mem w ⟨valid.1.le,le_rfl⟩
  have xc : x∈collar U'.δ w := by rw [sameδ]; exact hx
  have d (l : ℝ) (hl : l∈I) : HasDerivWithinAt (fun l=>Sf (x,l)) (axisPartial (0,1) Sf (x,l)) I l :=
    ((ref.joint.1.differentiable (by decide) (x,l)).hasFDerivAt.comp_hasDerivAt l
      ((hasDerivAt_const l x).prodMk (hasDerivAt_id' l))).hasDerivWithinAt
  have b (l : ℝ) (hl : l∈I) :=
    canonical_reference_launch_detuning valid rp B0 mp curve ref buf (show (x,l)∈collar U.δ w×ˢ I from ⟨hx,hl⟩)
  intro l hl k hk
  have hl' : l∈I := by rwa [sameL.1,sameL.2] at hl
  have hk' : k∈I := by rwa [sameL.1,sameL.2] at hk
  have lip := (convex_Icc U.Llo U.Lhi).norm_image_sub_le_of_norm_hasDerivWithin_le
    d (fun t ht=>by simpa [Real.norm_eq_abs] using b t ht) hk' hl'
  have eq (t : ℝ) (ht : t∈Icc U'.Llo U'.Lhi) :
      orientedFlowHeight f w (U'.δ,t)=φ x+r^2*Sf (x,t) := by
    unfold orientedFlowHeight
    rw [sameδ,←(ad.1 w).1 x ⟨xc,xb⟩ t ht,read]
  rw [eq l hl,eq k hk,show φ x+r^2*Sf (x,l)-(φ x+r^2*Sf (x,k))=
    r^2*(Sf (x,l)-Sf (x,k)) by ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at lip
  change _≤bridgeReferenceDetuningBudget U.δ old.strip B*r^4*|l-k|
  exact (mul_le_mul_of_nonneg_left lip (sq_nonneg r)).trans_eq (by ring)

def comparatorDetuningBudget (U : Uniform) (K : ℝ) :=
  Real.exp (256*detuningWidth U*U.δ)*(K+16*comparatorGaussianMass)

set_option maxHeartbeats 2500000 in
/-- Finite detuning secants of the very same admitted flow. The
comparison of two parameters is made at the same physical x.
Rescaling the exact difference equation gives a uniform
O(r³) physical parameter column on the whole retained bridge. -/
theorem actual_flow_detuning_secant {U : Uniform} {f : Selection} {w : Wing} {r K : ℝ}
    (_valid : U.valid) (rp : 0<r) (r1 : r≤1) (K0 : 0≤K)
    (geom : ActualFlowComparatorGeometry U f w r)
    (seed : ∀ l∈Icc U.Llo U.Lhi, ∀ k∈Icc U.Llo U.Lhi,
      |orientedFlowHeight f w (U.δ,l)-orientedFlowHeight f w (U.δ,k)|≤K*r^4*|l-k|) :
    ∀ u∈Icc 0 U.δ, ∀ l∈Icc U.Llo U.Lhi, ∀ k∈Icc U.Llo U.Lhi,
      |orientedFlowHeight f w (u,l)-orientedFlowHeight f w (u,k)|≤
        comparatorDetuningBudget U K*r^3*|l-k| := by
  intro u hu l hl k hk
  let Y := orientedFlowHeight f w
  let A := comparatorFast f w r
  let I := Icc 0 U.δ
  let J := Icc U.Llo U.Lhi
  let W := detuningWidth U
  let t := (U.δ-u)/r
  let x := fun s : ℝ=>u+r*s
  let y := fun s=>Y (x s,l)-Y (x s,k)
  let a := fun s=>(x s/r-outward w*r*k)/(A (x s,l)*A (x s,k))
  let b := fun s=> -(outward w*r^3*(l-k))/A (x s,l)
  have νp := sq_pos_of_pos rp
  have W0 := detuningWidth_nonneg U
  have t0 : 0≤t := div_nonneg (sub_nonneg.mpr hu.2) rp.le
  have cap : t≤U.δ/r := div_le_div_of_nonneg_right (by linarith only [hu.1]) rp.le
  have xt : x t=U.δ := by unfold x t; field_simp [rp.ne']; ring
  have mem (s : ℝ) (hs : s∈Icc 0 t) : x s∈I := by
    refine ⟨by unfold x; exact add_nonneg hu.1 (mul_nonneg rp.le hs.1),?_⟩
    have e := mul_le_mul_of_nonneg_left hs.2 rp.le
    unfold x at *
    linarith only [xt,e]
  have xreg : Continuous x := by unfold x; fun_prop
  have yl : ContinuousOn (fun s=>Y (x s,l)) (Icc 0 t) :=
    geom.continuous.comp (xreg.prodMk continuous_const).continuousOn (fun s hs=>⟨mem s hs,hl⟩)
  have yk : ContinuousOn (fun s=>Y (x s,k)) (Icc 0 t) :=
    geom.continuous.comp (xreg.prodMk continuous_const).continuousOn (fun s hs=>⟨mem s hs,hk⟩)
  have al (s : ℝ) (hs : s∈Icc 0 t) := geom.fast (x s,l) ⟨mem s hs,hl⟩
  have ak (s : ℝ) (hs : s∈Icc 0 t) := geom.fast (x s,k) ⟨mem s hs,hk⟩
  have apl (s : ℝ) (hs : s∈Icc 0 t) : 0<A (x s,l) := (by norm_num : (0:ℝ)<1/16).trans_le (al s hs).1
  have apk (s : ℝ) (hs : s∈Icc 0 t) : 0<A (x s,k) := (by norm_num : (0:ℝ)<1/16).trans_le (ak s hs).1
  have acl : ContinuousOn (fun s=>A (x s,l)) (Icc 0 t) := ((xreg.continuousOn.pow 2).sub yl).div_const _
  have ack : ContinuousOn (fun s=>A (x s,k)) (Icc 0 t) := ((xreg.continuousOn.pow 2).sub yk).div_const _
  have ac : ContinuousOn a (Icc 0 t) := ((xreg.continuousOn.div_const r).sub continuousOn_const).div
    (acl.mul ack) (fun s hs=>(mul_pos (apl s hs) (apk s hs)).ne')
  have bc : ContinuousOn b (Icc 0 t) := continuousOn_const.div acl (fun s hs=>(apl s hs).ne')
  have var (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivWithinAt y (a s*y s+b s) (Icc 0 t) s := by
    have dx : HasDerivWithinAt x r (Icc 0 t) s := by
      simpa [x] using (((hasDerivAt_id' s).const_mul r).const_add u).hasDerivWithinAt
    have pl := (geom.spatial (x s,l) ⟨mem s hs,hl⟩).comp s dx mem
    have pk := (geom.spatial (x s,k) ⟨mem s hs,hk⟩).comp s dx mem
    have eq : (comparatorFlowSlope f w r (x s,l))*r-
        (comparatorFlowSlope f w r (x s,k))*r=a s*y s+b s := by
      have iden : r^2*(A (x s,k)-A (x s,l))=y s := by
        unfold A comparatorFast y; field_simp [rp.ne']; ring
      unfold comparatorFlowSlope a b
      change (x s-outward w*r^2*l)/A (x s,l)*r-
        (x s-outward w*r^2*k)/A (x s,k)*r=_
      rw [←iden]
      field_simp [rp.ne',(apl s hs).ne',(apk s hs).ne']
      ring
    exact eq ▸ pl.sub pk
  have low (s : ℝ) (hs : s∈Icc 0 t) : s/72-(256*W)*r≤a s := by
    have amin : 1/256≤A (x s,l)*A (x s,k) := by
      nlinarith only [mul_le_mul (al s hs).1 (ak s hs).1 (by norm_num : (0:ℝ)≤1/16) (apl s hs).le]
    have amax : A (x s,l)*A (x s,k)≤9 := by
      nlinarith only [mul_le_mul (al s hs).2 (ak s hs).2 (apk s hs).le (by norm_num : (0:ℝ)≤3)]
    have n0 : 0≤x s/r := div_nonneg (mem s hs).1 rp.le
    have v : x s/r/9≤(x s/r)/(A (x s,l)*A (x s,k)) := by
      apply div_le_div_of_nonneg_left n0 (mul_pos (apl s hs) (apk s hs)) amax
    have near : outward w*r*k≤r*W := by
      have e := le_abs_self (outward w*r*k)
      have sg : |outward w|=1 := by cases w <;> norm_num [outward]
      rw [abs_mul,abs_mul,sg,one_mul,abs_of_pos rp] at e
      exact e.trans (mul_le_mul_of_nonneg_left (detuning_le_width hk) rp.le)
    have cost : (outward w*r*k)/(A (x s,l)*A (x s,k))≤256*W*r := by
      apply (div_le_iff₀ (mul_pos (apl s hs) (apk s hs))).mpr
      have b := mul_le_mul_of_nonneg_left amin (show 0≤256*W*r by positivity)
      nlinarith only [near,b]
    have tt : s≤x s/r := by rw [le_div_iff₀ rp]; unfold x; linarith only [hu.1]
    unfold a
    rw [sub_div]
    linarith only [tt,v,cost,hs.1]
  have force (s : ℝ) (hs : s∈Icc 0 t) : |b s|≤16*r^3*|l-k| := by
    unfold b
    rw [abs_div,abs_of_pos (apl s hs),abs_neg,abs_mul,abs_mul,
      show |outward w|=1 by cases w <;> norm_num [outward],one_mul,abs_of_nonneg (pow_nonneg rp.le 3),
      div_le_iff₀ (apl s hs)]
    have b := mul_le_mul_of_nonneg_left (al s hs).1 (show 0≤16*r^3*|l-k| by positivity)
    nlinarith only [b]
  have endp : |y t|≤K*r^3*|l-k| := by
    unfold y; rw [xt]
    have r4 : r^4≤r^3 := by nlinarith only [mul_le_mul_of_nonneg_right r1 (pow_nonneg rp.le 3)]
    exact (seed l hl k hk).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r4 K0) (abs_nonneg _))
  have eq := translated_comparator_response (C:=256*W) rp (by positivity) (by positivity) (by positivity)
    t0 cap ac bc (yl.sub yk) var low force endp
  change |Y (x 0,l)-Y (x 0,k)|≤_ at eq
  rw [show x 0=u by simp [x]] at eq
  exact eq.trans_eq (by unfold comparatorDetuningBudget W; ring)

def comparatorSpatialBudget (U : Uniform) : ℝ := 16*(U.δ+detuningWidth U)

theorem comparator_flow_slope_bound {U : Uniform} {f : Selection} {w : Wing} {r : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (geom : ActualFlowComparatorGeometry U f w r)
    {p : Plane} (hp : p∈comparatorRectangle U) :
    |comparatorFlowSlope f w r p|≤comparatorSpatialBudget U := by
  have a := geom.fast p hp
  have ap : 0<comparatorFast f w r p := (by norm_num : (0:ℝ)<1/16).trans_le a.1
  have e := abs_sub p.1 (outward w*r^2*p.2)
  rw [abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],
    one_mul,abs_of_nonneg (sq_nonneg r),abs_of_nonneg hp.1.1] at e
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have dl := detuning_le_width hp.2
  have cost := mul_le_mul ν1 dl (abs_nonneg _) zero_le_one
  have bound : |p.1-outward w*r^2*p.2|≤U.δ+detuningWidth U := by linarith only [e,cost,hp.1.2]
  unfold comparatorFlowSlope comparatorSpatialBudget
  rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
  have q := mul_le_mul_of_nonneg_left a.1 (show 0≤16*(U.δ+detuningWidth U) by
    have := valid.1; have := detuningWidth_nonneg U; positivity)
  linarith only [q,bound]

theorem comparator_flow_spatial_secant {U : Uniform} {f : Selection} {w : Wing} {r : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (geom : ActualFlowComparatorGeometry U f w r)
    {u v L : ℝ} (hu : u∈Icc 0 U.δ) (hv : v∈Icc 0 U.δ) (hl : L∈Icc U.Llo U.Lhi) :
    |orientedFlowHeight f w (u,L)-orientedFlowHeight f w (v,L)|≤comparatorSpatialBudget U*|u-v| := by
  have der (z : ℝ) (hz : z∈Icc 0 U.δ) :
      HasDerivWithinAt (fun x=>orientedFlowHeight f w (x,L)) (comparatorFlowSlope f w r (z,L)) (Icc 0 U.δ) z :=
    geom.spatial (z,L) ⟨hz,hl⟩
  have e := (convex_Icc 0 U.δ).norm_image_sub_le_of_norm_hasDerivWithin_le der
    (fun z hz=>by simpa only [Real.norm_eq_abs] using comparator_flow_slope_bound valid rp r1 geom (p:=(z,L)) ⟨hz,hl⟩) hv hu
  simpa only [Real.norm_eq_abs] using e

theorem comparator_flow_detuning_column {U : Uniform} {f : Selection} {w : Wing} {r K : ℝ}
    (valid : U.valid) (rp : 0<r) (K0 : 0≤K) (geom : ActualFlowComparatorGeometry U f w r)
    (lip : ∀ u∈Icc 0 U.δ, ∀ l∈Icc U.Llo U.Lhi, ∀ k∈Icc U.Llo U.Lhi,
      |orientedFlowHeight f w (u,l)-orientedFlowHeight f w (u,k)|≤K*r^3*|l-k|)
    {p : Plane} (hp : p∈comparatorRectangle U) :
    |comparatorFlowDetuning U f w p|≤K*r^3 :=
  EnhancedFlow.derivWithin_le_of_lipschitz_Icc valid.2.1 (mul_nonneg K0 (pow_nonneg rp.le 3))
    (lip p.1 hp.1) hp.2 (geom.detuning p hp)

/-- Two real columns as a linear map on the closed physical parameter
rectangle. This local calculus is used only to pass from the actual
slice derivatives to the joint inverse projection. -/
def comparatorColumns (a b : ℝ) : Plane→L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ+b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem comparatorColumns_apply (a b : ℝ) (v : Plane) :
    comparatorColumns a b v=a*v.1+b*v.2 := by simp [comparatorColumns]

set_option maxHeartbeats 1500000 in
theorem rectangle_joint_columns {Y a b : Plane→ℝ} {p : Plane} {d lo hi : ℝ}
    (hp : p∈Icc 0 d×ˢ Icc lo hi)
    (dx : ∀ q∈Icc 0 d×ˢ Icc lo hi, HasDerivWithinAt (fun u=>Y (u,q.2)) (a q) (Icc 0 d) q.1)
    (dl : ∀ q∈Icc 0 d×ˢ Icc lo hi, HasDerivWithinAt (fun l=>Y (q.1,l)) (b q) (Icc lo hi) q.2)
    (ac : ContinuousOn a (Icc 0 d×ˢ Icc lo hi)) (bc : ContinuousOn b (Icc 0 d×ˢ Icc lo hi)) :
    HasFDerivWithinAt Y (comparatorColumns (a p) (b p)) (Icc 0 d×ˢ Icc lo hi) p := by
  let I := Icc 0 d
  let J := Icc lo hi
  let D := I×ˢ J
  rw [hasFDerivWithinAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε ep
  obtain ⟨δa,da,an⟩ := Metric.continuousWithinAt_iff.mp (ac p hp) (ε/2) (half_pos ep)
  obtain ⟨δb,db,bn⟩ := Metric.continuousWithinAt_iff.mp (bc p hp) (ε/2) (half_pos ep)
  have near : ∀ᶠ q in 𝓝[D] p, dist q p<min δa δb :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (by
        simpa only [mem_ball,dist_self] using lt_min da db : p∈ball p (min δa δb)))
  filter_upwards [self_mem_nhdsWithin,near] with q hq close
  let IU := uIcc p.1 q.1
  let IL := uIcc p.2 q.2
  have su : IU⊆I := uIcc_subset_Icc hp.1 hq.1
  have sl : IL⊆J := uIcc_subset_Icc hp.2 hq.2
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at close
  have ax (u : ℝ) (hu : u∈IU) : |a (u,q.2)-a p|≤ε/2 := by
    have dist : dist ((u,q.2):Plane) p<δa := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
      exact ⟨(abs_sub_left_of_mem_uIcc hu).trans_lt (close.1.trans_le (min_le_left ..)),
        close.2.trans_le (min_le_left ..)⟩
    simpa only [Real.dist_eq] using (an (x:=(u,q.2)) ⟨su hu,hq.2⟩ dist).le
  have bl (l : ℝ) (hl : l∈IL) : |b (p.1,l)-b p|≤ε/2 := by
    have dist : dist ((p.1,l):Plane) p<δb := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,sub_self,abs_zero]
      exact ⟨db,(abs_sub_left_of_mem_uIcc hl).trans_lt (close.2.trans_le (min_le_right ..))⟩
    simpa only [Real.dist_eq] using (bn (x:=(p.1,l)) ⟨hp.1,sl hl⟩ dist).le
  let X := fun u=>Y (u,q.2)-a p*u
  let L := fun l=>Y (p.1,l)-b p*l
  have xd (u : ℝ) (hu : u∈IU) : HasDerivWithinAt X (a (u,q.2)-a p) IU u := by
    simpa only [X,mul_one] using (((dx (u,q.2) ⟨su hu,hq.2⟩).fun_sub
      (((hasDerivAt_id' u).const_mul (a p)).hasDerivWithinAt))).mono su
  have ld (l : ℝ) (hl : l∈IL) : HasDerivWithinAt L (b (p.1,l)-b p) IL l := by
    simpa only [L,mul_one] using (((dl (p.1,l) ⟨hp.1,sl hl⟩).fun_sub
      (((hasDerivAt_id' l).const_mul (b p)).hasDerivWithinAt))).mono sl
  have bx := (convex_uIcc p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le xd
    (fun u hu=>by simpa only [Real.norm_eq_abs] using ax u hu) left_mem_uIcc right_mem_uIcc
  have byy := (convex_uIcc p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le ld
    (fun l hl=>by simpa only [Real.norm_eq_abs] using bl l hl) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at bx byy
  have eq : Y q-Y p-comparatorColumns (a p) (b p) (q-p)=(X q.1-X p.1)+(L q.2-L p.2) := by
    dsimp [X,L]; simp only [comparatorColumns_apply,Prod.fst_sub,Prod.snd_sub]; ring
  rw [Real.norm_eq_abs,eq]
  apply (abs_add_le ..).trans
  have nx : |q.1-p.1|≤‖q-p‖ := norm_fst_le (q-p)
  have ny : |q.2-p.2|≤‖q-p‖ := norm_snd_le (q-p)
  linarith only [bx,byy,mul_le_mul_of_nonneg_left nx (half_pos ep).le,mul_le_mul_of_nonneg_left ny (half_pos ep).le]

theorem actual_flow_comparator_joint {U : Uniform} {f : Selection} {w : Wing} {r : ℝ}
    (geom : ActualFlowComparatorGeometry U f w r) {p : Plane} (hp : p∈comparatorRectangle U) :
    HasFDerivWithinAt (orientedFlowHeight f w)
      (comparatorColumns (comparatorFlowSlope f w r p) (comparatorFlowDetuning U f w p))
      (comparatorRectangle U) p := by
  have ac : ContinuousOn (comparatorFlowSlope f w r) (comparatorRectangle U) := by
    unfold comparatorFlowSlope
    exact (continuousOn_fst.sub (continuousOn_const.mul continuousOn_snd)).div
      ((continuousOn_fst.pow 2 |>.sub geom.continuous).div_const _) (fun q hq=>
        ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (geom.fast q hq).1))
  exact rectangle_joint_columns hp geom.spatial geom.detuning ac geom.detuningCont

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

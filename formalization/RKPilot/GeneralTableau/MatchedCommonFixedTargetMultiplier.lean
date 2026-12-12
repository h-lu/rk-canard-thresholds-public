module
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import RKPilot.GeneralTableau.MatchedCommonDefectStrip
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.MatchedCommonNormalRate

/-! First actual fixed-target multiplier on the R10/R11 ambient map.
This is a derivative on a test C¹ input graph with the original
strip and slope budget, not construction of an invariant graph or
a bound on the higher graph-operator jets. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def verticalUnit : State := ((0,0),1)

theorem vertical_unit_norm : ‖verticalUnit‖=1 := by
  norm_num [verticalUnit,Prod.norm_def]

def verticalColumn (P : State→State) (p : State) : State :=
  fderiv ℝ P p verticalUnit

def completedVerticalCoefficient (w : Wing) (κ : ℝ) (χ : Plane→ℝ) (z : Plane) : ℝ :=
  2*w.sign*χ z*z.1-κ*(1-χ z)

theorem completed_vertical_coefficient_bounds {U : Uniform} {w : Wing} {m : ℝ}
    (valid : U.valid) (old : TransitionCompletion U) (buf : CompletionBuffer U w m) (z : Plane) :
    -(old.κ+5*U.δ)≤completedVerticalCoefficient w old.κ buf.χ₁ z ∧
      completedVerticalCoefficient w old.κ buf.χ₁ z≤ -min old.κ (7*U.δ/8) := by
  have δp := valid.1
  have κp := old.κ_pos
  by_cases nz : buf.χ₁ z=0
  · simp only [completedVerticalCoefficient,nz,mul_zero,zero_mul,sub_zero,mul_one,zero_sub]
    constructor
    · linarith only [δp]
    · exact neg_le_neg (min_le_left ..)
  have χ0 := (buf.range₁ z).1
  have χ1 := (buf.range₁ z).2
  have one := (old.cut w).plateau z (buf.support₁ z nz).1
  have ne : old.χ w z≠0 := by rw [one]; norm_num
  have side := ((old.cut w).support z ne).1.2
  have top : 2*(w.sign*z.1)≤ -(7*U.δ/8) := by linarith only [side]
  have xr : |z.1|≤5*U.δ/2 := abs_le.mpr (buf.support₁ z nz).2.1
  have ab : |w.sign*z.1|≤5*U.δ/2 := by
    rw [abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],one_mul]
    exact xr
  have bot : -(5*U.δ)≤2*(w.sign*z.1) := by linarith only [(abs_le.mp ab).1]
  have lam : (0:ℝ)≤min old.κ (7*U.δ/8) := le_min κp.le (by positivity)
  unfold completedVerticalCoefficient
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right bot χ0,
      mul_le_mul_of_nonneg_left χ1 (show 0≤5*U.δ by positivity),mul_nonneg κp.le χ0]
  · have e1 : 2*(w.sign*z.1)≤ -min old.κ (7*U.δ/8) := top.trans (neg_le_neg (min_le_right ..))
    nlinarith only [mul_le_mul_of_nonneg_right e1 χ0,
      mul_le_mul_of_nonneg_right (min_le_left old.κ (7*U.δ/8)) (sub_nonneg.mpr χ1)]

theorem ambient_vertical_column {w : Wing} {ν κ A B : ℝ} {χ Sf : Plane→ℝ} {sat : ℝ→ℝ}
    (reg : boundedJointJet 6 B Sf) (cut : ContDiff ℝ ∞ χ)
    (same : ∀ v, |v|≤A+2 → sat v=v)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    {p : State} (hv : |p.2|<A+2) :
    (verticalColumn (ambientCompletedRate w ν κ χ Sf sat) p).2=completedVerticalCoefficient w κ χ p.1 := by
  let f := dividedAmbientRate w ν κ χ Sf
  have sx := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) reg
  have r1 : ContDiff ℝ 1 Sf := reg.1.of_le (by decide)
  have r2 : ContDiff ℝ 1 (axisPartial (1,0) Sf) := sx.1.of_le (by decide)
  have rc : ContDiff ℝ 1 χ := cut.of_le (by simp)
  have fr : ContDiff ℝ 1 f := by
    unfold f dividedAmbientRate canonicalCompletedField
    fun_prop
  let G := ambientCompletedRate w ν κ χ Sf sat
  have near : ∀ᶠ q : State in 𝓝 p, |q.2|<A+2 :=
    (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hv
  have eq : G =ᶠ[𝓝 p] f := near.mono fun q hq=>ambient_rate_agreement tang (same _ hq.le)
  have fv := (fr.differentiable (by decide) p).hasFDerivAt.snd
  have line : HasDerivAt (fun v : ℝ=>(p.1,v)) verticalUnit p.2 := by
    exact (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have chain := fv.comp_hasDerivAt p.2 line
  have explicit : HasDerivAt (fun v : ℝ=>(f (p.1,v)).2) (completedVerticalCoefficient w κ χ p.1) p.2 := by
    let a := 2*w.sign*χ p.1*p.1.1-κ*(1-χ p.1)
    let c := χ p.1*w.sign*(p.1.1-ν*p.1.2)+(1-χ p.1)*(ν*w.sign*axisPartial (1,0) Sf p.1+κ*Sf p.1)
    have d := ((hasDerivAt_id p.2).const_mul a).add_const c
    have e : ∀ v, a*v+c=(f (p.1,v)).2 := by
      intro v
      dsimp [a,c,f,dividedAmbientRate,canonicalCompletedField]
      ring
    exact (show HasDerivAt (fun v : ℝ=>a*v+c) a p.2 from by simpa only [id_eq,mul_one] using d).congr_of_eventuallyEq
      (Eventually.of_forall fun v=>(e v).symm)
  have col : (fderiv ℝ f p verticalUnit).2=completedVerticalCoefficient w κ χ p.1 := by
    exact chain.unique explicit
  change (fderiv ℝ G p verticalUnit).2=_
  rw [eq.fderiv_eq,col]

def numericalGraphHeight (P : State→State) (S : Plane→ℝ) (σ : Plane→Plane) (z : Plane) : ℝ :=
  (P (σ z,S (σ z))).2

def numericalFixedTargetMultiplier (P : State→State) (S : Plane→ℝ) (σ : Plane→Plane) (z : Plane) : ℝ :=
  let p := (σ z,S (σ z))
  (verticalColumn P p).2-fderiv ℝ (numericalGraphHeight P S σ) z (verticalColumn P p).1

set_option maxHeartbeats 2200000 in
/-- The inverse of the actual numerical base is differentiable,
and the aligned output derivative has the required bounded slope.
The inverse is the same globally aligned source furnished by R10. -/
theorem numerical_aligned_height_derivative {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {A Cb Cv L : ℝ} (L1 : 1≤L) (Cb0 : 0≤Cb) (Cv0 : 0≤Cv)
    (baseSmall : Cb*L≤1/2) (stepSmall : Cv≤1)
    (cap : ∀ z, |S z|≤A+1)
    (sr : ContDiff ℝ 1 S) (slope : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (_left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (invLip : ∀ z u, ‖σ z-σ u‖≤2*‖z-u‖)
    (jet : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 Cv (fun q=>P q-q) p ∧ FiniteJetBound 1 Cb (fun q=>(P q).1-q.1) p) :
    ∀ z, DifferentiableAt ℝ σ z ∧ DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
      ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*L := by
  let T := numericalGraphBase P S
  let V := fun z=>(P (z,S z)).2
  let lift := fun z=>(z,S z)
  have L0 := zero_le_one.trans L1
  have sLip : LipschitzWith ⟨L,L0⟩ S :=
    LipschitzWith.of_dist_le_mul fun z u=>by rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]; exact slope z u
  have dS (z : Plane) : ‖fderiv ℝ S z‖≤L := norm_fderiv_le_of_lipschitz ℝ sLip
  have ilip : LipschitzWith 2 σ :=
    LipschitzWith.of_dist_le_mul fun z u=>by rw [dist_eq_norm,dist_eq_norm]; exact invLip z u
  intro z
  let q := σ z
  let p := lift q
  have hv : |p.2|<A+2 := (cap q).trans_lt (by linarith)
  obtain ⟨jd,jb⟩ := jet p hv
  let J := (ContinuousLinearMap.id ℝ Plane).prod (fderiv ℝ S q)
  have dL : HasFDerivAt lift J q :=
    (hasFDerivAt_id q).prodMk ((sr.differentiable (by decide) q).hasFDerivAt)
  have jbd (u : Plane) : ‖J u‖≤L*‖u‖ := by
    change ‖(u,fderiv ℝ S q u)‖≤_
    rw [norm_prod_le_iff]
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) L1,
      ((fderiv ℝ S q).le_opNorm u).trans (mul_le_mul_of_nonneg_right (dS q) (norm_nonneg _))⟩
  let Δ := fderiv ℝ (fun u : State=>(P u).1-u.1) p
  let E := fderiv ℝ (fun u : State=>P u-u) p
  let D := ContinuousLinearMap.id ℝ Plane+Δ.comp J
  have bbd : ‖Δ‖≤Cb := by rw [←norm_iteratedFDeriv_one]; exact jb.bound 1 le_rfl
  have ebd : ‖E‖≤Cv := by rw [←norm_iteratedFDeriv_one]; exact jd.bound 1 le_rfl
  have bound (u : Plane) : ‖(Δ.comp J) u‖≤(Cb*L)*‖u‖ := by
    calc _≤‖Δ‖*‖J u‖ := Δ.le_opNorm _
      _≤Cb*(L*‖u‖) := mul_le_mul bbd (jbd u) (norm_nonneg _) Cb0
      _=_ := by ring
  have lower (u : Plane) : ‖u‖≤2*‖D u‖ := by
    have eq : u=D u-(Δ.comp J) u := by dsimp [D]; simp
    have b := norm_sub_le (D u) ((Δ.comp J) u)
    rw [←eq] at b
    have e := bound u
    have s := mul_le_mul_of_nonneg_right baseSmall (norm_nonneg u)
    linarith only [b,e,s]
  have inj : Function.Injective D := by
    intro u v eq
    have b := lower (u-v)
    rw [map_sub,eq,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at b
    exact b
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,
    LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have eD : (e : Plane→L[ℝ] Plane)=D := ContinuousLinearMap.ext fun _=>rfl
  have bd := ((jb.regular.differentiableAt (by decide)).hasFDerivAt.comp q dL)
  have hb : HasFDerivAt T D q := by
    have d := (hasFDerivAt_id q).fun_add bd
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun u=>?_)
    change (P (u,S u)).1=u+((P (u,S u)).1-u)
    abel
  have hb' : HasFDerivAt T (e : Plane→L[ℝ] Plane) (σ z) := by rw [eD]; exact hb
  have hi : HasFDerivAt σ (e.symm : Plane→L[ℝ] Plane) z :=
    HasFDerivAt.of_local_left_inverse ilip.continuous.continuousAt hb'
      (Eventually.of_forall right)
  let vD := (ContinuousLinearMap.snd ℝ Plane ℝ).comp (E.comp J)
  let A' := fderiv ℝ S q+vD
  have vd : HasFDerivAt (fun u=>(P (u,S u)-(u,S u)).2) vD q :=
    ((jd.regular.differentiableAt (by decide)).hasFDerivAt.comp q dL).snd
  have vh : HasFDerivAt V A' q := by
    refine (((sr.differentiable (by decide) q).hasFDerivAt.fun_add vd)).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>?_)
    change (P (u,S u)).2=S u+((P (u,S u)).2-S u)
    abel
  have av (u : Plane) : ‖A' u‖≤(L+Cv*L)*‖u‖ := by
    change ‖fderiv ℝ S q u+(E (J u)).2‖≤_
    calc _≤‖fderiv ℝ S q u‖+‖(E (J u)).2‖ := norm_add_le ..
      _≤L*‖u‖+Cv*(L*‖u‖) := add_le_add
        (((fderiv ℝ S q).le_opNorm u).trans (mul_le_mul_of_nonneg_right (dS q) (norm_nonneg _)))
        ((norm_snd_le _).trans ((E.le_opNorm _).trans (mul_le_mul ebd (jbd u) (norm_nonneg _) Cv0)))
      _=_ := by ring
  have hg : HasFDerivAt (numericalGraphHeight P S σ) (A'.comp e.symm.toContinuousLinearMap) z := vh.comp z hi
  have si : ‖e.symm.toContinuousLinearMap‖≤2 := by
    rw [←hi.fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ ilip
  refine ⟨hi.differentiableAt,hg.differentiableAt,?_⟩
  rw [hg.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have b := av (e.symm u)
  have ubd := (e.symm.toContinuousLinearMap.le_opNorm u).trans (mul_le_mul_of_nonneg_right si (norm_nonneg _))
  calc _≤(L+Cv*L)*(2*‖u‖) := b.trans (mul_le_mul_of_nonneg_left ubd (by positivity))
    _≤(4*L)*‖u‖ := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right stepSmall L0) (norm_nonneg u)]

/-- The actual numerical vertical column: its first-order part is
the completed ambient field, with the cubic RK-minus-time defect
contributing a separate error. The base column has the ν factor. -/
theorem numerical_vertical_column_consistency {G P : State→State} {H K h Cd Cb : ℝ}
    {g : State→ℝ→State} {p : State}
    (Hp : 0<H) (hh : h∈Icc 0 H)
    (flow : ShortAmbientFlow G H K g)
    (dj : FiniteJetBound 1 (Cd*h^3) (fun q=>P q-g q h) p)
    (bj : FiniteJetBound 1 Cb (fun q=>(P q).1-q.1) p) :
    |(verticalColumn P p).2-(1+h*(verticalColumn G p).2)|≤3*K^2*h^2+Cd*h^3 ∧
      ‖(verticalColumn P p).1‖≤Cb := by
  have ht : h∈Icc (-(2*H)) (2*H) := ⟨by linarith only [hh.1,Hp],by linarith only [hh.2,Hp]⟩
  let F := fun q=>g q h
  let Δ := fderiv ℝ (fun q=>P q-F q) p
  let E := fderiv ℝ F p
  let Id := ContinuousLinearMap.id ℝ State
  let DG := fderiv ℝ G p
  have DP : HasFDerivAt P (Δ+E) p := by
    have d := ((dj.regular.differentiableAt (by decide)).hasFDerivAt.fun_add
      (((flow.regular h ht).differentiable (by decide) p).hasFDerivAt))
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun q=>?_)
    change P q=P q-F q+F q
    abel
  have db : ‖Δ‖≤Cd*h^3 := by rw [←norm_iteratedFDeriv_one]; exact dj.bound 1 le_rfl
  have lin : ‖E-Id-h • DG‖≤3*K^2*h^2 := by
    have e := flow.linearized p h ht
    rwa [abs_of_nonneg hh.1] at e
  let R := fderiv ℝ P p-Id-h • DG
  have rbd : ‖R‖≤3*K^2*h^2+Cd*h^3 := by
    dsimp only [R]
    rw [DP.fderiv,show Δ+E-Id-h • DG= (E-Id-h • DG)+Δ by abel]
    exact (norm_add_le ..).trans (add_le_add lin db)
  have ne : ‖R verticalUnit‖≤3*K^2*h^2+Cd*h^3 := by
    have e := R.le_opNorm verticalUnit
    rw [vertical_unit_norm,mul_one] at e
    exact e.trans rbd
  have a := (norm_snd_le (R verticalUnit)).trans ne
  have eq : (R verticalUnit).2=(verticalColumn P p).2-(1+h*(verticalColumn G p).2) := by
    change (verticalColumn P p).2-1-h*(verticalColumn G p).2=(verticalColumn P p).2-(1+h*(verticalColumn G p).2)
    ring
  rw [eq,Real.norm_eq_abs] at a
  refine ⟨a,?_⟩
  have d : HasFDerivAt (fun q=>(P q).1-q.1)
      ((ContinuousLinearMap.fst ℝ Plane ℝ).comp (Δ+E)-ContinuousLinearMap.fst ℝ Plane ℝ) p :=
    DP.fst.fun_sub ((ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt)
  have b := (fderiv ℝ (fun q=>(P q).1-q.1) p).le_opNorm verticalUnit
  have j : ‖fderiv ℝ (fun q=>(P q).1-q.1) p‖≤Cb := by
    rw [←norm_iteratedFDeriv_one]; exact bj.bound 1 le_rfl
  have b' := b.trans (mul_le_mul_of_nonneg_right j (norm_nonneg _))
  rw [vertical_unit_norm,mul_one] at b'
  have deq : fderiv ℝ (fun q=>(P q).1-q.1) p verticalUnit=(verticalColumn P p).1 := by
    rw [d.fderiv,verticalColumn,DP.fderiv]
    change ((Δ+E) verticalUnit).1-(0:Plane)=_
    simp
  rwa [deq] at b'

/-- Read back the multiplier as the actual infinitesimal output
normal displacement relative to the target-aligned numerical graph. -/
theorem numerical_multiplier_normal_readback {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {z : Plane} (right : Function.RightInverse σ (numericalGraphBase P S))
    (dp : DifferentiableAt ℝ P (σ z,S (σ z)))
    (hg : DifferentiableAt ℝ (numericalGraphHeight P S σ) z) :
    HasDerivAt (fun s : ℝ=>
      (P (σ z,S (σ z)+s)).2-
        numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
      (numericalFixedTargetMultiplier P S σ z) 0 := by
  let p := (σ z,S (σ z))
  let line := fun s : ℝ=>(σ z,S (σ z)+s)
  have hline : HasDerivAt line verticalUnit 0 :=
    (hasDerivAt_const (0:ℝ) (σ z)).prodMk ((hasDerivAt_id (0:ℝ)).const_add (S (σ z)))
  have eq : line 0=p := by simp [line,p]
  have d := (eq.symm ▸ dp.hasFDerivAt : HasFDerivAt P (fderiv ℝ P p) (line 0)).comp_hasDerivAt 0 hline
  have nd : HasDerivAt (fun s=> (P (line s)).2) (verticalColumn P p).2 0 :=
    (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt 0 d
  have bd : HasDerivAt (fun s=> (P (line s)).1) (verticalColumn P p).1 0 :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt 0 d
  have tgt : (P (line 0)).1=z := by rw [eq]; exact right z
  have gd := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 bd tgt.symm
  exact nd.fun_sub gd

/-- Literal fixed-target multiplier gap on any C¹ test graph in the
actual normal strip. The aligned slope is the derivative of the
output graph using the actual numerical inverse, not the reference
flow graph nor its transport W_h. -/
theorem fixed_target_multiplier_gap {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {z : Plane} {a lam M L ν D h K Cd : ℝ}
    (hp : 0<h) (_lamp : 0<lam) (ν0 : 0≤ν) (D0 : 0≤D)
    (Cd0 : 0≤Cd) (L1 : 1≤L)
    (h1 : h≤1) (timeSmall : h*M≤1) (gapTime : h*(3*K^2+Cd)≤lam/4)
    (gapRadius : 4*L*ν*D≤lam/4)
    (low : -M≤a) (high : a≤ -lam)
    (vcol : |(verticalColumn P (σ z,S (σ z))).2-(1+h*a)|≤3*K^2*h^2+Cd*h^3)
    (bcol : ‖(verticalColumn P (σ z,S (σ z))).1‖≤ν*D*h)
    (aligned : ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*L) :
    |numericalFixedTargetMultiplier P S σ z|≤1-lam*h/2 := by
  have L0 := zero_le_one.trans L1
  have affine : 0≤1+h*a := by
    nlinarith only [mul_le_mul_of_nonneg_left low hp.le,timeSmall]
  have err : 3*K^2*h^2+Cd*h^3≤lam*h/4 := by
    have e := mul_le_mul_of_nonneg_right h1 (show 0≤Cd*h^2 by positivity)
    have g := mul_le_mul_of_nonneg_right gapTime hp.le
    nlinarith only [e,g]
  have vbd : |(verticalColumn P (σ z,S (σ z))).2|≤1-lam*h+(3*K^2*h^2+Cd*h^3) := by
    have e := abs_add_le ((verticalColumn P (σ z,S (σ z))).2-(1+h*a)) (1+h*a)
    rw [sub_add_cancel,abs_of_nonneg affine] at e
    nlinarith only [e,vcol,mul_le_mul_of_nonneg_left high hp.le]
  have b0 : 0≤ν*D*h := by positivity
  let d := fderiv ℝ (numericalGraphHeight P S σ) z
  let x := (verticalColumn P (σ z,S (σ z))).1
  have dBd : |d x|≤4*L*(ν*D*h) :=
    (d.le_opNorm x).trans (mul_le_mul aligned bcol (norm_nonneg _) (by positivity))
  unfold numericalFixedTargetMultiplier
  have e : |(verticalColumn P (σ z,S (σ z))).2-d x|≤
      |(verticalColumn P (σ z,S (σ z))).2|+|d x| := abs_sub _ _
  have e' := mul_le_mul_of_nonneg_right gapRadius hp.le
  nlinarith only [e,vbd,dBd,err,e']


end
end RKPilot.SmallStep.CompactFold.CommonCompletion

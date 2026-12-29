module
public import RKPilot.GeneralTableau.MatchedCommonFibreDividedDerivative
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.StageMap
import Mathlib.Analysis.Matrix.Normed

/-! Uniform third state jet of the literal affine RK increment.
The joint parameter germ is used only to obtain a compact bound;
the estimates differentiate in the ambient state, with the
tableau, signed step and radius fixed. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal Matrix.Norms.Elementwise
noncomputable section

private abbrev StageParameters (n : ℕ) := Table n × ℝ × ℝ × State

private theorem row_bound_of_table_norm {n : ℕ} {T : Table n} {B : ℝ}
    (b : ‖T‖≤B) : A06.RowBound T.1 ((n:ℝ)*B) := by
  intro i
  calc ∑ j, |T.1 i j| ≤ ∑ _j : Fin n, B :=
      Finset.sum_le_sum fun j _=>(norm_le_pi_norm (T.1 i) j).trans
        ((norm_le_pi_norm T.1 i).trans ((norm_fst_le T).trans b))
    _=_ := by simp

private theorem table_norm_of_rows {n : ℕ} {T : Table n} {B : ℝ}
    (B0 : 0≤B) (ord : orderTwo T) (row : A06.RowBound T.1 B) (wt : ∑ i, |T.2.1 i|≤B) :
    ‖T‖≤B := by
  rw [norm_prod_le_iff,norm_prod_le_iff]
  refine ⟨?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg B0).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg B0).mpr
    intro j
    exact (Finset.single_le_sum (f:=fun j=>|T.1 i j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)).trans (row i)
  · exact (pi_norm_le_iff_of_nonneg B0).mpr fun i=>
      (Finset.single_le_sum (f:=fun i=>|T.2.1 i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans wt
  · apply (pi_norm_le_iff_of_nonneg B0).mpr
    intro i
    change |T.2.2 i|≤B
    rw [←ord.1 i]
    exact (Finset.abs_sum_le_sum_abs ..).trans (row i)

set_option maxHeartbeats 5000000 in
/-- Compact joint germ of the weight row of the selected box stages,
including the zero step. There is no division by the step. -/
theorem uniform_scaled_stage_output_third_jet (n : ℕ) (P Bt : ℝ) (P1 : 1≤P) (Bt1 : 1≤Bt) :
    ∃ H>0, ∃ C≥(1:ℝ), ∀ (T : Table n) (ν τ : ℝ),
      ‖T‖≤Bt → ν∈Icc 0 1 → |τ|≤H →
      ∀ p : State, ‖p‖≤P → FiniteJetBound 3 (|τ| *C) (scaledStageOutput T ν τ) p := by
  let F := fun a : ℝ×State×Plane=>scaledStageRate a.1 a.2.1 a.2.2
  have fr : ContDiff ℝ ω F := by unfold F scaledStageRate; fun_prop
  obtain ⟨K,K1,j⟩ := compact_finite_jet_bound (f:=F) (isCompact_closedBall (0:ℝ×State×Plane) (P+1))
    (fun _ _=>(fr.of_le (by simp)).contDiffAt) 1
  let B := ((n:ℝ)+1)*(Bt+1)
  have B1 : 1≤B := by unfold B; nlinarith only [Bt1,show 0≤(n:ℝ) by positivity,mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤Bt+1 by linarith)]
  let H := 1/(8*B*K)
  have Hp : 0<H := by unfold H; positivity
  have Hsmall : H*B*K=1/8 := by unfold H; field_simp
  have inside (ν : ℝ) (v : |ν|≤2) (p : State) (hp : ‖p‖≤P+1) (u : Plane) (hu : ‖u‖≤1) :
      (ν,p,u)∈closedBall (0:ℝ×State×Plane) (P+1) := by
    rw [mem_closedBall,dist_zero_right,norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs]
    exact ⟨v.trans (by linarith),hp,hu.trans (by linarith)⟩
  have bnd (ν : ℝ) (nv : |ν|≤2) (p : State) (pb : ‖p‖≤P+1) (u : Plane) (ub : ‖u‖≤1) :
      ‖scaledStageRate ν p u‖≤K := (j _ (inside ν nv p pb u ub)).value
  have lip (ν : ℝ) (nv : |ν|≤2) (p : State) (pb : ‖p‖≤P+1) (u v : Plane) (ub : ‖u‖≤1) (vb : ‖v‖≤1) :
      ‖scaledStageRate ν p u-scaledStageRate ν p v‖≤K*‖u-v‖ := by
    have e := (convex_closedBall (0:ℝ×State×Plane) (P+1)).norm_image_sub_le_of_norm_fderiv_le
      (fun a _=>fr.differentiable (by decide) a)
      (fun a ha=>by rw [←norm_iteratedFDeriv_one]; exact (j a ha).bound 1 le_rfl)
      (inside ν nv p pb v vb) (inside ν nv p pb u ub)
    simpa [F,Prod.norm_def] using e
  have row (T : Table n) (tb : ‖T‖≤Bt+1) : A06.RowBound T.1 B := fun i=>
    (row_bound_of_table_norm tb i).trans (by unfold B; linarith)
  have stepSmall (τ : ℝ) (ts : |τ|≤2*H) : |τ| *B*K≤1/4 := by
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ts (by positivity : 0≤B)) (by positivity : 0≤K)
    nlinarith only [e,Hsmall]
  let Z := StageParameters n
  let Y := Fin n→Plane
  let S := fun a : Z=>boxStages a.1 (scaledStageRate a.2.1 a.2.2.2) 1 a.2.2.1 0
  let U := fun (a : Z) (s : Y)=>stageUpdate a.1.1 (scaledStageRate a.2.1 a.2.2.2) (a.2.2.1,0) s
  let R := fun v : Z×Y=>v.2-U v.1 v.2
  have rr : ContDiff ℝ ω R := by
    apply contDiff_snd.sub
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ω (fun v : Z×Y=>(0:Plane)+v.1.2.2.1 •
      ∑ l, v.1.1.1 i l • scaledStageRate v.1.2.1 v.1.2.2.2 (v.2 l))
    apply contDiff_const.add
    refine (show ContDiff ℝ ω (fun v : StageParameters n×(Fin n→Plane)=>v.1.2.2.1) by fun_prop).smul ?_
    apply ContDiff.sum
    intro l _
    exact (show ContDiff ℝ ω (fun v : StageParameters n×(Fin n→Plane)=>v.1.1.1 i l) by fun_prop).smul
      (show ContDiff ℝ ω (fun v : StageParameters n×(Fin n→Plane)=>scaledStageRate v.1.2.1 v.1.2.2.2 (v.2 l)) by unfold scaledStageRate; fun_prop)
  let E : Set Z := closedBall (0:Table n) Bt ×ˢ Icc 0 1 ×ˢ Icc (-H) H ×ˢ closedBall (0:State) P
  have ec : IsCompact E := (isCompact_closedBall ..).prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall ..)))
  have sr (a : Z) (ae : a∈E) : ContDiffAt ℝ ω S a := by
    obtain ⟨atb,an,ast,ap⟩ := ae
    have tb : ‖a.1‖≤Bt := by simpa using atb
    have nv : |a.2.1|≤2 := by rw [abs_of_nonneg an.1]; linarith only [an.2]
    have pb : ‖a.2.2.2‖≤P := by simpa using ap
    have ts : |a.2.2.1|≤2*H := (abs_le.mpr ast).trans (by linarith)
    have sm := stepSmall _ ts
    obtain ⟨sp⟩ := stage_path a.1 (scaledStageRate a.2.1 a.2.2.2) zero_lt_one (abs_nonneg a.2.2.1)
      B1 K1 (row _ (by linarith only [tb])) (sm.trans (by norm_num)) (by simpa using sm)
      (bnd _ nv _ (by linarith only [pb])) (lip _ nv _ (by linarith only [pb])) 0 (by simp)
    let s := sp.stages a.2.2.1
    have int : ‖s‖<1 := sp.inside _ le_rfl
    have rows := sp.rows a.2.2.1 le_rfl
    obtain ⟨⟨A,hA,_⟩,_⟩ := stage_germ (T:=a.1) int rows (zero_le_one.trans K1)
      (row _ (by linarith only [tb])) (lip _ nv _ (by linarith only [pb])) (sm.trans (by norm_num))
      (fun i=>by apply ContDiff.contDiffAt; unfold scaledStageRate; fun_prop)
    have insert : HasFDerivAt (fun u : Y=>(a,u)) (.inr ℝ Z Y) s :=
      (hasFDerivAt_const a s).prodMk (hasFDerivAt_id s)
    have rreg := rr.contDiffAt (x:=(a,s))
    have inv : ((fderiv ℝ R (a,s)).comp (.inr ℝ Z Y)).IsInvertible :=
      ⟨A,hA.unique ((rreg.differentiableAt (by decide)).hasFDerivAt.comp s insert)⟩
    let G := rreg.implicitFunction (by decide) inv
    have gr : ContDiffAt ℝ ω G a := rreg.contDiffAt_implicitFunction (by decide) inv
    have G0 : G a=s := rreg.implicitFunction_apply_self (by decide) inv
    have near := gr.continuousAt.norm.eventually_lt continuousAt_const (G0 ▸ int)
    have zero : R (a,s)=0 := sub_eq_zero.mpr (funext rows)
    have nt : ∀ᶠ b : Z in 𝓝 a, ‖b.1‖<Bt+1 :=
      continuous_fst.continuousAt.norm.eventually_lt continuousAt_const (by linarith only [tb])
    have nn : ∀ᶠ b : Z in 𝓝 a, |b.2.1|<2 :=
      (show Continuous (fun b : Z=>|b.2.1|) by fun_prop).continuousAt.eventually_lt continuousAt_const (by rw [abs_of_nonneg an.1]; linarith only [an.2])
    have ns : ∀ᶠ b : Z in 𝓝 a, |b.2.2.1|<2*H :=
      (show Continuous (fun b : Z=>|b.2.2.1|) by fun_prop).continuousAt.eventually_lt continuousAt_const ((abs_le.mpr ast).trans_lt (by linarith))
    have np : ∀ᶠ b : Z in 𝓝 a, ‖b.2.2.2‖<P+1 :=
      (show Continuous (fun b : Z=>b.2.2.2) by fun_prop).continuousAt.norm.eventually_lt continuousAt_const (by linarith only [pb])
    apply gr.congr_of_eventuallyEq
    filter_upwards [near,rreg.eventually_apply_implicitFunction (by decide) inv,nt,nn,ns,np] with b bi br bt bn bs bp
    have rows' : Stages b.1.1 (scaledStageRate b.2.1 b.2.2.2) b.2.2.1 0 (G b) :=
      fun i=>congrFun (sub_eq_zero.mp (br.trans zero)) i
    refine boxStages_eq bi rows' (fun u hu ru=>?_)
    have e := update_contraction (p:=(b.2.2.1,0)) (zero_le_one.trans K1)
      (row _ bt.le) (lip _ bn.le _ bp.le) ((stepSmall _ bs.le).trans (by norm_num)) hu.le bi.le
    change ‖U b u-U b (G b)‖≤_ at e
    rw [show U b u=u from (funext ru).symm,show U b (G b)=G b from (funext rows').symm] at e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [e]))
  let W := fun a : Z=>∑ i, a.1.2.1 i • scaledStageRate a.2.1 a.2.2.2 (S a i)
  have wr (a : Z) (ae : a∈E) : ContDiffAt ℝ ∞ W a := by
    apply ContDiffAt.sum
    intro i _
    refine (show ContDiffAt ℝ ∞ (fun z : Z=>z.1.2.1 i) a by fun_prop).smul ?_
    have si := (contDiffAt_pi.mp (sr a ae)) i
    have si3 : ContDiffAt ℝ ∞ (fun z=>S z i) a := si.of_le (by simp)
    have f3 : ContDiff ℝ ∞ F := fr.of_le (by simp)
    exact f3.contDiffAt.comp a ((contDiffAt_fst.comp a contDiffAt_snd).prodMk
      ((show ContDiffAt ℝ ∞ (fun z : Z=>z.2.2.2) a by fun_prop).prodMk si3))
  obtain ⟨C,C1,jc⟩ := compact_finite_jet_bound ec wr 3
  let D := 1+Bt+H+P
  have D1 : 1≤D := by unfold D; linarith
  have big : 1≤C*D^3 := by
    simpa only [one_mul] using mul_le_mul C1 (one_le_pow₀ D1 (n:=3)) (by norm_num : (0:ℝ)≤1) (by linarith : 0≤C)
  refine ⟨H,Hp,6*C*D^3,by nlinarith only [big],?_⟩
  intro T ν τ tb hn ts p pb
  let a := fun q : State=>(T,ν,τ,q)
  have ja : FiniteJetBound 3 D a p := by
    have t : FiniteJetBound 3 D (fun _ : State=>T) p := FiniteJetBound.const _ (tb.trans (by unfold D; linarith)) 3 p
    have v : FiniteJetBound 3 D (fun _ : State=>ν) p := FiniteJetBound.const _ (by rw [Real.norm_eq_abs,abs_of_nonneg hn.1]; linarith only [hn.2,D1]) 3 p
    have s : FiniteJetBound 3 D (fun _ : State=>τ) p := FiniteJetBound.const _ (ts.trans (by unfold D; linarith)) 3 p
    have x : FiniteJetBound 3 D (fun q : State=>q) p := FiniteJetBound.linear (ContinuousLinearMap.id ℝ State)
      (ContinuousLinearMap.norm_id_le.trans D1) (pb.trans (by unfold D; linarith)) 3
    exact t.prodMk (v.prodMk (s.prodMk x))
  have ac : a p∈E := ⟨by simpa using tb,hn,abs_le.mp ts,by simpa using pb⟩
  have h := ((jc _ ac).comp ja D1).smul τ
  refine (h.mono le_rfl (by norm_num)).congr_eventuallyEq (Eventually.of_forall fun q=>?_)
  unfold scaledStageOutput stepOutput
  rw [zero_add]
  rfl

theorem scaled_divided_increment_third_jet {n : ℕ} {T : Table n} {ν τ P J : ℝ}
    {p : State} (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hp : ‖p‖≤P)
    (J1 : J≤1) (j : FiniteJetBound 3 J (scaledStageOutput T ν τ) p) :
    FiniteJetBound 3 ((16*P+9)*J) (fun q=>scaledDividedMap T ν τ q-q) p ∧
      FiniteJetBound 3 (ν*J) (fun q=>(scaledDividedMap T ν τ q).1-q.1) p := by
  let U := scaledStageOutput T ν τ
  have J0 := (norm_nonneg _).trans j.value
  have P0 := zero_le_one.trans P1
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  have xnorm : ‖X‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q=>by
    rw [one_mul]; exact (norm_fst_le q.1).trans (norm_fst_le q)
  have x : FiniteJetBound 3 P (fun q : State=>q.1.1) p :=
    FiniteJetBound.linear X (xnorm.trans P1) (((norm_fst_le p.1).trans (norm_fst_le p)).trans hp) 3
  have u : FiniteJetBound 3 J (fun q=>(U q).1) p :=
    unit_image_jet j (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_fst_le q))
  have v : FiniteJetBound 3 J (fun q=>(U q).2) p :=
    unit_image_jet j (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_snd_le q))
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have zero : FiniteJetBound 3 (ν*J) (fun _ : State=>(0:ℝ)) p :=
    FiniteJetBound.const _ (by simp; positivity) 3 p
  have base := b.prodMk zero
  have a := (x.mul u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two,max_eq_right P0,max_eq_right J0,show (2:ℝ)^3=8 by norm_num] at a
  have c := (u.mul u).smul ν
  rw [abs_of_nonneg ν0,max_eq_right J0,show (2:ℝ)^3=8 by norm_num] at c
  have c' := c.mono le_rfl (show ν*(8*J*J)≤8*J by
    have l := mul_le_mul ν1 J1 J0 zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right l (show 0≤8*J by positivity)])
  have height := ((v.sub a).sub c').mono le_rfl (show J+2*(8*P*J)+8*J≤(16*P+9)*J by ring_nf; rfl)
  have le : ν*J≤(16*P+9)*J := by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg (show 0≤16*P by positivity) J0,J0]
  refine ⟨((base.mono le_rfl le).prodMk height).congr_eventuallyEq (Eventually.of_forall fun q=>?_),
    base.congr_eventuallyEq (Eventually.of_forall fun q=>?_)⟩
  · apply Prod.ext
    · apply Prod.ext <;> dsimp [scaledDividedMap,U] <;> ring
    · dsimp [scaledDividedMap,U]
      ring
  · apply Prod.ext <;> dsimp [scaledDividedMap,U] <;> ring


/-- Third state jet bounds control the full bilinear Hessian
on the convex open RK input box. -/
theorem third_jet_hessian_lip_on_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {P C : ℝ}
    (jet : ∀ p, ‖p‖<P → FiniteJetBound 3 C f p) :
    ∀ p q, ‖p‖<P → ‖q‖<P → ‖iteratedFDeriv ℝ 2 f p-iteratedFDeriv ℝ 2 f q‖≤C*‖p-q‖ := by
  intro p q hp hq
  exact (convex_ball (0:E) P).norm_image_sub_le_of_norm_fderiv_le
    (f:=iteratedFDeriv ℝ 2 f)
    (fun x hx=>((jet x (by simpa using hx)).regular.iteratedFDeriv_right (m:=1) (i:=2) (by decide)).differentiableAt (by decide))
    (fun x hx=>by rw [norm_fderiv_iteratedFDeriv]; exact (jet x (by simpa using hx)).bound 3 le_rfl)
    (show q∈ball 0 P by simpa using hq) (show p∈ball 0 P by simpa using hp)

/-- The bound is uniform over every piece of the verified family,
and over the actual two signed and oriented RK branches. Its state
derivatives include detuning and divided height; ν is held fixed. -/
theorem uniform_family_scaled_divided_increment_third_jet (F : Family) {P : ℝ} (P1 : 1≤P) :
    ∃ H>0, ∃ C>0, ∃ Cs>0, ∀ (θ : F.Param) (w : Wing) (ν h : ℝ),
      ν∈Icc 0 1 → h∈Ioc 0 H → ∀ p : State, ‖p‖<P →
      FiniteJetBound 3 (C*h) (fun q=>scaledDividedMap (oriented (F.atParam θ) w) ν (w.sign*h) q-q) p ∧
      FiniteJetBound 3 (ν*Cs*h) (fun q=>(scaledDividedMap (oriented (F.atParam θ) w) ν (w.sign*h) q).1-q.1) p := by
  classical
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have data (i : Fin F.pieces) := uniform_scaled_stage_output_third_jet (F.stages i) P Bt P1 Bt1
  choose Hi Hip Ci Ci1 ji using data
  let C := 1+∑ i : Fin F.pieces,Ci i
  have Cp : 0<C := by
    have z : 0≤∑ i : Fin F.pieces,Ci i := Finset.sum_nonneg fun i _=>zero_le_one.trans (Ci1 i)
    unfold C
    linarith only [z]
  have Cge (i : Fin F.pieces) : Ci i≤C := by
    have t := Finset.single_le_sum (f:=Ci) (fun i _=>zero_le_one.trans (Ci1 i)) (Finset.mem_univ i)
    unfold C
    linarith only [t]
  have nonempty : (Finset.univ.image Hi).Nonempty := ⟨Hi ⟨0,F.inhabitedPieces⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let Hmin := (Finset.univ.image Hi).min' nonempty
  have Hminp : 0<Hmin := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image Hi) nonempty)
    unfold Hmin
    rw [←eq]
    exact Hip i
  let H := min Hmin (1/C)
  refine ⟨H,lt_min Hminp (by positivity),(16*P+9)*C,by positivity,C,Cp,?_⟩
  intro θ w ν h hn hh p pb
  have ords := tables θ
  have ord : orderTwo (oriented (F.atParam θ) w) := by cases w <;> first | exact ords.1 | exact ords.2.2.2.1
  have row : A06.RowBound (oriented (F.atParam θ) w).1 Bt := by cases w <;> first | exact ords.2.1 | exact ords.2.2.2.2.1
  have wt : ∑ i, |(oriented (F.atParam θ) w).2.1 i|≤Bt := by cases w <;> exact ords.2.2.1
  have τabs : |w.sign*h|=h := by rw [abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],one_mul,abs_of_pos hh.1]
  have hi : h≤Hi θ.1 := (hh.2.trans (min_le_left ..)).trans
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨θ.1,Finset.mem_univ _,rfl⟩))
  have hC : C*h≤1 := by
    have e := (le_div_iff₀ Cp).mp (hh.2.trans (min_le_right ..))
    linarith only [e]
  have j := ji θ.1 (oriented (F.atParam θ) w) ν (w.sign*h)
    (table_norm_of_rows (zero_le_one.trans Bt1) ord row wt) hn (by rw [τabs]; exact hi) p pb.le
  rw [τabs] at j
  have j' := j.mono le_rfl (show h*Ci θ.1≤C*h by
    rw [mul_comm C h]
    exact mul_le_mul_of_nonneg_left (Cge _) hh.1.le)
  have e := scaled_divided_increment_third_jet hn.1 hn.2 P1 pb.le hC j'
  exact ⟨e.1.mono le_rfl (le_of_eq (by ring)),e.2.mono le_rfl (le_of_eq (by ring))⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

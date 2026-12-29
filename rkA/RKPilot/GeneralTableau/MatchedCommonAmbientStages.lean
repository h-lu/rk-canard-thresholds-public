module
public import RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! Off-reference physical stage geometry. The scaled stage unknowns
are affine increments from the physical input, not stages of the
nonlinearly divided vector field. This representation removes the
apparent division by ν in the endpoint and in its state derivatives. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def scaledStageRate (ν : ℝ) (p : State) (u : Plane) : Plane :=
  (2*p.1.1*u.1+ν*u.1^2-p.2-u.2,p.1.1+ν*u.1-ν*p.1.2)

def scaledStageOutput {n : ℕ} (T : Table n) (ν τ : ℝ) (p : State) : Plane :=
  stepOutput T.2.1 (scaledStageRate ν p) τ 0
    (boxStages T (scaledStageRate ν p) 1 τ 0)

def scaledDividedMap {n : ℕ} (T : Table n) (ν τ : ℝ) (p : State) : State :=
  let u := scaledStageOutput T ν τ p
  ((p.1.1+ν*u.1,p.1.2),p.2+u.2-2*p.1.1*u.1-ν*u.1^2)

theorem scaled_stage_physical_rate {ρ : Radii} {φ : ℝ→ℝ} {ν : ℝ} {p : State}
    (curve : φ p.1.1=p.1.1^2) (u : Plane) :
    vector (canonicalDatum ρ) ν (ν*p.1.2) (chartInput φ ν p.2 p.1+ν • u)=
      ν • scaledStageRate ν p u := by
  rw [canonical_vector]
  unfold chartInput liftHeight scaledStageRate
  rw [curve]
  apply Prod.ext <;> simp [smul_eq_mul]; ring

/-- All polynomial bounds on the scaled stage equation are independent
of the radius. The fixed combined ball controls both initial state
and stage variations. -/
theorem uniform_scaled_stage_rates (P : ℝ) (P1 : 1≤P) :
    ∃ K≥(1:ℝ), ∀ ν∈Icc (0:ℝ) 1,
      (∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K) ∧
      (∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
        ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖) ∧
      ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2) := by
  let F := fun a : ℝ×State×Plane => scaledStageRate a.1 a.2.1 a.2.2
  have reg : ContDiff ℝ ω F := by unfold F scaledStageRate; fun_prop
  obtain ⟨K,K1,jet⟩ := compact_finite_jet_bound (f:=F) (isCompact_closedBall (0:ℝ×State×Plane) (P+1))
    (fun _ _=>(reg.of_le (by simp)).contDiffAt) 2
  refine ⟨K,K1,fun ν hn=>?_⟩
  have inside (p : State) (hp : ‖p‖≤P+1) (u : Plane) (hu : ‖u‖≤1) :
      (ν,p,u)∈closedBall (0:ℝ×State×Plane) (P+1) := by
    rw [mem_closedBall,dist_zero_right,norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,abs_of_nonneg hn.1]
    exact ⟨hn.2.trans (by linarith),hp,hu.trans (by linarith)⟩
  refine ⟨fun p hp u hu=>(jet _ (inside p hp u hu)).value,?_,?_⟩
  · intro p q hp hq u v hu hv
    have e := (convex_closedBall (0:ℝ×State×Plane) (P+1)).norm_image_sub_le_of_norm_fderiv_le
      (fun a _=>reg.differentiable (by decide) a)
      (fun a ha=>by rw [←norm_iteratedFDeriv_one]; exact (jet a ha).bound 1 (by decide))
      (inside q hq v hv) (inside p hp u hu)
    change ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*‖((ν,p,u):ℝ×State×Plane)-(ν,q,v)‖ at e
    rw [show ((ν,p,u):ℝ×State×Plane)-(ν,q,v)=(0,p-q,u-v) by apply Prod.ext <;> simp] at e
    simpa [Prod.norm_def] using e
  · unfold scaledStageRate
    fun_prop

set_option maxHeartbeats 1200000 in
/-- Uniform state germ, value and derivative bounds for the scaled
increment. These estimates depend on a row/weight bound, not on
the number of stages. -/
theorem scaled_stage_output_regular {n : ℕ} {T : Table n} {ν τ P K Bt : ℝ}
    (_P1 : 1≤P) (K1 : 1≤K) (Bt1 : 1≤Bt) (small : |τ| *Bt*K≤1/4)
    (row : A06.RowBound T.1 Bt) (weight : ∑ i, |T.2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2)) :
    ∀ p : State, ‖p‖≤P →
      ContDiffAt ℝ ω (scaledStageOutput T ν τ) p ∧
        ‖scaledStageOutput T ν τ p‖≤|τ| *Bt*K ∧
        ‖fderiv ℝ (scaledStageOutput T ν τ) p‖≤2*|τ| *Bt*K := by
  have K0 := zero_le_one.trans K1
  have Bt0 := zero_le_one.trans Bt1
  let S := fun p => boxStages T (scaledStageRate ν p) 1 τ 0
  have stages (p : State) (hp : ‖p‖≤P+1) :
      ‖S p‖<1 ∧ Stages T.1 (scaledStageRate ν p) τ 0 (S p) := by
    obtain ⟨s⟩ := stage_path T (scaledStageRate ν p) (d:=1) (H:=|τ|) (by norm_num) (abs_nonneg _)
      Bt1 K1 row (small.trans (by norm_num)) (by simpa using small)
      (bound p hp) (fun u v hu hv=>by
        have e := lip p p hp hp u v hu hv
        simpa using e) 0 (by norm_num)
    have e := boxStages_path s (le_rfl : |τ|≤|τ|)
    rw [show S p=s.stages τ from e]
    exact ⟨s.inside _ le_rfl,s.rows _ le_rfl⟩
  have Sreg (p : State) (hp : ‖p‖≤P) : ContDiffAt ℝ ω S p := by
    have near : ∀ᶠ q in 𝓝 p, ‖q‖≤P+1 :=
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (show ‖p‖<P+1 by linarith)).mono fun _ h=>h.le
    obtain ⟨inside,rows⟩ := stages p (by linarith)
    have h := parameter_stage_germ (T:=T) (V:=fun a : State×Plane=>scaledStageRate ν a.1 a.2) (q:=fun _=>0)
      inside rows contDiffAt_const (fun _=>reg.contDiffAt) K0 row (small.trans (by norm_num))
      (near.mono fun q hq u v hu hv=>by simpa using lip q q hq hq u v hu hv)
    exact h.1
  have outreg (p : State) (hp : ‖p‖≤P) : ContDiffAt ℝ ω (scaledStageOutput T ν τ) p := by
    unfold scaledStageOutput stepOutput
    apply contDiffAt_const.add
    exact (ContDiffAt.sum fun i _ => ((reg.contDiffAt).comp p
      (contDiffAt_id.prodMk (contDiffAt_pi.mp (Sreg p hp) i))).const_smul (T.2.1 i)).const_smul τ
  have outbd (p : State) (hp : ‖p‖≤P+1) : ‖scaledStageOutput T ν τ p‖≤|τ| *Bt*K := by
    unfold scaledStageOutput stepOutput
    rw [zero_add,norm_smul,Real.norm_eq_abs]
    have e := weighted_sum T.2.1 (fun i=>scaledStageRate ν p (S p i)) weight K0
      (fun i=>bound p hp _ ((norm_le_pi_norm _ i).trans (stages p hp).1.le))
    exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans_eq (by ring)
  have Sl (p q : State) (hp : ‖p‖≤P+1) (hq : ‖q‖≤P+1) :
      ‖S p-S q‖≤2*|τ| *Bt*K*‖p-q‖ := by
    let e := ‖S p-S q‖
    have tr (i : Fin n) :
        ‖scaledStageRate ν p (S p i)-scaledStageRate ν q (S q i)‖≤K*(‖p-q‖+e) := by
      have b := lip p q hp hq _ _ ((norm_le_pi_norm _ i).trans (stages p hp).1.le)
        ((norm_le_pi_norm _ i).trans (stages q hq).1.le)
      refine b.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) K0)
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact (norm_le_pi_norm (S p-S q) i).trans (le_add_of_nonneg_left (norm_nonneg _))
    have d : e≤|τ| *Bt*K*(‖p-q‖+e) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      change ‖S p i-S q i‖≤_
      rw [(stages p hp).2 i,(stages q hq).2 i,zero_add,zero_add,←smul_sub,norm_smul,Real.norm_eq_abs,
        ←Finset.sum_sub_distrib]
      simp_rw [←smul_sub]
      exact (mul_le_mul_of_nonneg_left
        (weighted_sum _ _ (row i) (by positivity : 0≤K*(‖p-q‖+e)) tr) (abs_nonneg _)).trans_eq (by ring)
    nlinarith only [d,mul_le_mul_of_nonneg_right (small.trans (by norm_num : (1:ℝ)/4≤1/2)) (norm_nonneg (S p-S q))]
  have ol (p q : State) (hp : ‖p‖≤P+1) (hq : ‖q‖≤P+1) :
      ‖scaledStageOutput T ν τ p-scaledStageOutput T ν τ q‖≤2*|τ| *Bt*K*‖p-q‖ := by
    have s : ‖S p-S q‖≤‖p-q‖ := (Sl p q hp hq).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right small (norm_nonneg (p-q)),norm_nonneg (p-q)])
    have tr (i : Fin n) :
        ‖scaledStageRate ν p (S p i)-scaledStageRate ν q (S q i)‖≤K*‖p-q‖ :=
      (lip p q hp hq _ _ ((norm_le_pi_norm _ i).trans (stages p hp).1.le)
        ((norm_le_pi_norm _ i).trans (stages q hq).1.le)).trans
        (mul_le_mul_of_nonneg_left (max_le le_rfl ((norm_le_pi_norm (S p-S q) i).trans s)) K0)
    unfold scaledStageOutput stepOutput
    rw [zero_add,zero_add,←smul_sub,←Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs]
    simp_rw [←smul_sub]
    have b := mul_le_mul_of_nonneg_left (weighted_sum _ _ weight (by positivity : 0≤K*‖p-q‖) tr) (abs_nonneg τ)
    exact b.trans (by nlinarith only [mul_nonneg (abs_nonneg τ) (mul_nonneg Bt0 (mul_nonneg K0 (norm_nonneg (p-q))))])
  intro p hp
  refine ⟨outreg p hp,outbd p (by linarith),?_⟩
  let C : NNReal := ⟨2*|τ| *Bt*K,by positivity⟩
  have nh : closedBall (0:State) (P+1)∈𝓝 p := by
    have h : p∈ball (0:State) (P+1) := by rw [mem_ball,dist_zero_right]; linarith
    exact mem_of_superset (isOpen_ball.mem_nhds h) ball_subset_closedBall
  have l : LipschitzOnWith C (scaledStageOutput T ν τ) (closedBall 0 (P+1)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact ol x y (by simpa using hx) (by simpa using hy)
  exact norm_fderiv_le_of_lipschitzOn ℝ nh l

/-- Literal affine rescaling of the genuine stages on the original
physical box. The stage path in that box has not been exchanged for
a different branch. -/
theorem scaled_stage_original_branch {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ}
    {ν h d K Bt Kphy : ℝ} {w : Wing} {p : State}
    (νp : 0<ν) (hp : 0≤h) (dp : 0<d) (K1 : 1≤K) (Bt1 : 1≤Bt)
    (Kphy0 : 0≤Kphy) (room : ‖chartInput φ ν p.2 p.1‖≤3*d/4) (νroom : ν≤d/8)
    (curve : φ p.1.1=p.1.1^2)
    (outcurve : ∀ x, |x-p.1.1|≤ν*h*Bt*K → φ x=x^2)
    (small : h*Bt*K≤1/4) (smallphy : h*Bt*Kphy≤1/2)
    (row : A06.RowBound (oriented T w).1 Bt) (weight : ∑ i, |(oriented T w).2.1 i|≤Bt)
    (bound : ∀ u, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ u v, ‖u‖≤1 → ‖v‖≤1 → ‖scaledStageRate ν p u-scaledStageRate ν p v‖≤K*‖u-v‖)
    (physLip : ∀ a b, ‖a‖≤d → ‖b‖≤d →
      ‖vector (canonicalDatum ρ) ν (ν*p.1.2) a-vector (canonicalDatum ρ) ν (ν*p.1.2) b‖≤Kphy*‖a-b‖) :
    originalMap T (canonicalDatum ρ) φ w d ν h p=scaledDividedMap (oriented T w) ν (w.sign*h) p ∧
      branch (oriented T w) (vector (canonicalDatum ρ) ν (ν*p.1.2)) (ball 0 d)
        w.sign h (chartInput φ ν p.2 p.1)
        (chartOutput (oriented T w) (canonicalDatum ρ) φ d ν (w.sign*h) p.2 p.1) := by
  let A := oriented T w
  let V := vector (canonicalDatum ρ) ν (ν*p.1.2)
  let q := chartInput φ ν p.2 p.1
  let F := scaledStageRate ν p
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  let τ := w.sign*h
  have ht : |τ|≤h := by rw [show τ=w.sign*h from rfl,abs_mul,sg,one_mul,abs_of_nonneg hp]
  obtain ⟨s⟩ := stage_path A F (d:=1) (H:=h) (by norm_num) hp Bt1 K1 row
    (small.trans (by norm_num)) (by simpa using small) bound lip 0 (by norm_num)
  let r := fun t i=>q+ν • s.stages t i
  have R (u : Plane) : V (q+ν • u)=ν • F u := scaled_stage_physical_rate curve u
  have rows (t : ℝ) (ht : |t|≤h) : Stages A.1 V t q (r t) := by
    intro i
    have e := s.rows t ht i
    unfold r
    simp only [R,smul_smul]
    rw [show s.stages t i=t • ∑ j,A.1 i j • F (s.stages t j) by simpa using e]
    congr 1
    rw [smul_smul,Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [smul_smul]
    ring_nf
  have inner (t : ℝ) (ht : |t|≤h) : ‖r t‖<d := by
    apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0≤7*d/8)).mpr (fun i=>?_)) (by linarith)
    calc ‖r t i‖≤‖q‖+‖ν • s.stages t i‖ := norm_add_le ..
      _≤3*d/4+ν*1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos νp]
        exact add_le_add room (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (s.inside t ht).le) νp.le)
      _≤_ := by linarith
  have uniq (t : ℝ) (ht : |t|≤h) (u : Fin n→Plane) (hu : ‖u‖≤d)
      (eq : Stages A.1 V t q u) : u=r t := by
    have con := update_contraction (p:=(t,q)) Kphy0 row physLip
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (zero_le_one.trans Bt1)) Kphy0).trans smallphy)
      hu (inner t ht).le
    rw [show stageUpdate A.1 V (t,q) u=u from (funext eq).symm,
      show stageUpdate A.1 V (t,q) (r t)=r t from (funext (rows t ht)).symm] at con
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [con]))
  have path : StagePath A V d h Bt q := by
    refine ⟨r,?_,rows,inner,uniq,?_⟩
    · apply continuousOn_pi.mpr
      intro i
      exact continuousOn_const.add (((continuous_apply i).comp_continuousOn s.continuous).const_smul ν)
    · intro t ht i
      change ‖q+ν • s.stages t i-q‖≤_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos νp]
      have e := s.travel t ht i
      rw [sub_zero] at e
      have b := R 0
      rw [smul_zero,add_zero] at b
      rw [b,norm_smul,Real.norm_eq_abs,abs_of_pos νp]
      exact (mul_le_mul_of_nonneg_left e νp.le).trans_eq (by ring)
  have outEq : chartOutput A (canonicalDatum ρ) φ d ν τ p.2 p.1=
      q+ν • scaledStageOutput A ν τ p := by
    unfold chartOutput chartStages scaledStageOutput
    rw [boxStages_path path ht,boxStages_path s ht,←path.unique τ ht (r τ) (inner τ ht).le (rows τ ht)]
    unfold stepOutput
    change q+τ • (∑ j,A.2.1 j • V (q+ν • s.stages τ j))=
      q+ν • (0+τ • ∑ j,A.2.1 j • F (s.stages τ j))
    simp only [R,zero_add,Finset.smul_sum,smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show τ*(A.2.1 j*ν)=ν*(τ*A.2.1 j) by ring]
  have br := (path.branch_iff sg hp le_rfl (chartOutput A (canonicalDatum ρ) φ d ν τ p.2 p.1)).mpr (by
    unfold StagePath.out chartOutput chartStages
    rw [boxStages_path path ht])
  refine ⟨?_,br⟩
  have bd : ‖scaledStageOutput A ν τ p‖≤h*Bt*K := by
    unfold scaledStageOutput
    rw [boxStages_path s ht]
    have e := s.output_bound ht (zero_le_one.trans K1) weight bound
    rw [sub_zero] at e
    change ‖stepOutput A.2.1 F τ 0 (s.stages τ)‖≤_ at e
    exact (e.trans (mul_le_mul_of_nonneg_right ht (by positivity))).trans_eq (by ring)
  have xbd : |(q+ν • scaledStageOutput A ν τ p).1-p.1.1|≤ν*h*Bt*K := by
    change |p.1.1+ν*(scaledStageOutput A ν τ p).1-p.1.1|≤_
    rw [add_sub_cancel_left,abs_mul,abs_of_pos νp]
    exact (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans bd) νp.le).trans_eq (by ring)
  unfold originalMap dividedEndpoint scaledDividedMap
  rw [outEq]
  apply Prod.ext
  · rfl
  · unfold dividedHeight
    rw [outcurve _ xbd]
    dsimp [q,chartInput,liftHeight]
    rw [curve]
    field_simp [νp.ne']
    ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

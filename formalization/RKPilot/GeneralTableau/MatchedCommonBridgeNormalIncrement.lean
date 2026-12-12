module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedFixedGraphSlope
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! The physical affine RK increments at the canonical fold,
now on the inner tube (not the exterior completion).
The normal stage chord has a weighted value and directional
first jet, retaining the vanishing normal coefficient at x=0.
This gives the order-h damping and the small inner forcing
without an h/r restriction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def bridgeNormalRate (ν : ℝ) (p : State) : ℝ :=
  2*p.1.1*(p.2+1/2)-ν*p.1.2

def bridgeNormalChord (x : ℝ) : Plane→L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ-(2*x) • ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] theorem bridge_normal_chord_apply (x : ℝ) (u : Plane) :
    bridgeNormalChord x u=u.2-2*x*u.1 := by
  simp [bridgeNormalChord,smul_apply,sub_apply]

theorem bridge_normal_rate_split (ν : ℝ) (p : State) (u : Plane) :
    bridgeNormalChord p.1.1 (scaledStageRate ν p u)=
      bridgeNormalRate ν p+2*p.1.1*bridgeNormalChord p.1.1 u+
        ν*(u.1-2*p.1.1*u.1^2) := by
  simp only [bridge_normal_chord_apply, scaledStageRate, bridgeNormalRate]
  ring

/-- The directional joint budget for the normal residual. For the
zero direction it is |x W|+ν; for the vertical direction it is
|x W|+|x|+ν, and for the horizontal column it retains |W|. -/
def bridgeDirectionalWeight (ν : ℝ) (p a : State) : ℝ :=
  |p.1.1| *|p.2+1/2|+|a.1.1| *|p.2+1/2|+|p.1.1| *|a.2|+ν

private theorem line_first_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p a : State} {f : State→E} {C : ℝ} (na : ‖a‖≤1)
    (j : FiniteJetBound 1 C f p) :
    FiniteJetBound 1 C (fun t : ℝ=>f (p+t • a)) 0 := by
  have C0 := (norm_nonneg _).trans j.value
  let line := fun t : ℝ=>p+t • a
  have lr : ContDiff ℝ 1 line := by unfold line; fun_prop
  have ld : HasDerivAt line a 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add p
  have l0 : line 0=p := by simp [line]
  have fd : HasFDerivAt f (fderiv ℝ f p) (line 0) :=
    l0.symm ▸ (j.regular.differentiableAt (by decide)).hasFDerivAt
  have d := fd.comp_hasDerivAt 0 ld
  have fder : ‖fderiv ℝ f p‖≤C := by rw [←norm_iteratedFDeriv_one]; exact j.bound 1 le_rfl
  refine firstJet_of ((show ContDiffAt ℝ 1 f (line 0) from l0.symm ▸ j.regular).comp 0 lr.contDiffAt) ?_ ?_
  · simpa [line] using j.value
  · rw [←norm_deriv_eq_norm_fderiv]
    have e : deriv (fun t=>f (line t)) 0=fderiv ℝ f p a := by
      simpa [line,Function.comp_def] using d.deriv
    change ‖deriv (fun t=>f (line t)) 0‖≤C
    rw [e]
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul fder na (norm_nonneg _) C0).trans_eq (mul_one _))

private theorem bridge_linear_coordinate_jet {p a : State} {P : ℝ}
    (P1 : 1≤P) (hp : ‖p‖≤P) (na : ‖a‖≤1) :
    FiniteJetBound 1 P (fun t : ℝ=> (p+t • a).1.1) 0 :=
  firstJet_fst (firstJet_fst (line_first_jet na (firstJet_id P1 hp)))

private theorem bridge_normal_rate_line_jet {ν P : ℝ} {p a : State}
    (ν0 : 0≤ν) (P1 : 1≤P) (hp : ‖p‖≤P) (na : ‖a‖≤1) :
    FiniteJetBound 1 ((P+2)*bridgeDirectionalWeight ν p a)
      (fun t : ℝ=>bridgeNormalRate ν (p+t • a)) 0 := by
  let W := p.2+1/2
  let M := bridgeDirectionalWeight ν p a
  have P0 := zero_le_one.trans P1
  have M0 : 0≤M := by unfold M bridgeDirectionalWeight; positivity
  have aL : |a.1.2|≤1 := (norm_snd_le a.1).trans ((norm_fst_le a).trans na)
  have pL : |p.1.2|≤P := (norm_snd_le p.1).trans ((norm_fst_le p).trans hp)
  have reg : ContDiffAt ℝ 1 (fun t : ℝ=>bridgeNormalRate ν (p+t • a)) 0 := by unfold bridgeNormalRate; fun_prop
  refine firstJet_of reg ?_ ?_
  · simp only [zero_smul,add_zero,Real.norm_eq_abs]
    change |2*p.1.1*W-ν*p.1.2|≤(P+2)*M
    have b := abs_sub (2*p.1.1*W) (ν*p.1.2)
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_of_nonneg ν0] at b
    have l := mul_le_mul_of_nonneg_left pL ν0
    have mm : 2*|p.1.1| *|W|+ν*P≤(P+2)*M := by
      unfold M bridgeDirectionalWeight
      nlinarith only [mul_nonneg P0 (show 0≤|p.1.1| *|W|+|a.1.1| *|W|+|p.1.1| *|a.2| by positivity),
        mul_nonneg (show (0:ℝ)≤2 by norm_num) (show 0≤|a.1.1| *|W|+|p.1.1| *|a.2|+ν by positivity)]
    exact b.trans (by linarith only [l,mm])
  · have dx := ((hasDerivAt_id (0:ℝ)).mul_const a.1.1).const_add p.1.1
    have dv := (((hasDerivAt_id (0:ℝ)).mul_const a.2).const_add p.2).add_const (1/2)
    have dl := ((hasDerivAt_id (0:ℝ)).mul_const a.1.2).const_add p.1.2
    have d := ((dx.mul dv).const_mul 2).sub (dl.const_mul ν)
    have eq : HasDerivAt (fun t : ℝ=>bridgeNormalRate ν (p+t • a))
        (2*a.1.1*W+2*p.1.1*a.2-ν*a.1.2) 0 := by
      convert d using 1
      · funext t
        dsimp [bridgeNormalRate]
        ring
      · dsimp [W]; ring
    rw [←norm_deriv_eq_norm_fderiv,eq.deriv,Real.norm_eq_abs]
    have b := abs_add_le (2*a.1.1*W) (2*p.1.1*a.2)
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] at b
    have l := abs_sub (2*a.1.1*W+2*p.1.1*a.2) (ν*a.1.2)
    rw [abs_mul ν a.1.2,abs_of_nonneg ν0] at l
    have c := mul_le_mul_of_nonneg_left aL ν0
    have mm : 2*|a.1.1| *|W|+2*|p.1.1| *|a.2|+ν≤(P+2)*M := by
      unfold M bridgeDirectionalWeight
      nlinarith only [mul_nonneg P0 (show 0≤|p.1.1| *|W|+|a.1.1| *|W|+|p.1.1| *|a.2|+ν by positivity),
        mul_nonneg (show (0:ℝ)≤2 by norm_num) (show 0≤|p.1.1| *|W| by positivity),ν0]
    linarith only [b,l,c,mm]

def bridgeNormalStageBudget (P Bt J : ℝ) : ℝ :=
  2*Bt*(P+2+(1+8*P)*J)

def bridgeNormalRemainderBudget (P Bt J : ℝ) : ℝ :=
  Bt*(4*P*bridgeNormalStageBudget P Bt J+(1+8*P)*J)+2*J^2

set_option maxHeartbeats 5000000 in
/-- The normal chord of the actual stage equations supplies the
small directional remainder at the fold, including the vertical
column. Unlike a bare O(h²) derivative estimate, the coefficient
of that column vanishes with |x|+ν on the centered tube. -/
theorem canonical_bridge_normal_remainder_line {n : ℕ} {T : Table n}
    {ν τ h P Bt K : ℝ} {p a : State}
    (ν0 : 0≤ν) (_ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1) (τabs : |τ|=h)
    (P1 : 1≤P) (Bt1 : 1≤Bt) (K1 : 1≤K) (hp : ‖p‖≤P) (na : ‖a‖≤1)
    (small : h*Bt*K≤1/4) (smallP : h*Bt*(4*P)≤1/2)
    (ord : orderTwo T) (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2)) :
    FiniteJetBound 1 (bridgeNormalRemainderBudget P Bt (2*Bt*K)*h^2*bridgeDirectionalWeight ν p a)
      (fun t : ℝ=>(scaledDividedMap T ν τ (p+t • a)).2-
        (p+t • a).2-τ*bridgeNormalRate ν (p+t • a)) 0 := by
  let line := fun t : ℝ=>p+t • a
  let x := fun t=> (line t).1.1
  let b := fun t=>bridgeNormalRate ν (line t)
  let s := fun t=>boxStages T (scaledStageRate ν (line t)) 1 τ 0
  let d := fun i t=>bridgeNormalChord (x t) (s t i)
  let U := fun t=>scaledStageOutput T ν τ (line t)
  let J := 2*Bt*K
  let M := bridgeDirectionalWeight ν p a
  let Cq := (1+8*P)*J
  let Cs := bridgeNormalStageBudget P Bt J
  let R := fun i t=>ν*((s t i).1-2*x t*(s t i).1^2)
  have P0 := zero_le_one.trans P1
  have B0 := zero_le_one.trans Bt1
  have K0 := zero_le_one.trans K1
  have J0 : 0≤J := by positivity
  have J1 : J*h≤1 := by dsimp [J]; linarith only [small]
  have M0 : 0≤M := by unfold M bridgeDirectionalWeight; positivity
  have νM : ν≤M := by unfold M bridgeDirectionalWeight; nlinarith only [show 0≤|p.1.1| *|p.2+1/2|+|a.1.1| *|p.2+1/2|+|p.1.1| *|a.2| by positivity]
  have Cq0 : 0≤Cq := by positivity
  have Cs0 : 0≤Cs := by unfold Cs bridgeNormalStageBudget; positivity
  have lr : Continuous line := by unfold line; fun_prop
  have st := scaled_stage_selector_first_jet (T:=T) P1 K1 Bt1 (by rw [τabs]; exact small)
    row wt bound lip reg p hp
  have rows : ∀ᶠ t in 𝓝 (0:ℝ), Stages T.1 (scaledStageRate ν (line t)) τ 0 (s t) := by
    have e := lr.continuousAt (x:=0)
    have l0 : line 0=p := by simp [line]
    exact e.eventually (l0.symm ▸ st.1)
  have sj (i : Fin n) : FiniteJetBound 1 (J*h) (fun t=>s t i) (0:ℝ) := by
    have a := line_first_jet na (unit_image_jet st.2 (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Plane) i)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_le_pi_norm q i)))
    refine a.mono le_rfl ?_
    rw [τabs]; unfold J; ring_nf; rfl
  have xj : FiniteJetBound 1 P x (0:ℝ) := bridge_linear_coordinate_jet P1 hp na
  have bj : FiniteJetBound 1 ((P+2)*M) b (0:ℝ) := bridge_normal_rate_line_jet ν0 P1 hp na
  have rj (i : Fin n) : FiniteJetBound 1 (ν*Cq*h) (R i) (0:ℝ) := by
    have u := firstJet_fst (sj i)
    have sq := u.mul u
    rw [pow_one,max_eq_right (show 0≤J*h by positivity)] at sq
    have a := (xj.mul sq).smul (2:ℝ)
    rw [abs_of_nonneg zero_le_two,pow_one,max_eq_right P0,max_eq_right (show 0≤2*(J*h)*(J*h) by positivity)] at a
    have e := ((u.sub a).smul ν)
    rw [abs_of_nonneg ν0] at e
    refine (e.mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun t=>?_ )
    · unfold Cq
      nlinarith only [mul_le_mul_of_nonneg_right J1 (show 0≤ν*8*P*J*h by positivity)]
    · dsimp [R]; ring
  have dreg (i : Fin n) : ContDiffAt ℝ 1 (d i) 0 := by
    have a := (firstJet_snd (sj i)).regular
    have c := (firstJet_fst (sj i)).regular
    exact (a.sub (((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ=>(2:ℝ)) 0).mul xj.regular).mul c)).congr_of_eventuallyEq (Eventually.of_forall fun t=>by simp [d])
  let sizes := insert (0:ℝ) (range fun i : Fin n=>max ‖d i 0‖ ‖fderiv ℝ (d i) 0‖)
  let m := sSup sizes
  have sizesBd : BddAbove sizes := ((Set.finite_range _).insert 0).bddAbove
  have sizesNe : sizes.Nonempty := ⟨0,mem_insert ..⟩
  have m0 : 0≤m := le_csSup sizesBd (mem_insert ..)
  have dj0 (i : Fin n) : FiniteJetBound 1 m (d i) 0 := by
    have e : max ‖d i 0‖ ‖fderiv ℝ (d i) 0‖≤m := le_csSup sizesBd (mem_insert_of_mem _ (mem_range_self i))
    exact firstJet_of (dreg i) ((le_max_left ..).trans e) ((le_max_right ..).trans e)
  have rowEq (t : ℝ) (ht : Stages T.1 (scaledStageRate ν (line t)) τ 0 (s t)) (i : Fin n) :
      d i t=τ • (∑ j,T.1 i j • (b t+(2*x t*d j t+R j t))) := by
    have e := ht i
    change s t i=0+τ • (∑ j,T.1 i j • scaledStageRate ν (line t) (s t j)) at e
    unfold d
    rw [e,zero_add,map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul,bridge_normal_rate_split]
    dsimp [b,R,x]
    congr 1
    ring
  have xp (i : Fin n) {D : ℝ} (j : FiniteJetBound 1 D (d i) 0) :
      FiniteJetBound 1 (4*P*D) (fun t=>2*x t*d i t) 0 := by
    have D0 := (norm_nonneg _).trans j.value
    have e := (xj.mul j).smul (2:ℝ)
    rw [abs_of_nonneg zero_le_two,pow_one,max_eq_right P0,max_eq_right D0] at e
    refine (e.mono le_rfl (le_of_eq (by ring))).congr_eventuallyEq (Eventually.of_forall fun t=>?_ )
    simp only [smul_eq_mul]; ring
  have each (i : Fin n) : FiniteJetBound 1 (h*Bt*((P+2+Cq)*M+4*P*m)) (d i) 0 := by
    have part (j : Fin n) : FiniteJetBound 1 ((P+2)*M+(4*P*m+ν*Cq*h))
        (fun t=>b t+(2*x t*d j t+R j t)) 0 := bj.add ((xp j (dj0 j)).add (rj j))
    have e := (weighted_first_jet (by positivity : 0≤(P+2)*M+(4*P*m+ν*Cq*h)) (row i) part).smul τ
    rw [τabs] at e
    refine (e.mono le_rfl ?_).congr_eventuallyEq (rows.mono fun t ht=>(rowEq t ht i).symm)
    have a := mul_le_mul_of_nonneg_right νM (show 0≤h*Bt*Cq*h by positivity)
    have b := mul_le_mul_of_nonneg_right h1 (show 0≤h*Bt*Cq*M by positivity)
    nlinarith only [a,b]
  have supbd : m≤h*Bt*((P+2+Cq)*M+4*P*m) := by
    apply csSup_le sizesNe
    intro k hk
    rcases hk with eq|hk
    · rw [show k=0 from eq]; positivity
    · obtain ⟨i,rfl⟩ := hk
      have v := each i
      have der : ‖fderiv ℝ (d i) 0‖≤h*Bt*((P+2+Cq)*M+4*P*m) := by rw [←norm_iteratedFDeriv_one]; exact v.bound 1 le_rfl
      exact max_le v.value der
  have mbd : m≤Cs*h*M := by
    have a := mul_le_mul_of_nonneg_right smallP m0
    unfold Cs bridgeNormalStageBudget Cq at *
    nlinarith only [supbd,a]
  have dj (i : Fin n) := (dj0 i).mono le_rfl mbd
  have part (i : Fin n) : FiniteJetBound 1 ((4*P*Cs+Cq)*h*M)
      (fun t=>2*x t*d i t+R i t) 0 := by
    refine ((xp i (dj i)).add (rj i)).mono le_rfl ?_
    nlinarith only [mul_le_mul_of_nonneg_right νM (show 0≤Cq*h by positivity)]
  have out := (weighted_first_jet (show 0≤(4*P*Cs+Cq)*h*M by positivity) wt part).smul τ
  rw [τabs] at out
  obtain ⟨ur,uv,ud⟩ := scaled_stage_output_regular (T:=T) P1 K1 Bt1 (by rw [τabs]; exact small) row wt bound lip reg p hp
  have ujet : FiniteJetBound 1 (J*h) U (0:ℝ) := by
    have e : FiniteJetBound 1 (2*|τ| *Bt*K) (scaledStageOutput T ν τ) p :=
      firstJet_of (ur.of_le (by decide)) (uv.trans (by nlinarith only [show 0≤|τ| *Bt*K by positivity])) ud
    exact (line_first_jet na e).mono le_rfl (le_of_eq (by rw [τabs]; unfold J; ring))
  have u := firstJet_fst ujet
  have sq := (u.mul u).smul ν
  rw [abs_of_nonneg ν0,pow_one,max_eq_right (show 0≤J*h by positivity)] at sq
  refine ((out.sub sq).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun t=>?_)
  · unfold bridgeNormalRemainderBudget
    have e := mul_le_mul_of_nonneg_right νM (show 0≤2*J^2*h^2 by positivity)
    unfold Cs Cq
    nlinarith only [e]
  · have sumEq : bridgeNormalChord (x t) (U t)=
        τ*b t+τ • (∑ i,T.2.1 i • (2*x t*d i t+R i t)) := by
      unfold U scaledStageOutput stepOutput
      rw [zero_add,map_smul,map_sum]
      have eq : ∑ i,T.2.1 i • bridgeNormalChord (x t) (scaledStageRate ν (line t) (s t i))=
          b t+∑ i,T.2.1 i • (2*x t*d i t+R i t) := by
        calc
          _=∑ i,T.2.1 i • (b t+(2*x t*d i t+R i t)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [bridge_normal_rate_split]
            dsimp [b,R,d,x]
            congr 1
            ring
          _=_ := by simp_rw [smul_add]; rw [Finset.sum_add_distrib,←Finset.sum_smul,ord.2.1,one_smul]
      simp_rw [map_smul]
      change τ • (∑ i,T.2.1 i • bridgeNormalChord (x t) (scaledStageRate ν (line t) (s t i)))=_
      rw [eq,smul_add]
      rfl
    change _=(scaledDividedMap T ν τ (line t)).2-(line t).2-τ*b t
    have v : (scaledDividedMap T ν τ (line t)).2-(line t).2=
        bridgeNormalChord (x t) (U t)-ν*(U t).1^2 := by simp only [scaledDividedMap,bridge_normal_chord_apply,U,x]; ring
    rw [v,sumEq]
    simp only [smul_eq_mul]
    ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

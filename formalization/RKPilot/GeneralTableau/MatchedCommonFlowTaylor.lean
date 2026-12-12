module
public import RKPilot.GeneralTableau.MatchedCommonDividedTaylor

/-! State C¹ Taylor control of the actual completed time map on a
ball in the agreement buffer. The first-order variational estimates
are R10's; the time and state remainders are compared on the same
trajectories. No second variational solution or reference transport
is substituted for the ambient flow. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem local_divided_linear_jets {ν P J : ℝ} {p : State} {f : State→State}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hp : ‖p‖≤P)
    (j : FiniteJetBound 1 J f p) :
    FiniteJetBound 1 ((2+8*P)*J) (fun q=>localDividedLinear ν q (f q)) p ∧
      FiniteJetBound 1 (ν*J) (fun q=>(localDividedLinear ν q (f q)).1) p := by
  have P0 := zero_le_one.trans P1
  have J0 := (norm_nonneg _).trans j.value
  have idj := firstJet_id P1 hp
  have x := firstJet_fst (firstJet_fst idj)
  have v := firstJet_snd idj
  have ux := firstJet_fst (firstJet_fst j)
  have ul := firstJet_snd (firstJet_fst j)
  have uv := firstJet_snd j
  have a := (x.mul uv).smul (2:ℝ)
  have b := (v.mul ux).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two,max_eq_right P0,max_eq_right J0,pow_one] at a b
  have c := ul.smul ν
  rw [abs_of_nonneg ν0] at c
  have d := uv.smul (-ν)
  rw [abs_neg,abs_of_nonneg ν0] at d
  have z : FiniteJetBound 1 (ν*J) (fun _ : State=>(0:ℝ)) p :=
    FiniteJetBound.const _ (by simp; positivity) 1 p
  have base : FiniteJetBound 1 (ν*J) (fun q=>(localDividedLinear ν q (f q)).1) p :=
    d.prodMk z
  have e : ν*J≤(2+8*P)*J := by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg P0 J0,J0]
  have ht := (((ux.sub c).add a).add b).mono le_rfl (show J+ν*J+2*(2*P*J)+2*(2*P*J)≤(2+8*P)*J by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 J0])
  have full : FiniteJetBound 1 ((2+8*P)*J) (fun q=>localDividedLinear ν q (f q)) p := by
    refine ((base.mono le_rfl e).prodMk ht).congr_eventuallyEq (Eventually.of_forall fun q=>?_)
    apply Prod.ext
    · rfl
    · dsimp [localDividedLinear]
      ring
  exact ⟨full,base⟩

theorem local_divided_quadratic_jet {J : ℝ} {f : State→State} {p : State}
    (j : FiniteJetBound 1 J f p) :
    FiniteJetBound 1 (4*J^2) (fun q=>localDividedQuadratic (f q)) p := by
  have J0 := (norm_nonneg _).trans j.value
  have x := firstJet_fst (firstJet_fst j)
  have v := firstJet_snd j
  have a := (x.mul v).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two,max_eq_right J0,pow_one] at a
  have z : FiniteJetBound 1 (4*J^2) (fun _ : State=>(0:Plane)) p :=
    FiniteJetBound.const _ (by simp; positivity) 1 p
  refine (z.prodMk (a.mono le_rfl (by apply le_of_eq; ring))).congr_eventuallyEq (Eventually.of_forall fun q=>?_)
  apply Prod.ext
  · rfl
  · dsimp [localDividedQuadratic]
    ring

theorem local_divided_rate_smooth (ν : ℝ) : ContDiff ℝ ω (localDividedRate ν) := by
  unfold localDividedRate
  fun_prop

theorem local_divided_acceleration_smooth (ν : ℝ) : ContDiff ℝ ω (localDividedAcceleration ν) := by
  unfold localDividedAcceleration localDividedLinear localDividedRate
  fun_prop

theorem oriented_second_polynomial (w : Wing) (ν t : ℝ) (p : State) :
    localSecondPolynomial ν (w.sign*t) p=
      p+t • (w.sign • localDividedRate ν p)+(t^2/2) • localDividedAcceleration ν p := by
  have s : w.sign^2=1 := by cases w <;> norm_num [Wing.sign]
  unfold localSecondPolynomial
  rw [smul_smul t w.sign,mul_comm t w.sign,mul_pow,s,one_mul]

theorem oriented_flow_rate_residual (w : Wing) (ν t : ℝ) (p y : State) :
    w.sign • localDividedRate ν y-w.sign • localDividedRate ν p-t • localDividedAcceleration ν p=
      w.sign • (localDividedLinear ν p (y-p-t • (w.sign • localDividedRate ν p))+
        localDividedQuadratic (y-p)) := by
  have s : w.sign^2=1 := by cases w <;> norm_num [Wing.sign]
  apply Prod.ext
  · apply Prod.ext
    · dsimp [localDividedRate,localDividedAcceleration,localDividedLinear,localDividedQuadratic]
      ring_nf
      simp only [s,one_mul]
    · simp [localDividedRate,localDividedAcceleration,localDividedLinear,localDividedQuadratic]
  · dsimp [localDividedRate,localDividedAcceleration,localDividedLinear,localDividedQuadratic]
    ring_nf
    simp only [s,one_mul]

/-- The R10 flow's *actual* first state derivative is used in both
remainders; the field equality is needed on a neighborhood. -/
theorem local_flow_first_taylor {G : State→State} {H K ν t : ℝ} {g : State→ℝ→State}
    {w : Wing} {p : State}
    (flow : ShortAmbientFlow G H K g) (K0 : 0≤K) (Hp : 0<H)
    (tt : t∈Icc 0 H) (eq : G =ᶠ[𝓝 p] fun q=>w.sign • localDividedRate ν q) :
    FiniteJetBound 1 (2*K*t) (fun q=>g q t-q) p ∧
    FiniteJetBound 1 (3*K^2*t^2) (fun q=>g q t-q-t • (w.sign • localDividedRate ν q)) p := by
  have ht : t∈Icc (-(2*H)) (2*H) := ⟨by linarith only [tt.1,Hp],by linarith only [tt.2,Hp]⟩
  have rg := flow.regular t ht
  have rr : ContDiff ℝ 1 (fun q=>g q t-q) := rg.sub contDiff_id
  have dreg : ContDiff ℝ 1 (fun q=>w.sign • localDividedRate ν q) :=
    ((local_divided_rate_smooth ν).of_le (by simp : (1:ℕ∞ω)≤ω)).const_smul _
  have dd : HasFDerivAt (fun q=>g q t-q)
      (fderiv ℝ (fun q=>g q t) p-ContinuousLinearMap.id ℝ State) p :=
    (rg.differentiable (by decide) p).hasFDerivAt.fun_sub (hasFDerivAt_id p)
  have a := flow.travel p t ht
  have b := flow.derivative p t ht
  rw [abs_of_nonneg tt.1] at a b
  have j1 : FiniteJetBound 1 (2*K*t) (fun q=>g q t-q) p := firstJet_of rr.contDiffAt
    (a.trans (by nlinarith only [mul_nonneg K0 tt.1])) (by rw [dd.fderiv]; exact b)
  have d : HasFDerivAt (fun q=>g q t-q-t • (w.sign • localDividedRate ν q))
    (fderiv ℝ (fun q=>g q t) p-ContinuousLinearMap.id ℝ State-
      t • fderiv ℝ (fun q=>w.sign • localDividedRate ν q) p) p :=
    dd.fun_sub (((dreg.differentiable (by decide) p).hasFDerivAt).const_smul t)
  have dEq : fderiv ℝ G p=fderiv ℝ (fun q=>w.sign • localDividedRate ν q) p := eq.fderiv_eq
  have c := flow.valueEuler p t ht
  have e := flow.linearized p t ht
  rw [abs_of_nonneg tt.1,eq.eq_of_nhds] at c
  rw [abs_of_nonneg tt.1,dEq] at e
  refine ⟨j1,firstJet_of (rr.sub (dreg.const_smul t)).contDiffAt
    (c.trans (by nlinarith only [sq_nonneg K,sq_nonneg t,mul_nonneg (sq_nonneg K) (sq_nonneg t)])) ?_⟩
  rw [d.fderiv]
  exact e

/-- Integrating a time derivative with a C¹ bound on a convex state
neighborhood: use the real mean-value inequality for the value
and for differences of two solutions. This avoids any unjustified
differentiation under an integral. -/
theorem time_remainder_first_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set State} {p : State} {R A : ℝ→State→F} {C h : ℝ}
    (C0 : 0≤C) (h0 : 0≤h) (op : IsOpen B) (cv : Convex ℝ B) (hp : p∈B)
    (zero : ∀ q∈B, R 0 q=0)
    (der : ∀ q∈B, ∀ t∈Icc 0 h, HasDerivAt (fun s=>R s q) (A t q) t)
    (jets : ∀ q∈B, ∀ t∈Icc 0 h, FiniteJetBound 1 (C*t^2) (A t) q)
    (reg : ContDiffAt ℝ 1 (R h) p) :
    FiniteJetBound 1 (C*h^3) (R h) p := by
  have hmem : h∈Icc 0 h := ⟨h0,le_rfl⟩
  have zmem : (0:ℝ)∈Icc 0 h := ⟨le_rfl,h0⟩
  have fac (t : ℝ) (ht : t∈Icc 0 h) : C*t^2≤C*h^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) C0
  have val := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(der p hp t ht).hasDerivWithinAt)
    (fun t ht=>((jets p hp t ht).value).trans (fac t ht)) zmem hmem
  rw [zero p hp,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg h0] at val
  have C3 : 0≤C*h^3 := by positivity
  have lip : LipschitzOnWith ⟨C*h^3,C3⟩ (R h) B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq u hu
    have bd (t : ℝ) (ht : t∈Icc 0 h) : ‖A t q-A t u‖≤(C*h^2)*‖q-u‖ := by
      apply cv.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      · intro x hx
        exact (jets x hx t ht).regular.differentiableAt (by decide)
      · intro x hx
        rw [←norm_iteratedFDeriv_one]
        exact ((jets x hx t ht).bound 1 le_rfl).trans (fac t ht)
      · exact hu
      · exact hq
    have e := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht=>((der q hq t ht).sub (der u hu t ht)).hasDerivWithinAt)
      bd zmem hmem
    change ‖R h q-R h u-(R 0 q-R 0 u)‖≤(C*h^2*‖q-u‖)*‖h-0‖ at e
    rw [zero q hq,zero u hu,sub_self,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg h0] at e
    rw [dist_eq_norm,dist_eq_norm]
    exact e.trans_eq (by change C*h^2*‖q-u‖*h=C*h^3*‖q-u‖; ring)
  exact firstJet_of reg (val.trans_eq (by ring)) (norm_fderiv_le_of_lipschitzOn ℝ (op.mem_nhds hp) lip)

def localFlowTaylorBudget (P K : ℝ) : ℝ :=
  (2+8*P)*(3*K^2)+4*(2*K)^2

set_option maxHeartbeats 1800000 in
/-- Second order time map Taylor polynomial with first state jets.
The state neighborhood is within the physical-rate agreement
region, along the entire time segment of the completed flow. -/
theorem local_flow_second_taylor {G : State→State} {H K ν h P : ℝ} {g : State→ℝ→State}
    {w : Wing} {p : State} {B : Set State}
    (ν0 : 0≤ν) (ν1 : ν≤1) (K0 : 0≤K) (Hp : 0<H) (P1 : 1≤P)
    (flow : ShortAmbientFlow G H K g) (hh : h∈Icc 0 H)
    (op : IsOpen B) (cv : Convex ℝ B) (hp : p∈B)
    (pbd : ∀ q∈B, ‖q‖≤P)
    (agreement : ∀ q∈B, ∀ t∈Icc 0 h, G (g q t)=w.sign • localDividedRate ν (g q t)) :
    FiniteJetBound 1 (localFlowTaylorBudget P K*h^3)
      (fun q=>g q h-localSecondPolynomial ν (w.sign*h) q) p ∧
    FiniteJetBound 1 (ν*localFlowTaylorBudget P K*h^3)
      (fun q=>(g q h-localSecondPolynomial ν (w.sign*h) q).1) p := by
  let f := fun q=>w.sign • localDividedRate ν q
  let a := localDividedAcceleration ν
  let R := fun t q=>g q t-q-t • f q-(t^2/2) • a q
  let A := fun t q=>f (g q t)-f q-t • a q
  let C := localFlowTaylorBudget P K
  have C0 : 0≤C := by unfold C localFlowTaylorBudget; positivity
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have hsub (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc 0 H := ⟨ht.1,ht.2.trans hh.2⟩
  have htime (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,Hp],by linarith only [ht.2,hh.2,Hp]⟩
  have hzero : (0:ℝ)∈Icc 0 h := ⟨le_rfl,hh.1⟩
  have eq (q : State) (hq : q∈B) : G q=f q := by
    simpa only [flow.initial] using agreement q hq 0 hzero
  have der (q : State) (hq : q∈B) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>R s q) (A t q) t := by
    have d := flow.ode q t (htime t ht)
    rw [agreement q hq t ht] at d
    have e := (hasDerivAt_id t).smul_const (f q)
    have dt : HasDerivAt (fun s : ℝ=>s^2/2) t t := by
      convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
      · rfl
      · change t=(2:ℝ)*t^1*1/2
        ring
    have b := dt.smul_const (a q)
    simpa only [R,A,f,id_eq,one_smul] using ((d.sub_const q).fun_sub e).fun_sub b
  have jets (q : State) (hq : q∈B) (t : ℝ) (ht : t∈Icc 0 h) :
      FiniteJetBound 1 (C*t^2) (A t) q ∧ FiniteJetBound 1 (ν*C*t^2) (fun u=>(A t u).1) q := by
    have eqN : G =ᶠ[𝓝 q] f := (show ∀ᶠ u in 𝓝 q, u∈B from op.mem_nhds hq).mono fun u hu=>eq u hu
    obtain ⟨δ,e⟩ := local_flow_first_taylor (w:=w) flow K0 Hp (hsub t ht) eqN
    have lin := local_divided_linear_jets ν0 ν1 P1 (pbd q hq) e
    have sq := local_divided_quadratic_jet δ
    have j := (lin.1.add sq).smul w.sign
    rw [sg,one_mul] at j
    have b1 : (2+8*P)*(3*K^2*t^2)+4*(2*K*t)^2≤C*t^2 := by
      unfold C localFlowTaylorBudget
      apply le_of_eq
      ring
    have jbase := lin.2.smul w.sign
    rw [sg,one_mul] at jbase
    have b2 : ν*(3*K^2*t^2)≤ν*C*t^2 := by
      unfold C localFlowTaylorBudget
      nlinarith only [mul_nonneg (show 0≤ν*K^2*t^2 by positivity) (show 0≤19+24*P by positivity)]
    refine ⟨(j.mono le_rfl b1).congr_eventuallyEq (Eventually.of_forall fun u=>?_), 
      (jbase.mono le_rfl b2).congr_eventuallyEq (Eventually.of_forall fun u=>?_)⟩
    · exact (oriented_flow_rate_residual w ν t u (g u t)).symm
    · change w.sign • (localDividedLinear ν u (g u t-u-t • f u)).1=(A t u).1
      rw [show A t u=w.sign • (localDividedLinear ν u (g u t-u-t • f u)+
          localDividedQuadratic (g u t-u)) from oriented_flow_rate_residual w ν t u (g u t)]
      simp [localDividedQuadratic]
  have reg : ContDiff ℝ 1 (R h) := by
    dsimp only [R]
    exact ((flow.regular h (htime h ⟨hh.1,le_rfl⟩)).sub contDiff_id |>.sub
      (((local_divided_rate_smooth ν).of_le (by simp : (1:ℕ∞ω)≤ω)).const_smul w.sign |>.const_smul h)).sub
      (((local_divided_acceleration_smooth ν).of_le (by simp : (1:ℕ∞ω)≤ω)).const_smul (h^2/2))
  have zero (q : State) : R 0 q=0 := by simp [R,flow.initial]
  have j := time_remainder_first_jet C0 hh.1 op cv hp (fun q _=>zero q) der
    (fun q hq t ht=>(jets q hq t ht).1) reg.contDiffAt
  have b := time_remainder_first_jet (F:=Plane) (R:=fun t q=>(R t q).1) (A:=fun t q=>(A t q).1)
    (mul_nonneg ν0 C0) hh.1 op cv hp (fun q _=>by rw [zero q]; rfl)
    (fun q hq t ht=>((ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt t (der q hq t ht)))
    (fun q hq t ht=>(jets q hq t ht).2) reg.fst.contDiffAt
  have rEq (q : State) : R h q=g q h-localSecondPolynomial ν (w.sign*h) q := by
    rw [oriented_second_polynomial]
    unfold R f a
    abel
  exact ⟨j.congr_eventuallyEq (Eventually.of_forall rEq),b.congr_eventuallyEq (Eventually.of_forall fun q=>congrArg Prod.fst (rEq q))⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

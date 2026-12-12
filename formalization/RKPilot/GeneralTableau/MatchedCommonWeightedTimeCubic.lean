module
public import RKPilot.GeneralTableau.MatchedCommonWeightedTimeDisplacement

/-! Third-order first-jet expansion of the *actual* physical
time increment in the same affine-scaled coordinates as the
simultaneous stages. The ν-small divided displacement supplies
the refined first remainder without a formal variational flow. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def affineTimeReadback (ν : ℝ) (p q : State) : Plane :=
  let a := (q.1.1-p.1.1)/ν
  (a,q.2-p.2+2*p.1.1*a+ν*a^2)

theorem affine_time_rate_readback {ν : ℝ} {p q : State} (νp : 0<ν) :
    scaledStageRate ν p (affineTimeReadback ν p q)=(-q.2,q.1.1-ν*p.1.2) := by
  apply Prod.ext
  · dsimp [scaledStageRate,affineTimeReadback]
    ring
  · dsimp [scaledStageRate,affineTimeReadback]
    field_simp
    ring

theorem affine_time_divided_readback {ν : ℝ} {p q : State} (νp : 0<ν)
    (frozen : q.1.2=p.1.2) :
    q=((p.1.1+ν*(affineTimeReadback ν p q).1,p.1.2),
      p.2+(affineTimeReadback ν p q).2-2*p.1.1*(affineTimeReadback ν p q).1-
        ν*(affineTimeReadback ν p q).1^2) := by
  apply Prod.ext
  · apply Prod.ext
    · dsimp [affineTimeReadback]
      field_simp
      ring
    · exact frozen
  · dsimp [affineTimeReadback]
    ring

/-- Exact time derivative in the physical affine increments. -/
theorem affine_time_readback_derivative {ν t : ℝ} {w : Wing} {p : State} {y : ℝ→State}
    (νp : 0<ν) (frozen : (y t).1.2=p.1.2)
    (hd : HasDerivAt y (w.sign • localDividedRate ν (y t)) t) :
    HasDerivAt (fun s=>affineTimeReadback ν p (y s))
      (w.sign • ((-(y t).2,(y t).1.1-ν*p.1.2):Plane)) t := by
  let a := fun s=>( (y s).1.1-p.1.1)/ν
  have base : HasDerivAt (fun s=>(y s).1) (w.sign • (localDividedRate ν (y t)).1) t :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hx : HasDerivAt (fun s=>(y s).1.1) (w.sign*(-ν*(y t).2)) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t base
  have hv : HasDerivAt (fun s=>(y s).2) (w.sign*((y t).1.1-ν*(y t).1.2+2*(y t).1.1*(y t).2)) t :=
    (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have dx : HasDerivAt a (-w.sign*(y t).2) t := by
    have d := ((hx.sub_const p.1.1).div_const ν)
    apply d.congr_deriv
    change (w.sign*(-ν*(y t).2))/ν=-w.sign*(y t).2
    field_simp
  have dy : HasDerivAt (fun s=>(y s).2-p.2+2*p.1.1*a s+ν*(a s)^2)
      (w.sign*((y t).1.1-ν*p.1.2)) t := by
    have d := ((hv.sub_const p.2).add (dx.const_mul (2*p.1.1))).add ((dx.pow 2).const_mul ν)
    apply d.congr_deriv
    change w.sign*((y t).1.1-ν*(y t).1.2+2*(y t).1.1*(y t).2)+
      2*p.1.1*(-w.sign*(y t).2)+ν*(2*(a t)^1*(-w.sign*(y t).2))=_
    rw [frozen]
    dsimp [a]
    field_simp
    ring
  exact (dx.prodMk dy).congr_deriv (by apply Prod.ext <;> dsimp; ring)

def weightedAffineTimeJetBudget (P C : ℝ) : ℝ :=
  (1+4*P)*C+2*C^2

def weightedAffineTimeSecondBudget (P C J : ℝ) : ℝ :=
  (4*P+1)*C+2*J^2

def weightedAffineTimeThirdBudget (P C J Jf : ℝ) : ℝ :=
  (4*P+1)*weightedAffineTimeSecondBudget P C J+2*C*(J+Jf)

set_option maxHeartbeats 4500000 in
theorem weighted_affine_time_cubic {g : State→ℝ→State} {S : Plane→ℝ}
    {ν h P C Jf : ℝ} {w : Wing} {O : Set Plane}
    (νp : 0<ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1) (P1 : 1≤P) (C0 : 0≤C) (Jf0 : 0≤Jf)
    (op : IsOpen O) (cv : Convex ℝ O) (xb : ∀ z∈O, |z.1|≤P)
    (sr : ContDiff ℝ 1 S) (gReg : ∀ t∈Icc 0 h, ContDiff ℝ 1 (fun p=>g p t))
    (initial : ∀ p, g p 0=p)
    (rate : ∀ u∈O, ∀ t∈Icc 0 h,
      HasDerivAt (g (u,S u)) (w.sign • localDividedRate ν (g (u,S u) t)) t)
    (frozen : ∀ u∈O, ∀ t∈Icc 0 h, (g (u,S u) t).1.2=u.2)
    (disp : ∀ t∈Icc 0 h, ∀ z∈O, FiniteJetBound 1 (ν*C*t) (fun u=>g (u,S u) t-(u,S u)) z)
    (fj : ∀ z∈O, FiniteJetBound 1 Jf (affineGraphConstant ν S) z) :
    let J := weightedAffineTimeJetBudget P C
    ∀ z∈O, FiniteJetBound 1 (J*h) (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) h)) z ∧
      FiniteJetBound 1 (ν*weightedAffineTimeThirdBudget P C J Jf*h^4)
        (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) h)-
          affineThirdPolynomial ν (w.sign*h) (1/3) (1/6) S u) z := by
  let J := weightedAffineTimeJetBudget P C
  let A0 := 4*P+1
  let B2 := weightedAffineTimeSecondBudget P C J
  let B3 := weightedAffineTimeThirdBudget P C J Jf
  let lift := fun u : Plane=>(u,S u)
  let U := fun t u=>affineTimeReadback ν (lift u) (g (lift u) t)
  let τ := fun t : ℝ=>w.sign*t
  let F := affineGraphConstant ν S
  let A := affineGraphLinear ν
  let Q := affineGraphQuadratic ν
  let G := fun u=>A u (F u)
  let G2 := fun u=>A u (G u)
  let E := fun t u=>U t u-(τ t) • F u
  let E2 := fun t u=>E t u-((τ t)^2/2) • G u
  let E3 := fun t u=>E2 t u-((τ t)^3/6) • G2 u-((τ t)^3/3) • Q (F u)
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have absτ (t : ℝ) (ht : 0≤t) : |τ t|=t := by dsimp [τ]; rw [abs_mul,sg,one_mul,abs_of_nonneg ht]
  have ν0 := νp.le
  have A00 : 0≤A0 := by unfold A0; positivity
  have J0 : 0≤J := by unfold J weightedAffineTimeJetBudget; positivity
  have B20 : 0≤B2 := by unfold B2 weightedAffineTimeSecondBudget; positivity
  have B30 : 0≤B3 := by unfold B3 weightedAffineTimeThirdBudget weightedAffineTimeSecondBudget; positivity
  have hmem : h∈Icc 0 h := ⟨h0,le_rfl⟩
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have Ur (t : ℝ) (ht : t∈Icc 0 h) : ContDiff ℝ 1 (U t) := by
    have gr := (gReg t ht).comp lr
    unfold U affineTimeReadback lift at *
    fun_prop
  have Fr : ContDiff ℝ 1 F := by unfold F affineGraphConstant scaledRateConstant; fun_prop
  have Gr : ContDiff ℝ 1 G := by unfold G A affineGraphLinear scaledRateLinear; fun_prop
  have G2r : ContDiff ℝ 1 G2 := by unfold G2 A affineGraphLinear scaledRateLinear; fun_prop
  have Qr : ContDiff ℝ 1 (fun u=>Q (F u)) := by unfold Q affineGraphQuadratic scaledRateQuadratic; fun_prop
  have U0 (z : Plane) : U 0 z=0 := by
    unfold U affineTimeReadback
    rw [initial]
    simp
  have E0 (z : Plane) : E 0 z=0 := by simp [E,τ,U0]
  have E20 (z : Plane) : E2 0 z=0 := by simp [E2,τ,E0]
  have E30 (z : Plane) : E3 0 z=0 := by simp [E3,τ,E20]
  have uj (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) (hz : z∈O) :
      FiniteJetBound 1 (J*t) (U t) z := by
    let a := fun u=>( (g (lift u) t).1.1-u.1)/ν
    have t0 := ht.1
    have t1 := ht.2.trans h1
    have d := disp t ht z hz
    have aj : FiniteJetBound 1 (C*t) a z := by
      have j := (firstJet_fst (firstJet_fst d)).smul (1/ν)
      rw [abs_of_nonneg (by positivity : 0≤1/ν)] at j
      refine (j.mono le_rfl (by field_simp [νp.ne']; exact le_rfl)).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
      change (1/ν)*((g (lift u) t).1.1-u.1)=a u
      unfold a
      ring
    have x := affine_graph_x_first_jet P1 (xb z hz)
    have a0 : C*t≤J*t := by
      unfold J weightedAffineTimeJetBudget
      nlinarith only [mul_nonneg (show 0≤4*P*C+2*C^2 by positivity) t0]
    have b := (scalar_product_first_jet x aj).smul (2:ℝ)
    rw [abs_of_nonneg zero_le_two] at b
    have c := (scalar_product_first_jet aj aj).smul ν
    rw [abs_of_nonneg ν0] at c
    have v := ((firstJet_snd d).add b).add c
    have b0 : ν*C*t+2*(2*P*(C*t))+ν*(2*(C*t)*(C*t))≤J*t := by
      unfold J weightedAffineTimeJetBudget
      nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤C*t by positivity),
        mul_le_mul_of_nonneg_right ν1 (show 0≤2*C^2*t^2 by positivity),
        mul_le_mul_of_nonneg_right t1 (show 0≤2*C^2*t by positivity)]
    refine ((aj.mono le_rfl a0).prodMk (v.mono le_rfl b0)).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    apply Prod.ext
    · rfl
    · change (g (lift u) t).2-S u+2*(u.1*a u)+ν*(a u*a u)=(U t u).2
      unfold U affineTimeReadback
      change _=(g (lift u) t).2-S u+2*u.1*a u+ν*(a u)^2
      ring
  have ud (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>U s u) (w.sign • ((-(g (lift u) t).2,(g (lift u) t).1.1-ν*u.2):Plane)) t :=
    affine_time_readback_derivative νp (frozen u hu t ht) (rate u hu t ht)
  have ud' (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>U s u) (w.sign • scaledStageRate ν (lift u) (U t u)) t := by
    rw [show scaledStageRate ν (lift u) (U t u)=(-(g (lift u) t).2,(g (lift u) t).1.1-ν*u.2)
      from affine_time_rate_readback νp]
    exact ud u hu t ht
  have τd (t : ℝ) : HasDerivAt τ w.sign t := by
    dsimp [τ]
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul w.sign
  have τd2 (t : ℝ) : HasDerivAt (fun s=>(τ s)^2/2) (w.sign*τ t) t := by
    apply (((τd t).pow 2).div_const 2).congr_deriv
    ring
  have τd3a (t : ℝ) : HasDerivAt (fun s=>(τ s)^3/6) (w.sign*((τ t)^2/2)) t := by
    apply (((τd t).pow 3).div_const 6).congr_deriv
    ring
  have τd3b (t : ℝ) : HasDerivAt (fun s=>(τ s)^3/3) (w.sign*(τ t)^2) t := by
    apply (((τd t).pow 3).div_const 3).congr_deriv
    ring
  let A1 := fun t u=>w.sign • ((-((g (lift u) t).2-S u),(g (lift u) t).1.1-u.1):Plane)
  have Ed (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>E s u) (A1 t u) t := by
    apply ((ud u hu t ht).sub ((τd t).smul_const (F u))).congr_deriv
    apply Prod.ext <;> dsimp [A1,F,affineGraphConstant,scaledRateConstant,lift] <;> ring
  have Ej (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) (hz : z∈O) :
      FiniteJetBound 1 (ν*C*t^2) (E t) z := by
    have Cn : 0≤ν*C*t := by have := ht.1; positivity
    have j := time_integrate_local_graph_first_jet (R:=E) (A:=A1) Cn ht.1 op cv hz
      (fun u _=>E0 u) (fun u hu s hs=>Ed u hu s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun u hu s hs=>by
        have d := disp s ⟨hs.1,hs.2.trans ht.2⟩ u hu
        have a := (((firstJet_snd d).neg).prodMk (firstJet_fst (firstJet_fst d))).smul w.sign
        rw [sg,one_mul] at a
        exact a.mono le_rfl (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (show 0≤ν*C by positivity)]))
      (((Ur t ht).sub (Fr.const_smul (τ t))).contDiffAt)
    exact j.mono le_rfl (by ring_nf; rfl)
  let A2 := fun t u=>w.sign • (A u (E t u)+Q (U t u))
  have E2d (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>E2 s u) (A2 t u) t := by
    have v := ((ud' u hu t ht).sub ((τd t).smul_const (F u))).sub ((τd2 t).smul_const (G u))
    apply v.congr_deriv
    rw [show scaledStageRate ν (lift u) (U t u)=F u+(A u (U t u)+Q (U t u)) from affine_graph_rate_split ..]
    dsimp only [A2,E,A,G]
    rw [affine_graph_linear_sub,affine_graph_linear_smul]
    simp only [smul_add,smul_sub,smul_smul]
    abel
  have E2j (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) (hz : z∈O) :
      FiniteJetBound 1 (ν*B2*t^3) (E2 t) z := by
    have Cn : 0≤ν*B2*t^2 := by positivity
    have j := time_integrate_local_graph_first_jet (R:=E2) (A:=A2) Cn ht.1 op cv hz
      (fun u _=>E20 u) (fun u hu s hs=>E2d u hu s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun u hu s hs=>by
        have hs' : s∈Icc 0 h := ⟨hs.1,hs.2.trans ht.2⟩
        have a := affine_graph_linear_first_jet ν0 ν1 P1 (xb u hu) (Ej s hs' u hu)
        have b := affine_graph_quadratic_first_jet ν0 (uj s hs' u hu)
        have c := (a.add b).smul w.sign
        rw [sg,one_mul] at c
        refine c.mono le_rfl ?_
        have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) (show 0≤ν*B2 by positivity)
        unfold B2 weightedAffineTimeSecondBudget at *
        nlinarith only [a])
      (((Ur t ht).sub (Fr.const_smul (τ t))).sub (Gr.const_smul ((τ t)^2/2))).contDiffAt
    exact j.mono le_rfl (by ring_nf; rfl)
  let A3 := fun t u=>w.sign • (A u (E2 t u)+(Q (U t u)-Q ((τ t) • F u)))
  have E3d (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>E3 s u) (A3 t u) t := by
    have v := ((E2d u hu t ht).sub ((τd3a t).smul_const (G2 u))).sub ((τd3b t).smul_const (Q (F u)))
    apply v.congr_deriv
    dsimp only [A2,A3,E2,E,A,G2,Q]
    simp only [affine_graph_linear_sub,affine_graph_linear_smul,affine_graph_quadratic_smul,
      smul_add,smul_sub,smul_smul]
    abel
  have E3j (z : Plane) (hz : z∈O) : FiniteJetBound 1 (ν*B3*h^4) (E3 h) z := by
    have Cn : 0≤ν*B3*h^3 := by positivity
    have j := time_integrate_local_graph_first_jet (R:=E3) (A:=A3) Cn h0 op cv hz
      (fun u _=>E30 u) E3d
      (fun u hu t ht=>by
        have a := affine_graph_linear_first_jet ν0 ν1 P1 (xb u hu) (E2j t ht u hu)
        have f := (fj u hu).smul (τ t)
        rw [absτ t ht.1] at f
        have f' := f.mono le_rfl (le_of_eq (mul_comm _ _ : t*Jf=Jf*t))
        have b := affine_graph_quadratic_difference_jet ν0 (uj t ht u hu) f' (Ej t ht u hu)
        have j := (a.add b).smul w.sign
        rw [sg,one_mul] at j
        refine j.mono le_rfl ?_
        have t0 := ht.1
        have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 ht.2 3) (show 0≤ν*B3 by positivity)
        have y := mul_le_mul_of_nonneg_right ν1 (show 0≤2*ν*C*(J+Jf)*t^3 by positivity)
        unfold B3 weightedAffineTimeThirdBudget at *
        nlinarith only [x,y])
      (((((Ur h hmem).sub (Fr.const_smul (τ h))).sub (Gr.const_smul ((τ h)^2/2))).sub
        (G2r.const_smul ((τ h)^3/6))).sub (Qr.const_smul ((τ h)^3/3))).contDiffAt
    exact j.mono le_rfl (by ring_nf; rfl)
  change ∀ z∈O, FiniteJetBound 1 (J*h) (U h) z ∧
    FiniteJetBound 1 (ν*B3*h^4) (fun u=>U h u-affineThirdPolynomial ν (τ h) (1/3) (1/6) S u) z
  intro z hz
  refine ⟨uj h hmem z hz,(E3j z hz).congr_eventuallyEq (Eventually.of_forall fun u=>?_)⟩
  dsimp only [E3,E2,E,affineThirdPolynomial,G2,G,A,Q,F]
  simp only [smul_add,smul_smul]
  rw [show (τ h)^3*(1/6)=(τ h)^3/6 by ring,show (τ h)^3*(1/3)=(τ h)^3/3 by ring]
  abel

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

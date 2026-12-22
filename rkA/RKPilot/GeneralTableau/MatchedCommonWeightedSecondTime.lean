module
public import RKPilot.GeneralTableau.MatchedCommonWeightedSecondStage
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Second-order affine-time remainder of the actual physical path.
Absorb the row in the same affine coordinates as the RK stages.
A coarse bounded second jet is used only to form a finite supremum;
the final estimates retain h and ν, without division by a small
state drift or differentiation of a pointwise order estimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Integrate and absorb the true second jets on a local open convex
base. Boundedness beforehand need not be uniform in the parameters. -/
theorem time_integrate_absorbed_second_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set Plane} {R A : ℝ→Plane→Y} {C K t : ℝ}
    (C0 : 0≤C) (K0 : 0≤K) (t0 : 0≤t) (small : t*K≤1/2)
    (op : IsOpen O) (cv : Convex ℝ O)
    (zero : ∀ u∈O,R 0 u=0)
    (der : ∀ u∈O, ∀ s∈Icc 0 t, HasDerivAt (fun v=>R v u) (A s u) s)
    (bounded : ∃ B, ∀ u∈O, ∀ s∈Icc 0 t, FiniteJetBound 2 B (R s) u)
    (force : ∀ M≥0, (∀ u∈O, ∀ s∈Icc 0 t, FiniteJetBound 2 M (R s) u) →
      ∀ u∈O, ∀ s∈Icc 0 t, FiniteJetBound 2 (C+K*M) (A s) u) :
    ∀ z∈O, FiniteJetBound 2 (2*C*t) (R t) z := by
  obtain ⟨B,bd⟩ := bounded
  let sizes : Set ℝ := insert 0 {x | ∃ u∈O, ∃ s∈Icc 0 t, ∃ k≤2,
    x=‖iteratedFDeriv ℝ k (R s) u‖}
  let M := sSup sizes
  have bdd : BddAbove sizes := ⟨max 0 B,fun x hx=>by
    rcases hx with hx|hx
    · rw [show x=0 from hx]; exact le_max_left ..
    · obtain ⟨u,hu,s,hs,k,hk,rfl⟩ := hx
      exact ((bd u hu s hs).bound k hk).trans (le_max_right ..)⟩
  have ne : sizes.Nonempty := ⟨0,mem_insert ..⟩
  have M0 : 0≤M := le_csSup bdd (mem_insert ..)
  have j (u : Plane) (hu : u∈O) (s : ℝ) (hs : s∈Icc 0 t) : FiniteJetBound 2 M (R s) u :=
    ⟨(bd u hu s hs).regular,fun k hk=>le_csSup bdd (mem_insert_of_mem _ ⟨u,hu,s,hs,k,hk,rfl⟩)⟩
  have A0 : 0≤C+K*M := by positivity
  have r (u : Plane) (hu : u∈O) (s : ℝ) (hs : s∈Icc 0 t) :
      FiniteJetBound 2 ((C+K*M)*t) (R s) u := by
    have q := time_integrate_local_graph_second_jet A0 hs.1 op cv hu zero
      (fun a ha v hv=>der a ha v ⟨hv.1,hv.2.trans hs.2⟩)
      (fun a ha v hv=>force M M0 j a ha v ⟨hv.1,hv.2.trans hs.2⟩)
      (fun a ha=>(bd a ha s hs).regular)
    exact q.mono le_rfl (mul_le_mul_of_nonneg_left hs.2 A0)
  have sup : M≤(C+K*M)*t := by
    apply csSup_le ne
    intro x hx
    rcases hx with hx|hx
    · rw [show x=0 from hx]; positivity
    · obtain ⟨u,hu,s,hs,k,hk,rfl⟩ := hx
      exact (r u hu s hs).bound k hk
  have fin : M≤2*C*t := by
    have e := mul_le_mul_of_nonneg_right small M0
    nlinarith only [sup,e]
  exact fun z hz=>(j z hz t ⟨t0,le_rfl⟩).mono le_rfl fin

/-- Bounded first affine jet from the already certified weighted
first divided displacement. This is the actual endpoint readback. -/
theorem affine_readback_first_jet {ν t P C : ℝ} {g : State→ℝ→State} {S : Plane→ℝ}
    {z : Plane} (νp : 0<ν) (ν1 : ν≤1) (t0 : 0≤t) (t1 : t≤1)
    (P1 : 1≤P) (C0 : 0≤C) (xb : |z.1|≤P)
    (disp : FiniteJetBound 1 (ν*C*t) (fun u=>g (u,S u) t-(u,S u)) z) :
    FiniteJetBound 1 (weightedAffineTimeJetBudget P C*t)
      (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) t)) z := by
  let lift := fun u : Plane=>(u,S u)
  let U := fun u=>affineTimeReadback ν (lift u) (g (lift u) t)
  let J := weightedAffineTimeJetBudget P C
  let a := fun u=>( (g (lift u) t).1.1-u.1)/ν
  have aj : FiniteJetBound 1 (C*t) a z := by
    have j := (firstJet_fst (firstJet_fst disp)).smul (1/ν)
    rw [abs_of_nonneg (by positivity : 0≤1/ν)] at j
    refine (j.mono le_rfl (by field_simp [νp.ne']; exact le_rfl)).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    change (1/ν)*((g (lift u) t).1.1-u.1)=a u
    unfold a
    ring
  have x := affine_graph_x_first_jet P1 xb
  have a0 : C*t≤J*t := by
    unfold J weightedAffineTimeJetBudget
    nlinarith only [mul_nonneg (show 0≤4*P*C+2*C^2 by positivity) t0]
  have b := (scalar_product_first_jet x aj).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at b
  have c := (scalar_product_first_jet aj aj).smul ν
  rw [abs_of_nonneg νp.le] at c
  have v := ((firstJet_snd disp).add b).add c
  have b0 : ν*C*t+2*(2*P*(C*t))+ν*(2*(C*t)*(C*t))≤J*t := by
    unfold J weightedAffineTimeJetBudget
    nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤C*t by positivity),
      mul_le_mul_of_nonneg_right ν1 (show 0≤2*C^2*t^2 by positivity),
      mul_le_mul_of_nonneg_right t1 (show 0≤2*C^2*t by positivity)]
  refine ((aj.mono le_rfl a0).prodMk (v.mono le_rfl b0)).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · rfl
  · change (g (lift u) t).2-S u+2*(u.1*a u)+ν*(a u*a u)=(U u).2
    unfold U affineTimeReadback
    change _=(g (lift u) t).2-S u+2*u.1*a u+ν*(a u)^2
    ring

/-- A coarse finite bound for the affine readback at fixed positive
ν, from the actual second divided displacement. The subsequent
row absorption removes this inverse-ν budget. -/
theorem affine_readback_bounded_second_jet {ν t P C : ℝ} {g : State→ℝ→State} {S : Plane→ℝ}
    {z : Plane} (νp : 0<ν) (_ν1 : ν≤1) (P1 : 1≤P) (C0 : 0≤C) (xb : |z.1|≤P)
    (disp : FiniteJetBound 2 C (fun u=>g (u,S u) t-(u,S u)) z) :
    FiniteJetBound 2 (C+C/ν+8*P*(C/ν)+4*ν*(C/ν)^2)
      (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) t)) z := by
  let lift := fun u : Plane=>(u,S u)
  let a := fun u=>( (g (lift u) t).1.1-u.1)/ν
  let D := C/ν
  have D0 : 0≤D := by unfold D; positivity
  have aj : FiniteJetBound 2 D a z := by
    have j := (secondJet_fst (secondJet_fst disp)).smul (1/ν)
    rw [abs_of_nonneg (by positivity : 0≤1/ν)] at j
    refine (j.mono le_rfl (by unfold D; ring_nf; rfl)).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    change (1/ν)*((g (lift u) t).1.1-u.1)=a u
    unfold a
    ring
  have x := affine_graph_x_second_jet P1 xb
  have b := (scalar_product_second_jet x aj).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at b
  have c := (scalar_product_second_jet aj aj).smul ν
  rw [abs_of_nonneg νp.le] at c
  let M := C+D+8*P*D+4*ν*D^2
  have a0 : D≤M := by unfold M; nlinarith only [C0,show 0≤8*P*D by positivity,show 0≤4*ν*D^2 by positivity]
  have v := ((secondJet_snd disp).add b).add c
  have v0 : C+2*(4*P*D)+ν*(4*D*D)≤M := by unfold M; nlinarith only [D0]
  refine ((aj.mono le_rfl a0).prodMk (v.mono le_rfl v0)).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · rfl
  · change (g (lift u) t).2-S u+2*(u.1*a u)+ν*(a u*a u)=(affineTimeReadback ν (lift u) (g (lift u) t)).2
    unfold affineTimeReadback
    change _=(g (lift u) t).2-S u+2*u.1*a u+ν*(a u)^2
    ring

def weightedAffineTimeFirstSecondBudget (Af J : ℝ) : ℝ :=
  2*(Af+4*J^2)

def weightedAffineTimeSecondSecondBudget (P Af J : ℝ) : ℝ :=
  (8*P+1)*weightedAffineTimeFirstSecondBudget Af J+4*J^2

def weightedAffineTimeThirdSecondBudget (P Af J Jf : ℝ) : ℝ :=
  (8*P+1)*weightedAffineTimeSecondSecondBudget P Af J+
    4*weightedAffineTimeFirstSecondBudget Af J*(J+Jf)

set_option maxHeartbeats 7500000 in
/-- The fourth time order of the actual signed affine time increment
in the full corrected-graph second jet. The ν-small linear tangent
forcing is kept before the time and row absorptions. -/
theorem weighted_affine_time_cubic_second {g : State→ℝ→State} {S : Plane→ℝ}
    {ν h P K L J1 Jf Af : ℝ} {w : Wing} {O : Set Plane}
    (νp : 0<ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1) (P1 : 1≤P) (K1 : 1≤K)
    (L1 : 1≤L) (J10 : 0≤J1) (Jf0 : 0≤Jf) (Af0 : 0≤Af)
    (smallU : h*K≤1/2) (smallA : h*(8*P+1)≤1/2) (smallFirst : J1*h≤1)
    (op : IsOpen O) (cv : Convex ℝ O)
    (sample : ∀ z∈O, ‖((z,S z):State)‖≤P)
    (sr : ∀ z∈O, ContDiffAt ℝ 2 S z ∧ ‖fderiv ℝ S z‖≤L ∧ ‖iteratedFDeriv ℝ 2 S z‖≤L)
    (rateJet : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 →
      FiniteJetBound 2 K (fun a : State×Plane=>scaledStageRate ν a.1 a.2) (p,u))
    (initial : ∀ p, g p 0=p)
    (rate : ∀ u∈O, ∀ t∈Icc 0 h,
      HasDerivAt (g (u,S u)) (w.sign • localDividedRate ν (g (u,S u) t)) t)
    (frozen : ∀ u∈O, ∀ t∈Icc 0 h, (g (u,S u) t).1.2=u.2)
    (first : ∀ t∈Icc 0 h, ∀ z∈O, FiniteJetBound 1 (J1*t)
      (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) t)) z)
    (bounded : ∃ M, ∀ t∈Icc 0 h, ∀ z∈O, FiniteJetBound 2 M
      (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) t)) z)
    (fj : ∀ z∈O, FiniteJetBound 2 Jf (affineGraphConstant ν S) z)
    (aj : ∀ z∈O, FiniteJetBound 2 (ν*Af) (fun u=>affineGraphLinear ν u (affineGraphConstant ν S u)) z) :
    let J := 2*K*(L^2+L)
    ∀ z∈O, FiniteJetBound 2 (J*h) (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) h)) z ∧
      FiniteJetBound 2 (ν*weightedAffineTimeThirdSecondBudget P Af J Jf*h^4)
        (fun u=>affineTimeReadback ν (u,S u) (g (u,S u) h)-
          affineThirdPolynomial ν (w.sign*h) (1/3) (1/6) S u) z := by
  let J := 2*K*(L^2+L)
  let A0 := 8*P+1
  let B1 := weightedAffineTimeFirstSecondBudget Af J
  let B2 := weightedAffineTimeSecondSecondBudget P Af J
  let B3 := weightedAffineTimeThirdSecondBudget P Af J Jf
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
  let R := fun a : State×Plane=>scaledStageRate ν a.1 a.2
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have absτ (t : ℝ) (ht : 0≤t) : |τ t|=t := by dsimp [τ]; rw [abs_mul,sg,one_mul,abs_of_nonneg ht]
  have ν0 := νp.le
  have K0 := zero_le_one.trans K1
  have L0 := zero_le_one.trans L1
  have A00 : 0≤A0 := by unfold A0; positivity
  have J0 : 0≤J := by unfold J; positivity
  have B10 : 0≤B1 := by unfold B1 weightedAffineTimeFirstSecondBudget; positivity
  have B20 : 0≤B2 := by unfold B2 weightedAffineTimeSecondSecondBudget weightedAffineTimeFirstSecondBudget; positivity
  have B30 : 0≤B3 := by unfold B3 weightedAffineTimeThirdSecondBudget weightedAffineTimeSecondSecondBudget weightedAffineTimeFirstSecondBudget; positivity
  have hmem : h∈Icc 0 h := ⟨h0,le_rfl⟩
  have xb (z : Plane) (hz : z∈O) : |z.1|≤P := (norm_fst_le z).trans ((norm_fst_le (lift z)).trans (sample z hz))
  have gl (z : Plane) (hz : z∈O) := graph_lift_second_bounds L1 L0 (sr z hz).1 (sr z hz).2.1 (sr z hz).2.2
  obtain ⟨M,ubd⟩ := bounded
  have Ur (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) (hz : z∈O) : ContDiffAt ℝ 2 (U t) z := (ubd t ht z hz).regular
  have Fr (z : Plane) (hz : z∈O) : ContDiffAt ℝ 2 F z := (fj z hz).regular
  have Gr (z : Plane) (hz : z∈O) : ContDiffAt ℝ 2 G z := (aj z hz).regular
  have G2r (z : Plane) (hz : z∈O) : ContDiffAt ℝ 2 G2 z :=
    (affine_graph_linear_second_jet ν0 ν1 P1 (xb z hz) (aj z hz)).regular
  have Qr (z : Plane) (hz : z∈O) : ContDiffAt ℝ 2 (fun u=>Q (F u)) z :=
    (affine_graph_quadratic_second_jet ν0 (fj z hz)).regular
  have U0 (z : Plane) : U 0 z=0 := by
    unfold U affineTimeReadback
    rw [initial]
    simp
  have E0 (z : Plane) : E 0 z=0 := by simp [E,τ,U0]
  have E20 (z : Plane) : E2 0 z=0 := by simp [E2,τ,E0]
  have E30 (z : Plane) : E3 0 z=0 := by simp [E3,τ,E20]
  have ud (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>U s u) (w.sign • ((-(g (lift u) t).2,(g (lift u) t).1.1-ν*u.2):Plane)) t :=
    affine_time_readback_derivative νp (frozen u hu t ht) (rate u hu t ht)
  have ud' (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>U s u) (w.sign • scaledStageRate ν (lift u) (U t u)) t := by
    rw [show scaledStageRate ν (lift u) (U t u)=(-(g (lift u) t).2,(g (lift u) t).1.1-ν*u.2)
      from affine_time_rate_readback νp]
    exact ud u hu t ht
  have uj (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) (hz : z∈O) : FiniteJetBound 2 (J*t) (U t) z := by
    have sm : t*K≤1/2 := (mul_le_mul_of_nonneg_right ht.2 K0).trans smallU
    have Rj (m : ℝ) (m0 : 0≤m) (j : ∀ u∈O, ∀ s∈Icc 0 t, FiniteJetBound 2 m (U s) u)
        (u : Plane) (hu : u∈O) (s : ℝ) (hs : s∈Icc 0 t) :
        FiniteJetBound 2 (K*(L^2+L)+K*m) (fun a=>w.sign • R (lift a,U s a)) u := by
      have hs' : s∈Icc 0 h := ⟨hs.1,hs.2.trans ht.2⟩
      have jf' := first s hs' u hu
      have le : J1*s≤1 := (mul_le_mul_of_nonneg_left hs'.2 J10).trans smallFirst
      let X := fun a : Plane=>(lift a,U s a)
      have xr : ContDiffAt ℝ 2 X u := (gl u hu).1.prodMk (j u hu s hs).regular
      have uder : ‖fderiv ℝ (U s) u‖≤1 := by
        rw [←norm_iteratedFDeriv_one]
        exact (jf'.bound 1 le_rfl).trans le
      have xder : ‖fderiv ℝ X u‖≤L := by
        have d : HasFDerivAt X _ u := ((gl u hu).1.differentiableAt (by decide)).hasFDerivAt.prodMk
          ((j u hu s hs).regular.differentiableAt (by decide)).hasFDerivAt
        rw [d.fderiv]
        apply ContinuousLinearMap.opNorm_le_bound _ L0
        intro v
        change max ‖fderiv ℝ lift u v‖ ‖fderiv ℝ (U s) u v‖≤_
        exact max_le ((fderiv ℝ lift u).le_of_opNorm_le (gl u hu).2.1 v)
          ((fderiv ℝ (U s) u).le_of_opNorm_le (uder.trans L1) v)
      have xh : ‖iteratedFDeriv ℝ 2 X u‖≤L+m := by
        apply SecondVariation.norm_of_unit (add_nonneg L0 m0)
        intro a b ha hb
        change ‖secondVariation (fun a=>(lift a,U s a)) u a b‖≤_
        rw [SecondVariation.prod (gl u hu).1 (j u hu s hs).regular,norm_prod_le_iff]
        refine ⟨(SecondVariation.norm_bound (gl u hu).2.2 a b).trans ?_,
          (SecondVariation.norm_bound ((j u hu s hs).bound 2 le_rfl) a b).trans ?_⟩
        · exact ((mul_le_of_le_one_right (show 0≤L*‖a‖ by positivity) hb).trans
            (mul_le_of_le_one_right L0 ha)).trans (le_add_of_nonneg_right m0)
        · exact ((mul_le_of_le_one_right (show 0≤m*‖a‖ by positivity) hb).trans
            (mul_le_of_le_one_right m0 ha)).trans (le_add_of_nonneg_left L0)
      have jr : FiniteJetBound 2 K R (X u) := rateJet (lift u) (by have e := sample u hu; linarith)
        (U s u) (jf'.value.trans le)
      have q := (second_jet_comp_derivatives jr xr L1 (add_nonneg L0 m0) xder xh).smul w.sign
      rw [sg,one_mul] at q
      exact q.mono le_rfl (le_of_eq (by ring))
    have b : ∃ B, ∀ u∈O, ∀ s∈Icc 0 t, FiniteJetBound 2 B (U s) u :=
      ⟨M,fun u hu s hs=>ubd s ⟨hs.1,hs.2.trans ht.2⟩ u hu⟩
    have k := time_integrate_absorbed_second_jet (C:=K*(L^2+L)) (K:=K) (R:=U)
      (A:=fun s u=>w.sign • R (lift u,U s u)) (by positivity) K0 ht.1 sm op cv
      (fun u _=>U0 u) (fun u hu s hs=>ud' u hu s ⟨hs.1,hs.2.trans ht.2⟩) b Rj z hz
    exact k.mono le_rfl (le_of_eq (by unfold J; ring))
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
  let A1 := fun t u=>w.sign • (A u (E t u)+(τ t) • G u+Q (U t u))
  have Ed (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>E s u) (A1 t u) t := by
    apply ((ud' u hu t ht).sub ((τd t).smul_const (F u))).congr_deriv
    rw [show scaledStageRate ν (lift u) (U t u)=F u+(A u (U t u)+Q (U t u)) from affine_graph_rate_split ..]
    dsimp only [A1,E,A,G]
    rw [affine_graph_linear_sub,affine_graph_linear_smul]
    simp only [smul_add,smul_sub,smul_smul]
    abel
  have Ej (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) (hz : z∈O) :
      FiniteJetBound 2 (ν*B1*t^2) (E t) z := by
    have sm : t*A0≤1/2 := (mul_le_mul_of_nonneg_right ht.2 A00).trans smallA
    have b : ∃ B, ∀ u∈O, ∀ s∈Icc 0 t, FiniteJetBound 2 B (E s) u := by
      refine ⟨(J+Jf)*t,?_⟩
      intro u hu s hs
      have j := (fj u hu).smul (τ s)
      rw [absτ s hs.1] at j
      exact ((uj s ⟨hs.1,hs.2.trans ht.2⟩ u hu).sub j).mono le_rfl (by
        nlinarith only [mul_le_mul_of_nonneg_left hs.2 J0,mul_le_mul_of_nonneg_left hs.2 Jf0])
    have part (m : ℝ) (m0 : 0≤m) (j : ∀ u∈O, ∀ s∈Icc 0 t, FiniteJetBound 2 m (E s) u)
        (u : Plane) (hu : u∈O) (s : ℝ) (hs : s∈Icc 0 t) :
        FiniteJetBound 2 (ν*t*(Af+4*J^2)+A0*m) (A1 s) u := by
      have a := affine_graph_linear_second_jet ν0 ν1 P1 (xb u hu) (j u hu s hs)
      have c := (aj u hu).smul (τ s)
      rw [absτ s hs.1] at c
      have q := affine_graph_quadratic_second_jet ν0 (uj s ⟨hs.1,hs.2.trans ht.2⟩ u hu)
      have y := ((a.add c).add q).smul w.sign
      rw [sg,one_mul] at y
      refine y.mono le_rfl ?_
      have t1 := ht.2.trans h1
      have s2 : s^2≤t := (pow_le_pow_left₀ hs.1 hs.2 2).trans (by nlinarith only [mul_le_mul_of_nonneg_right t1 ht.1])
      unfold A0
      nlinarith only [mul_le_mul_of_nonneg_right hs.2 (show 0≤ν*Af by positivity),
        mul_le_mul_of_nonneg_left s2 (show 0≤4*ν*J^2 by positivity)]
    have t0 := ht.1
    have k := time_integrate_absorbed_second_jet (C:=ν*t*(Af+4*J^2)) (K:=A0) (R:=E) (A:=A1)
      (by positivity) A00 ht.1 sm op cv (fun u _=>E0 u)
      (fun u hu s hs=>Ed u hu s ⟨hs.1,hs.2.trans ht.2⟩) b part z hz
    exact k.mono le_rfl (le_of_eq (by unfold B1 weightedAffineTimeFirstSecondBudget; ring))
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
      FiniteJetBound 2 (ν*B2*t^3) (E2 t) z := by
    have Cn : 0≤ν*B2*t^2 := by positivity
    have j := time_integrate_local_graph_second_jet (R:=E2) (A:=A2) Cn ht.1 op cv hz
      (fun u _=>E20 u) (fun u hu s hs=>E2d u hu s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun u hu s hs=>by
        have hs' : s∈Icc 0 h := ⟨hs.1,hs.2.trans ht.2⟩
        have a := affine_graph_linear_second_jet ν0 ν1 P1 (xb u hu) (Ej s hs' u hu)
        have b := affine_graph_quadratic_second_jet ν0 (uj s hs' u hu)
        have c := (a.add b).smul w.sign
        rw [sg,one_mul] at c
        refine c.mono le_rfl ?_
        have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) (show 0≤ν*B2 by positivity)
        unfold B2 weightedAffineTimeSecondSecondBudget at *
        unfold B1 at *
        nlinarith only [a])
      (fun u hu=>((Ur t ht u hu).sub ((Fr u hu).const_smul (τ t))).sub ((Gr u hu).const_smul ((τ t)^2/2)))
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
  have E3j (z : Plane) (hz : z∈O) : FiniteJetBound 2 (ν*B3*h^4) (E3 h) z := by
    have Cn : 0≤ν*B3*h^3 := by positivity
    have j := time_integrate_local_graph_second_jet (R:=E3) (A:=A3) Cn h0 op cv hz
      (fun u _=>E30 u) E3d
      (fun u hu t ht=>by
        have a := affine_graph_linear_second_jet ν0 ν1 P1 (xb u hu) (E2j t ht u hu)
        have f := (fj u hu).smul (τ t)
        rw [absτ t ht.1] at f
        have f' := f.mono le_rfl (le_of_eq (mul_comm _ _ : t*Jf=Jf*t))
        have b := affine_graph_quadratic_difference_second_jet ν0 (uj t ht u hu) f' (Ej t ht u hu)
        have j := (a.add b).smul w.sign
        rw [sg,one_mul] at j
        refine j.mono le_rfl ?_
        have t0 := ht.1
        have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 ht.2 3) (show 0≤ν*B3 by positivity)
        have y := mul_le_mul_of_nonneg_right ν1 (show 0≤4*ν*B1*(J+Jf)*t^3 by positivity)
        unfold B3 weightedAffineTimeThirdSecondBudget at *
        unfold B1 B2 at *
        nlinarith only [x,y])
      (fun u hu=>((((Ur h hmem u hu).sub ((Fr u hu).const_smul (τ h))).sub ((Gr u hu).const_smul ((τ h)^2/2))).sub
        ((G2r u hu).const_smul ((τ h)^3/6))).sub ((Qr u hu).const_smul ((τ h)^3/3)))
    exact j.mono le_rfl (by ring_nf; rfl)
  change ∀ z∈O, FiniteJetBound 2 (J*h) (U h) z ∧
    FiniteJetBound 2 (ν*B3*h^4) (fun u=>U h u-affineThirdPolynomial ν (τ h) (1/3) (1/6) S u) z
  intro z hz
  refine ⟨uj h hmem z hz,(E3j z hz).congr_eventuallyEq (Eventually.of_forall fun u=>?_)⟩
  dsimp only [E3,E2,E,affineThirdPolynomial,G2,G,A,Q,F]
  simp only [smul_add,smul_smul]
  rw [show (τ h)^3*(1/6)=(τ h)^3/6 by ring,show (τ h)^3*(1/3)=(τ h)^3/3 by ring]
  abel

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

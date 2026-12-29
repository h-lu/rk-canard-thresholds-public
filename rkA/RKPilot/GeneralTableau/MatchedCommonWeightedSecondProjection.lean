module
public import RKPilot.GeneralTableau.MatchedCommonWeightedSecondIncrement
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! The second state-jet base shift and projection are taken on the
actual corrected graph. The weighted time-base displacement is
obtained by integrating the actual weighted base field; no
reference-only transport replaces the numerical inverse. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- Derivative-only bounds for a base plus a bounded second
increment jet (the base values need not be bounded). -/
theorem second_increment_derivative_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E→F} {z : E} {L C : ℝ}
    (gr : ContDiffAt ℝ 2 g z) (gd : ‖fderiv ℝ g z‖≤L) (gh : ‖iteratedFDeriv ℝ 2 g z‖≤L)
    (inc : FiniteJetBound 2 C (fun u=>f u-g u) z) :
    ContDiffAt ℝ 2 f z ∧ ‖fderiv ℝ f z‖≤L+C ∧ ‖iteratedFDeriv ℝ 2 f z‖≤L+C := by
  have eq : f=(fun u=>g u+(f u-g u)) := funext fun u=>by abel
  have r := gr.add inc.regular
  refine ⟨r.congr_of_eventuallyEq (Eventually.of_forall fun u=>congrFun eq u),?_,?_⟩
  · have d := ((gr.differentiableAt (by decide)).hasFDerivAt.add (inc.regular.differentiableAt (by decide)).hasFDerivAt)
    have df : HasFDerivAt f _ z := d.congr_of_eventuallyEq (Eventually.of_forall fun u=>congrFun eq u)
    rw [df.fderiv]
    have b := inc.bound 1 (by decide)
    rw [norm_iteratedFDeriv_one] at b
    exact (norm_add_le ..).trans (add_le_add gd b)
  · have v := fun_iteratedFDeriv_add_apply gr inc.regular (i:=2)
    have a : ‖iteratedFDeriv ℝ 2 (fun u=>g u+(f u-g u)) z‖≤L+C := by
      rw [v]
      exact (norm_add_le ..).trans (add_le_add gh (inc.bound 2 le_rfl))
    -- Use the exact algebraic identity, not differentiation of the bound.
    have e : iteratedFDeriv ℝ 2 f z=iteratedFDeriv ℝ 2 (fun u=>g u+(f u-g u)) z := congrArg (fun f=>iteratedFDeriv ℝ 2 f z) eq
    rwa [e]

def actualSecondBaseBudget (L Ktime Kb : ℝ) : ℝ :=
  let J := L+Ktime*(L^2+L)
  Kb*(J^2+J)

set_option maxHeartbeats 3500000 in
/-- Uniform weighted second jet of the base increment of the actual
time path restricted to the corrected graph, on the whole completed
base. The field jet is checked on the visited absolute height room. -/
theorem corrected_actual_time_base_second_jet {Sf S χ : Plane→ℝ}
    {w : Wing} {ν κ H K γ h A L Ktime Kb : ℝ}
    {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (K0 : 0≤K) (move : h*K≤1/2) (L1 : 1≤L) (Ktime0 : 0≤Ktime) (Kb0 : 0≤Kb)
    (strip : ∀ z, |Sf z|≤A)
    (sj : ∀ z, FiniteJetBound 2 L S z)
    (ss : ∀ z, (z,S z)∈normalOpenStrip Sf)
    (timeJet : ∀ t∈Icc 0 h, ∀ p∈normalOpenStrip Sf, FiniteJetBound 2 (Ktime*t) (fun u=>g u t-u) p)
    (baseRate : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 2 (ν*Kb) (fun p=>(dividedAmbientRate w ν κ χ Sf p).1) p)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg) :
    ∀ t∈Icc 0 h, ∀ z,
      FiniteJetBound 2 (ν*actualSecondBaseBudget L Ktime Kb*t) (fun u=>(g (u,S u) t).1-u) z := by
  let lift := fun u : Plane=>(u,S u)
  let Y := fun t u=>g (lift u) t
  let Z := fun t u=>(Y t u).1
  let M := L+Ktime*(L^2+L)
  have L0 := zero_le_one.trans L1
  have M1 : 1≤M := by unfold M; nlinarith only [L1,show 0≤Ktime*(L^2+L) by positivity]
  have M0 := zero_le_one.trans M1
  have ht' (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [Hp,ht.1],by linarith only [Hp,ht.2,hh.2]⟩
  have gl (z : Plane) := graph_lift_second_bounds L1 L0 (sj z).regular
    (show ‖fderiv ℝ S z‖≤L by rw [←norm_iteratedFDeriv_one]; exact (sj z).bound 1 (by decide))
    ((sj z).bound 2 le_rfl)
  have inside (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) : |(Y t z).2|<A+2 := by
    have a := abs_add_le (S z-Sf z) (Sf z)
    rw [sub_add_cancel] at a
    have b : |S z-Sf z|<1 := ss z
    have tr := (flow.short.travel (lift z) t (ht' t ht)).trans
      (show K*|t|≤1/2 by rw [abs_of_nonneg ht.1]; nlinarith only [move,mul_le_mul_of_nonneg_right ht.2 K0])
    have e : |(Y t z).2-S z|≤1/2 := (norm_snd_le (Y t z-lift z)).trans tr
    have f := abs_add_le ((Y t z).2-S z) (S z)
    rw [sub_add_cancel] at f
    linarith only [a,b,e,f,strip z]
  have Yjet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      ContDiffAt ℝ 2 (Y t) z ∧ ‖fderiv ℝ (Y t) z‖≤M ∧ ‖iteratedFDeriv ℝ 2 (Y t) z‖≤M := by
    have j := second_jet_comp_derivatives (g:=lift) (f:=fun p=>g p t-p) (z:=z)
      (timeJet t ht (lift z) (ss z)) (gl z).1 L1 L0 (gl z).2.1 (gl z).2.2
    have j' : FiniteJetBound 2 (Ktime*(L^2+L)) (fun u=>Y t u-lift u) z := j.mono le_rfl (by
      have e := mul_le_mul_of_nonneg_right (ht.2.trans h1) Ktime0
      nlinarith only [mul_le_mul_of_nonneg_right e (show 0≤L^2+L by positivity)])
    exact second_increment_derivative_bounds (gl z).1 (gl z).2.1 (gl z).2.2 j'
  let R := fun t u=>Z t u-u
  let G := fun p=>(dividedAmbientRate w ν κ χ Sf p).1
  let C := ν*actualSecondBaseBudget L Ktime Kb
  have C0 : 0≤C := by unfold C actualSecondBaseBudget; positivity
  have rate (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 2 C (fun u=>G (Y t u)) z :=
    (second_jet_comp_derivatives (g:=Y t) (f:=G) (z:=z) (baseRate _ (inside z t ht))
      (Yjet t ht z).1 M1 M0 (Yjet t ht z).2.1 (Yjet t ht z).2.2).mono le_rfl
        (by unfold C actualSecondBaseBudget M; ring_nf; rfl)
  intro t ht z
  exact time_integrate_local_graph_second_jet (O:=univ) (R:=R) (A:=fun s u=>G (Y s u)) C0 ht.1
    isOpen_univ convex_univ (mem_univ z)
    (fun u _=>by change (g (lift u) 0).1-u=0; rw [flow.short.initial]; exact sub_self _)
    (fun u _ s hs=>((flow.exactRate (lift u) (show |S u-Sf u|<1 from ss u).le s
      (ht' s ⟨hs.1,hs.2.trans ht.2⟩)).fst).sub_const u)
    (fun u _ s hs=>rate s ⟨hs.1,hs.2.trans ht.2⟩ u)
    (fun u _=>((Yjet t ht u).1.fst.sub contDiffAt_id))

def secondScalarShiftBudget (B L A : ℝ) : ℝ := 8*B*((L+A)^2+(L+A))

set_option maxHeartbeats 3500000 in
/-- Third outer derivative and second actual base-increment jet.
Integrate along the true straight interpolation of the two bases,
including the two components of the base displacement. -/
theorem three_jet_scalar_base_difference_second {f : Plane→ℝ} {T F : Plane→Plane}
    {B L A C : ℝ} (B0 : 0≤B) (L1 : 1≤L) (C0 : 0≤C) (CA : C≤A)
    (fj : boundedJointJet 3 B f)
    (fr : ∀ z, ContDiffAt ℝ 2 F z ∧ ‖fderiv ℝ F z‖≤L ∧ ‖iteratedFDeriv ℝ 2 F z‖≤L)
    (dj : ∀ z, FiniteJetBound 2 C (fun u=>T u-F u) z) :
    ∀ z, FiniteJetBound 2 (secondScalarShiftBudget B L A*C) (fun u=>f (T u)-f (F u)) z := by
  let D := fun u=>T u-F u
  let W := fun (t : ℝ) u=>F u+t • D u
  let R := fun t u=>f (W t u)-f (F u)
  let fx := axisPartial (1,0) f
  let fy := axisPartial (0,1) f
  let rate := fun t u=>(D u).1*fx (W t u)+(D u).2*fy (W t u)
  have A0 := C0.trans CA
  have L0 := zero_le_one.trans L1
  have LA : 1≤L+A := by linarith
  have wr (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) :
      ContDiffAt ℝ 2 (W t) z ∧ ‖fderiv ℝ (W t) z‖≤L+A ∧ ‖iteratedFDeriv ℝ 2 (W t) z‖≤L+A := by
    have j := (dj z).smul t
    rw [abs_of_nonneg ht.1] at j
    have b : t*C≤A := (mul_le_of_le_one_left C0 ht.2).trans CA
    have j' : FiniteJetBound 2 A (fun u=>W t u-F u) z :=
      (j.mono le_rfl b).congr_eventuallyEq (Eventually.of_forall fun u=>by dsimp [W]; abel)
    exact second_increment_derivative_bounds (fr z).1 (fr z).2.1 (fr z).2.2 j'
  have xp := axis_partial_jet (n:=2) (d:=(1,0)) (by norm_num [Prod.norm_def]) fj
  have yp := axis_partial_jet (n:=2) (d:=(0,1)) (by norm_num [Prod.norm_def]) fj
  have rj (z : Plane) (t : ℝ) (ht : t∈Icc 0 1) :
      FiniteJetBound 2 (secondScalarShiftBudget B L A*C) (rate t) z := by
    have a := second_jet_comp_derivatives (g:=W t) (f:=fx) (z:=z) (jet_point xp (W t z))
      (wr t ht z).1 LA (zero_le_one.trans LA) (wr t ht z).2.1 (wr t ht z).2.2
    have b := second_jet_comp_derivatives (g:=W t) (f:=fy) (z:=z) (jet_point yp (W t z))
      (wr t ht z).1 LA (zero_le_one.trans LA) (wr t ht z).2.1 (wr t ht z).2.2
    exact ((scalar_product_second_jet (secondJet_fst (dj z)) a).add
      (scalar_product_second_jet (secondJet_snd (dj z)) b)).mono le_rfl
      (le_of_eq (by unfold secondScalarShiftBudget; ring))
  have der (z : Plane) (t : ℝ) : HasDerivAt (fun s=>R s z) (rate t z) t := by
    have wd : HasDerivAt (fun s=>W s z) (D z) t :=
      by simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const (D z)).const_add (F z))
    have d := ((fj.1.differentiable (by decide) (W t z)).hasFDerivAt.comp_hasDerivAt t wd).sub_const (f (F z))
    apply d.congr_deriv
    have de : D z=(D z).1 • ((1,0):Plane)+(D z).2 • ((0,1):Plane) := by
      apply Prod.ext <;> simp
    change fderiv ℝ f (W t z) (D z)=_
    conv_lhs => rw [de]
    rw [map_add,map_smul,map_smul]
    rfl
  intro z
  have j := time_integrate_local_graph_second_jet (O:=univ) (R:=R) (A:=rate) (h:=1)
    (C:=secondScalarShiftBudget B L A*C) (by unfold secondScalarShiftBudget; positivity)
    zero_le_one isOpen_univ convex_univ (mem_univ z)
    (fun u _=>by simp [R,W]) (fun u _ t _=>der u t) (fun u _ t ht=>rj u t ht)
    (fun u _=>((fj.1.contDiffAt.of_le (by decide : (2:ℕ∞ω)≤3)).comp u (wr 1 ⟨zero_le_one,le_rfl⟩ u).1).sub
      ((fj.1.contDiffAt.of_le (by decide : (2:ℕ∞ω)≤3)).comp u (fr u).1))
  refine (j.mono le_rfl (le_of_eq (mul_one _))).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  simp [R,W,D]

/-- Actual inverse Hessian from its two-sided graph identity and
the already proved first inverse bound. Only the order-h base
increment is used for the second variation. -/
theorem second_inverse_base_bound {T τ : Plane→Plane} {C : ℝ}
    (C0 : 0≤C) (small : C≤1/2)
    (right : Function.RightInverse τ T) (ir : ContDiff ℝ 2 τ)
    (il : ∀ z u, ‖τ z-τ u‖≤2*‖z-u‖)
    (inc : ∀ z, FiniteJetBound 2 C (fun u=>T u-u) z) :
    ∀ z, ‖fderiv ℝ τ z‖≤2 ∧ ‖iteratedFDeriv ℝ 2 τ z‖≤8*C := by
  have lip : LipschitzWith 2 τ := LipschitzWith.of_dist_le_mul fun z u=>by rw [dist_eq_norm,dist_eq_norm]; exact il z u
  intro z
  have d : ‖fderiv ℝ τ z‖≤2 := norm_fderiv_le_of_lipschitz ℝ lip
  refine ⟨d,?_⟩
  let Δ := fun u=>T u-u
  let M := ‖iteratedFDeriv ℝ 2 τ z‖
  have M0 : 0≤M := norm_nonneg _
  have j := second_jet_comp_derivatives (g:=τ) (f:=Δ) (inc (τ z)) ir.contDiffAt
    (by norm_num : (1:ℝ)≤2) M0 d (le_rfl : ‖iteratedFDeriv ℝ 2 τ z‖≤M)
  have eq : τ=(fun u=>u-Δ (τ u)) := funext fun u=>by unfold Δ; rw [right u]; abel
  have b : M≤C*(4+M) := by
    apply SecondVariation.norm_of_unit (by positivity)
    intro a b ha hb
    have e := congrArg (fun f=>secondVariation f z a b) eq
    rw [e]
    change ‖secondVariation (fun u=>id u-Δ (τ u)) z a b‖≤_
    rw [SecondVariation.sub contDiffAt_id j.regular,
      show secondVariation (id:Plane→Plane) z a b=0 from SecondVariation.linear (ContinuousLinearMap.id ℝ Plane) z a b,
      zero_sub,norm_neg]
    have r := SecondVariation.norm_bound (j.bound 2 le_rfl) a b
    exact r.trans ((mul_le_of_le_one_right (show 0≤C*((2:ℝ)^2+M)*‖a‖ by positivity) hb).trans
      ((mul_le_of_le_one_right (show 0≤C*((2:ℝ)^2+M) by positivity) ha).trans_eq (by ring)))
  nlinarith only [b,mul_le_mul_of_nonneg_right small M0]

def alignedSecondCubicBudget (B MR C E Cz Cstep : ℝ) : ℝ :=
  let A := Cz+Cstep
  (4+8*A)*(C+4*B*E+4*Cstep*secondScalarShiftBudget B 1 A*A+secondScalarShiftBudget MR 1 A*A)

set_option maxHeartbeats 6500000 in
/-- The actual aligned corrected target cubic defect has its
entire second state jet. In particular, the base projection is
taken along the two actual displaced bases, then composed with
the same corrected inverse. -/
theorem aligned_weighted_cubic_projection_second {ν h a b B MR C E Cz Cs : ℝ} {w : Wing}
    {χ Sf V : Plane→ℝ} {P time : State→State} {τ : Plane→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1)
    (B0 : 0≤B) (MR0 : 0≤MR) (_C0 : 0≤C) (E0 : 0≤E) (Cz0 : 0≤Cz) (Cs0 : 0≤Cs)
    (small : h*(Cz+Cs)≤1/2)
    (ref : boundedJointJet 6 B Sf)
    (rj : boundedJointJet 5 MR (commonCubicSource w ν a b χ Sf))
    (ir : ContDiff ℝ 2 τ) (il : ∀ z u, ‖τ z-τ u‖≤2*‖z-u‖)
    (right : Function.RightInverse τ (numericalGraphBase P (correctedReferenceGraph Sf V ν h)))
    (frozen : ∀ z, let p := (z,correctedReferenceGraph Sf V ν h z); (P p).1.2=(time p).1.2)
    (zinc : ∀ z, FiniteJetBound 2 (ν*Cz*h) (fun u=>(time (u,correctedReferenceGraph Sf V ν h u)).1-u) z)
    (tz : ∀ z, FiniteJetBound 2 (ν^2*Cs*h^3) (fun u=>(P (u,correctedReferenceGraph Sf V ν h u)).1-
      (time (u,correctedReferenceGraph Sf V ν h u)).1) z)
    (weighted : ∀ z,
      let Sc := correctedReferenceGraph Sf V ν h
      let R := fun u=>P (u,Sc u)-time (u,Sc u)-(χ u*(ν*(w.sign*h)^3)) • affineCubicDivided ν a b Sf u
      FiniteJetBound 2 (ν*C*h^4) R z ∧ FiniteJetBound 2 (ν^2*E*h^4) (fun u=>(R u).1) z) :
    ∀ z, FiniteJetBound 2 (alignedSecondCubicBudget B MR C E Cz Cs*h^4*ν)
      (correctedTargetCubicDefectResidual Sf V (commonCubicSource w ν a b χ Sf) P time ν h τ) z := by
  let Sc := correctedReferenceGraph Sf V ν h
  let T := numericalGraphBase P Sc
  let Z := fun u=>(time (u,Sc u)).1
  let R3 := commonCubicSource w ν a b χ Sf
  let f := axisPartial (1,0) Sf
  let d := fun u=>relativeNormalDefect Sf P time (u,Sc u)
  let R := fun u=>P (u,Sc u)-time (u,Sc u)-(χ u*(ν*(w.sign*h)^3)) • affineCubicDivided ν a b Sf u
  let A := Cz+Cs
  let W := fun t : ℝ=>fun u=>Z u+t • (T u-Z u)
  let dx := fun u=>(T u).1-(Z u).1
  let Eproj := fun t u=>Sf (W t u)-Sf (Z u)-t*dx u*f u
  let Aproj := fun t u=>dx u*(f (W t u)-f u)
  let Bp := 4*Cs*secondScalarShiftBudget B 1 A*A
  let Br := secondScalarShiftBudget MR 1 A*A
  let budget := C+4*B*E+Bp+Br
  have A0 : 0≤A := by unfold A; positivity
  have Bp0 : 0≤Bp := by unfold Bp secondScalarShiftBudget; positivity
  have Br0 : 0≤Br := by unfold Br secondScalarShiftBudget; positivity
  have νh : ν*h≤1 := (mul_le_mul ν1 h1 h0 zero_le_one).trans_eq (one_mul _)
  have h3 : h^3≤h := by nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg h),mul_le_mul_of_nonneg_right h1 h0]
  have tzsmall : ν^2*Cs*h^3≤ν*Cs*h := by
    have e := mul_le_mul ν1 h3 (by positivity) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right e (show 0≤ν*Cs by positivity)]
  have idreg (z : Plane) : ContDiffAt ℝ 2 (id:Plane→Plane) z ∧ ‖fderiv ℝ (id:Plane→Plane) z‖≤1 ∧
      ‖iteratedFDeriv ℝ 2 (id:Plane→Plane) z‖≤1 := by
    refine ⟨contDiffAt_id,by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le,?_⟩
    apply SecondVariation.norm_of_unit zero_le_one
    intro a b ha hb
    rw [show secondVariation (id:Plane→Plane) z a b=0 from SecondVariation.linear (ContinuousLinearMap.id ℝ Plane) z a b,norm_zero]
    norm_num
  have winc (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) : FiniteJetBound 2 (ν*A*h) (fun u=>W t u-u) z := by
    have j := (tz z).smul t
    rw [abs_of_nonneg ht.1] at j
    refine (((zinc z).add j).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>by dsimp [W,T,Z]; abel)
    have a := (mul_le_of_le_one_left (show 0≤ν^2*Cs*h^3 by positivity) ht.2).trans tzsmall
    unfold A
    nlinarith only [a]
  have tinc (z : Plane) : FiniteJetBound 2 (ν*A*h) (fun u=>T u-u) z :=
    (winc 1 ⟨zero_le_one,le_rfl⟩ z).congr_eventuallyEq (Eventually.of_forall fun u=>by dsimp [W]; simp only [one_smul]; abel)
  have rr (z : Plane) := second_increment_derivative_bounds (idreg z).1 (idreg z).2.1 (idreg z).2.2 (zinc z)
  have tr (z : Plane) := second_increment_derivative_bounds (idreg z).1 (idreg z).2.1 (idreg z).2.2 (tinc z)
  have wr (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) :=
    second_increment_derivative_bounds (idreg z).1 (idreg z).2.1 (idreg z).2.2 (winc t ht z)
  have fj := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref
  have f2 : ContDiff ℝ 2 f := fj.1.of_le (by decide)
  have sr : ContDiff ℝ 2 Sf := ref.1.of_le (by decide)
  have C0' : 0≤ν*A*h := by positivity
  have CA : ν*A*h≤A := by nlinarith only [mul_le_mul_of_nonneg_right νh A0]
  have df (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) : FiniteJetBound 2 (ν*A*h*secondScalarShiftBudget B 1 A)
      (fun u=>f (W t u)-f u) z :=
    (three_jet_scalar_base_difference_second (F:=id) B0 le_rfl C0' CA
      (jet_mono' fj (by decide : 3≤5) le_rfl) idreg (winc t ht) z).mono le_rfl (le_of_eq (by ring))

  have Ajet (z : Plane) (t : ℝ) (ht : t∈Icc 0 1) :
      FiniteJetBound 2 (ν^3*Bp*h^4) (Aproj t) z := by
    have j := scalar_product_second_jet (secondJet_fst (tz z)) (df t ht z)
    exact j.mono le_rfl (le_of_eq (by unfold Bp; ring))
  have der (z : Plane) (t : ℝ) : HasDerivAt (fun s=>Eproj s z) (Aproj t z) t := by
    have hd : HasDerivAt (fun s=>W s z) (T z-Z z) t :=
      by simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const (T z-Z z)).const_add (Z z))
    have e := (sr.differentiable (by decide) (W t z)).hasFDerivAt.comp_hasDerivAt t hd
    have eq : T z-Z z=(dx z,0) := by
      apply Prod.ext
      · rfl
      · exact sub_eq_zero.mpr (frozen z)
    have p : fderiv ℝ Sf (W t z) (T z-Z z)=dx z*f (W t z) := by
      rw [eq,show (dx z,(0:ℝ))=dx z • ((1,0):Plane) by simp,map_smul,smul_eq_mul]
      rfl
    rw [p] at e
    have e' := (e.sub_const (Sf (Z z))).sub (((hasDerivAt_id t).mul_const (dx z)).mul_const (f z))
    exact e'.congr_deriv (by dsimp [Aproj]; ring)
  have pr (z : Plane) : FiniteJetBound 2 (ν^3*Bp*h^4)
      (fun u=>Sf (T u)-Sf (Z u)-dx u*f u) z := by
    have j := time_integrate_local_graph_second_jet (O:=univ) (R:=Eproj) (A:=Aproj) (h:=1)
      (by positivity : 0≤ν^3*Bp*h^4) zero_le_one isOpen_univ convex_univ (mem_univ z)
      (fun u _=>by simp [Eproj,W]) (fun u _ t _=>der u t) (fun u _ t ht=>Ajet u t ht)
      (fun u _=>((sr.contDiffAt.comp u (wr 1 ⟨zero_le_one,le_rfl⟩ u).1).sub
        (sr.contDiffAt.comp u (rr u).1)).sub
        ((contDiffAt_const.mul (secondJet_fst (tz u)).regular).mul f2.contDiffAt))
    refine (j.mono le_rfl (le_of_eq (mul_one _))).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    dsimp [Eproj,W]; simp
  have Rshift (z : Plane) : FiniteJetBound 2 (ν*Br*h) (fun u=>R3 (T u)-R3 u) z :=
    (three_jet_scalar_base_difference_second (F:=id) MR0 le_rfl C0' CA
      (jet_mono' rj (by decide : 3≤5) le_rfl) idreg tinc z).mono le_rfl (le_of_eq (by unfold Br; ring))
  let pre := fun u=>d u-ν*h^3*R3 (T u)
  have preJet (z : Plane) : FiniteJetBound 2 (budget*h^4*ν) pre z := by
    have v : FiniteJetBound 2 (ν*C*h^4) (fun u=>(R u).2) z := secondJet_snd (weighted z).1
    have x : FiniteJetBound 2 (ν^2*E*h^4) (fun u=>(R u).1.1) z := secondJet_fst (weighted z).2
    have lin := scalar_product_second_jet (jet_point (jet_mono' fj (by decide : 2≤5) le_rfl) z) x
    have s := (Rshift z).smul (ν*h^3)
    rw [abs_of_nonneg (show 0≤ν*h^3 by positivity)] at s
    have b := mul_le_mul_of_nonneg_right ν1 (show 0≤4*B*ν*E*h^4 by positivity)
    have c := mul_le_mul_of_nonneg_right (pow_le_one₀ ν0 ν1 : ν^2≤1) (show 0≤ν*Bp*h^4 by positivity)
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤Br*h^4*ν by positivity)
    refine ((((v.sub lin).sub (pr z)).sub s).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    · dsimp [budget]; nlinarith only [b,c,e]
    · dsimp [pre,d,R,T,Z,dx,R3,f,relativeNormalDefect,relativeNormalOutput,numericalGraphBase,
        affineCubicDivided,affineGraphDividedLinear,dividedIncrementLinear,affineCubicXY,commonCubicSource]
      ring
  have ismall : ν*A*h≤1/2 := by
    unfold A at *
    nlinarith only [small,mul_le_mul_of_nonneg_right ν1 (show 0≤h*(Cz+Cs) by positivity)]
  have ij := second_inverse_base_bound (T:=T) C0' ismall right ir il tinc
  intro z
  have j := second_jet_comp_derivatives (g:=τ) (f:=pre) (preJet (τ z)) ir.contDiffAt (by norm_num : (1:ℝ)≤2)
    (by positivity : 0≤8*A) (ij z).1 ((ij z).2.trans (by nlinarith only [mul_le_mul_of_nonneg_right CA (by norm_num : (0:ℝ)≤8)]))
  refine (j.mono le_rfl (le_of_eq (by unfold alignedSecondCubicBudget budget Bp Br A; ring))).congr_eventuallyEq
    (Eventually.of_forall fun u=>?_)
  change d (τ u)-ν*h^3*R3 (T (τ u))=_
  rw [show T (τ u)=u from right u]
  rfl

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

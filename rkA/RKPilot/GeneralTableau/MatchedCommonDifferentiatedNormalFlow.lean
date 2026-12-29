module
public import RKPilot.GeneralTableau.MatchedCommonDifferentiatedTransportJets
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Differentiated characteristic cancellation on the actual
off-reference ambient paths. The normal output, rather than a
formal derivative of the integral weight, is differentiated. The
small base drift due to the corrected normal displacement is
retained in the exact time equation. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def correctedNormalJetBudget (M Mc L : ℝ) : ℝ :=
  M*(1+2*Mc*L)

def correctedNormalCrossBudget (M Mc Q L : ℝ) : ℝ :=
  16*L^2*Q*M*correctedNormalJetBudget M Mc L

def correctedNormalRateBudget (M MR Mc Q L : ℝ) : ℝ :=
  4*L*Mc*(correctedNormalJetBudget M Mc L+2*L*M)+2*L*MR+
    correctedNormalCrossBudget M Mc Q L

def correctedNormalTimeBudget (M MR Mc Q L K : ℝ) : ℝ :=
  4*L*Mc*correctedNormalRateBudget M MR Mc Q L+4*MR*K*L+
    correctedNormalCrossBudget M Mc Q L

set_option maxHeartbeats 3600000 in
/-- The actual ambient normal output on the corrected input, minus
the correction transported to its actual time-map base, plus the
cubic forcing. This first base jet has bound O(h⁴ν), including the
effect of the off-reference normal displacement on the base path. -/
theorem differentiated_corrected_normal_time_residual {Sf V R3 χ : Plane→ℝ}
    {w : Wing} {ν κ H K γ h M MR Mc Q L lam : ℝ}
    {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (K0 : 0≤K) (M0 : 0≤M) (MR0 : 0≤MR) (Mc0 : 0≤Mc) (Q0 : 0≤Q)
    (L1 : 1≤L) (lam0 : 0≤lam)
    (refReg : ContDiff ℝ 1 Sf) (vj : boundedJointJet 4 M V)
    (rj : boundedJointJet 5 MR R3) (cutj : boundedJointJet 1 Q χ)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, lam≤completedNormalDamping w ν κ χ Sf z)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (law : ∀ z, continuousNormalOperator w ν κ χ Sf V z=R3 z)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (sr : ContDiff ℝ 1 (correctedReferenceGraph Sf V ν h))
    (ss : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalStrip Sf)
    (sl : ∀ z u, |correctedReferenceGraph Sf V ν h z-correctedReferenceGraph Sf V ν h u|≤L*‖z-u‖) :
    let S := correctedReferenceGraph Sf V ν h
    ∀ z, FiniteJetBound 1 (correctedNormalTimeBudget M MR Mc Q L K*h^4*ν)
      (fun u=>relativeNormalOutput Sf (fun p=>g p h) (u,S u)-
        ν*h^2*V (g (u,S u) h).1+ν*h^3*R3 u) z := by
  let S := correctedReferenceGraph Sf V ν h
  let e := ν*h^2
  let c := completedNormalDamping w ν κ χ Sf
  let px := axisPartial (1,0) V
  let lift := fun z : Plane=>(z,S z)
  let Z := fun t z=>(g (lift z) t).1
  let N := fun t z=>relativeNormalOutput Sf (fun p=>g p t) (lift z)
  let U := fun t z=>N t z-e*V (Z t z)
  let X := fun t z=>e*ν*w.sign*((χ (Z t z)*N t z)*px (Z t z))
  let rhs := fun t z=>-c (Z t z)*U t z-e*R3 (Z t z)+X t z
  let Dn := correctedNormalJetBudget M Mc L
  let Jx := correctedNormalCrossBudget M Mc Q L
  let J := correctedNormalRateBudget M MR Mc Q L
  let C := correctedNormalTimeBudget M MR Mc Q L K
  have h0 := hh.1
  have e0 : 0≤e := by positivity
  have e1 : e≤1 := (mul_le_mul ν1 (pow_le_one₀ h0 h1) (sq_nonneg h) zero_le_one).trans_eq (one_mul 1)
  have eh : e*ν≤h := by
    have a := mul_le_mul_of_nonneg_right ν1 (sq_nonneg h)
    have b := mul_le_mul_of_nonneg_right (show ν*h^2≤h^2 from by simpa using a) ν0
    have d := mul_le_mul_of_nonneg_right ν1 (sq_nonneg h)
    have t := mul_le_mul_of_nonneg_right h1 h0
    dsimp [e]
    nlinarith only [b,d,t]
  have L0 := zero_le_one.trans L1
  have Dn0 : 0≤Dn := by unfold Dn correctedNormalJetBudget; positivity
  have Jx0 : 0≤Jx := by unfold Jx correctedNormalCrossBudget correctedNormalJetBudget; positivity
  have J0 : 0≤J := by unfold J correctedNormalRateBudget correctedNormalCrossBudget correctedNormalJetBudget; positivity
  have C0 : 0≤C := by unfold C correctedNormalTimeBudget correctedNormalRateBudget correctedNormalCrossBudget correctedNormalJetBudget; positivity
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have vr : ContDiff ℝ 1 V := vj.1.of_le (by decide)
  have rr : ContDiff ℝ 1 R3 := rj.1.of_le (by decide)
  have ⟨vb,vl⟩ := bounded_slope (by decide : (1:ℕ)≤4) vj
  have htime (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [Hp,ht.1],by linarith only [Hp,ht.2,hh.2]⟩
  have hsub (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc 0 H := ⟨ht.1,ht.2.trans hh.2⟩
  have Zreg (t : ℝ) (ht : t∈Icc 0 h) : ContDiff ℝ 1 (Z t) :=
    ((flow.short.regular t (htime t ht)).fst.comp lr)
  have Zlip (t : ℝ) (ht : t∈Icc 0 h) : LipschitzWith ⟨2*L,by positivity⟩ (Z t) :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [dist_eq_norm,dist_eq_norm]
      change ‖Z t z-Z t u‖≤2*L*‖z-u‖
      exact ((norm_fst_le (g (lift z) t-g (lift u) t)).trans (flow.short.lip _ _ t (htime t ht))).trans
        ((mul_le_mul_of_nonneg_left (numerical_graph_lift_lip L1 sl z u) (by norm_num)).trans_eq (by ring))
  have Zjet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 1 (2*ν*K*t*L) (fun u=>Z t u-u) z := by
    have t0 := ht.1
    apply first_jet_of_base_lipschitz (show 0≤2*ν*K*t*L by positivity) ((Zreg t ht).sub contDiff_id)
    · intro u
      have b := flow.baseTravel (lift u) t (htime t ht)
      rw [abs_of_nonneg ht.1] at b
      change ‖Z t u-u‖≤ν*K*t at b
      exact b.trans (by
        have c : 1≤2*L := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right c (show 0≤ν*K*t by positivity)])
    · intro u v
      have b := flow.baseLip (lift u) (lift v) t (htime t ht)
      rw [abs_of_nonneg ht.1] at b
      exact b.trans ((mul_le_mul_of_nonneg_left (numerical_graph_lift_lip L1 sl u v)
        (show 0≤2*ν*K*t by positivity)).trans_eq (by ring))
  have Nreg (t : ℝ) (ht : t∈Icc 0 h) : ContDiff ℝ 1 (N t) :=
    (((flow.short.regular t (htime t ht)).snd.comp lr).sub (refReg.comp (Zreg t ht)))
  have Ureg (t : ℝ) (ht : t∈Icc 0 h) : ContDiff ℝ 1 (U t) :=
    (Nreg t ht).sub (contDiff_const.mul (vr.comp (Zreg t ht)))
  have Nzero (z : Plane) : N 0 z=e*V z := by
    change (g (lift z) 0).2-Sf (g (lift z) 0).1=e*V z
    rw [flow.short.initial]
    change Sf z+e*V z-Sf z=e*V z
    ring
  have Uzero (z : Plane) : U 0 z=0 := by
    change N 0 z-e*V (g (lift z) 0).1=0
    rw [Nzero,flow.short.initial]
    exact sub_self _
  have Njet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) : FiniteJetBound 1 (e*Dn) (N t) z := by
    have t0 := ht.1
    let a := ambientNormalWeight c g t
    have weight := ambient_normal_weight_bounds Hp (hsub t ht) lam0 Mc0 flow.short cj clo
    have a1 (p : State) : 0≤a p ∧ a p≤1 :=
      ⟨(weight.1 p).1,(weight.1 p).2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg lam0 ht.1)))⟩
    have read (u : Plane) : N t u=e*(a (lift u)*V u) := by
      have b := (flow.normal (lift u) (ss u) t (hsub t ht)).1
      change N t u=a (lift u)*(Sf u+e*V u-Sf u) at b
      rw [b]
      ring
    have Mle : M≤Dn := by unfold Dn correctedNormalJetBudget; nlinarith only [mul_nonneg M0 (show 0≤2*Mc*L by positivity)]
    apply first_jet_of_base_lipschitz (mul_nonneg e0 Dn0) (Nreg t ht)
    · intro u
      rw [read,Real.norm_eq_abs,abs_mul,abs_of_nonneg e0,abs_mul,abs_of_nonneg (a1 _).1]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (a1 _).2 (vb u) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]; exact Mle)) e0
    · intro u v
      rw [Real.norm_eq_abs,read,read,←mul_sub,abs_mul,abs_of_nonneg e0]
      rw [mul_assoc e Dn]
      apply mul_le_mul_of_nonneg_left _ e0
      rw [show a (lift u)*V u-a (lift v)*V v=a (lift u)*(V u-V v)+(a (lift u)-a (lift v))*V v by ring]
      have ap := (weight.2 (lift u) (lift v)).trans
        (mul_le_mul_of_nonneg_left (numerical_graph_lift_lip L1 sl u v) (show 0≤2*Mc*t by positivity))
      calc
        _≤|a (lift u)*(V u-V v)|+|(a (lift u)-a (lift v))*V v| := abs_add_le ..
        _≤1*(M*‖u-v‖)+(2*Mc*t*(L*‖u-v‖))*M := by
          rw [abs_mul,abs_of_nonneg (a1 _).1,abs_mul]
          exact add_le_add (mul_le_mul (a1 _).2 (vl u v) (abs_nonneg _) zero_le_one)
            (mul_le_mul ap (vb v) (abs_nonneg _) (by positivity))
        _≤_ := by
          have b := mul_le_mul_of_nonneg_right (ht.2.trans h1) (show 0≤2*Mc*L*‖u-v‖*M by positivity)
          unfold Dn correctedNormalJetBudget
          nlinarith only [b]
  have over (f : Plane→ℝ) (A : ℝ) (fj : boundedJointJet 1 A f) (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 1 (2*L*A) (fun u=>f (Z t u)) z :=
    (scalar_over_base_jet (show 1≤2*L by linarith) fj (Zreg t ht).contDiffAt
      (norm_fderiv_le_of_lipschitz ℝ (Zlip t ht))).mono le_rfl (by ring_nf; rfl)
  have c1 (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) := over c Mc (jet_mono' cj (by decide : 1≤5) le_rfl) t ht z
  have r1 (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) := over R3 MR (jet_mono' rj (by decide : 1≤5) le_rfl) t ht z
  have v1 (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) := over V M (jet_mono' vj (by decide : 1≤4) le_rfl) t ht z
  have pxj : boundedJointJet 1 M px :=
    jet_mono' (axis_partial_jet (n:=3) (d:=(1,0)) (by norm_num [Prod.norm_def]) vj) (by decide) le_rfl
  have Xjet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) : FiniteJetBound 1 (e*(e*ν)*Jx) (X t) z := by
    have a := scalar_product_first_jet (over χ Q cutj t ht z) (Njet t ht z)
    have b := scalar_product_first_jet a (over px M pxj t ht z)
    have b' := b.smul (e*ν*w.sign)
    rw [abs_mul,abs_mul,abs_of_nonneg e0,abs_of_nonneg ν0,
      show |w.sign|=1 by cases w <;> norm_num [Wing.sign],mul_one] at b'
    refine b'.mono le_rfl ?_
    unfold Jx correctedNormalCrossBudget Dn
    apply le_of_eq
    ring
  have Uinitial (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 1 (e*(Dn+2*L*M)) (U t) z := by
    have a := (v1 t ht z).smul e
    rw [abs_of_nonneg e0] at a
    exact ((Njet t ht z).sub a).mono le_rfl (by ring_nf; rfl)
  have der (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun u=>U u z) (rhs t z) t := by
    have gd := flow.exactRate (lift z) (ss z) t (htime t ht)
    let p := g (lift z) t
    let a := (canonicalCompletedField w ν κ χ Sf p.1 p.2).1
    have zd : HasDerivAt (fun u=>Z u z) (a,0) t := gd.fst
    have nd : HasDerivAt (fun u=>N u z) (-c (Z t z)*N t z) t :=
      completed_normal_path tang (refReg.differentiable (by decide) (Z t z)) zd gd.snd
    have vd := (vr.differentiable (by decide) (Z t z)).hasFDerivAt.comp_hasDerivAt t zd
    have dd := nd.sub (vd.const_mul e)
    apply dd.congr_deriv
    have lin : fderiv ℝ V (Z t z) (a,0)=a*px (Z t z) := by
      rw [show ((a,0):Plane)=a • ((1,0):Plane) by simp,map_smul,smul_eq_mul]
      rfl
    rw [lin]
    have ab : a=completedBaseSpeed w ν χ Sf (Z t z)-ν*w.sign*χ (Z t z)*N t z :=
      completed_base_normal_form w ν κ χ Sf p.1 p.2
    rw [ab]
    have l := law (Z t z)
    change completedBaseSpeed w ν χ Sf (Z t z)*px (Z t z)+c (Z t z)*V (Z t z)=R3 (Z t z) at l
    dsimp only [rhs,U,X]
    linear_combination -e*l
  have rhsInitial (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) : FiniteJetBound 1 (e*J) (rhs t) z := by
    have a := (scalar_product_first_jet (c1 t ht z) (Uinitial t ht z)).neg
    have b := (r1 t ht z).smul e
    rw [abs_of_nonneg e0] at b
    have cross := (Xjet t ht z).mono le_rfl (show e*(e*ν)*Jx≤e*Jx by
      have s := (mul_le_mul e1 ν1 ν0 zero_le_one).trans_eq (one_mul 1)
      nlinarith only [mul_le_mul_of_nonneg_right s (show 0≤e*Jx by positivity)])
    refine (((a.sub b).add cross).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · unfold J correctedNormalRateBudget Dn Jx
      apply le_of_eq
      ring
    · dsimp [rhs]
      ring
  have Ujet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) : FiniteJetBound 1 (e*J*t) (U t) z :=
    time_integrate_base_first_jet (mul_nonneg e0 J0) ht.1 Uzero
      (fun u s hs=>der u s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun u s hs=>rhsInitial s ⟨hs.1,hs.2.trans ht.2⟩ u) (Ureg t ht) z
  let E := fun t z=>U t z+(e*t)*R3 z
  let E' := fun t z=>-c (Z t z)*U t z-e*(R3 (Z t z)-R3 z)+X t z
  have Ezero (z : Plane) : E 0 z=0 := by simp [E,Uzero]
  have Eder (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) : HasDerivAt (fun u=>E u z) (E' t z) t := by
    have a := (((hasDerivAt_id t).const_mul e).mul_const (R3 z))
    have d := (der z t ht).add a
    apply d.congr_deriv
    dsimp [rhs,E']
    ring
  have Ej (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) : FiniteJetBound 1 (e*h*C) (E' t) z := by
    have t0 := ht.1
    have a := (scalar_product_first_jet (c1 t ht z) (Ujet t ht z)).neg
    have b := two_jet_scalar_base_difference (f:=R3) (F:=id) MR0 zero_le_one
      (jet_mono' rj (by decide : 2≤5) le_rfl) (Zreg t ht).contDiffAt contDiffAt_id
      (by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le) (Zjet t ht z)
    have b' := b.smul e
    rw [abs_of_nonneg e0] at b'
    have step := mul_le_mul_of_nonneg_right ht.2 (show 0≤e*(4*L*Mc*J+4*MR*K*L) by positivity)
    have nv := mul_le_mul_of_nonneg_right ν1 (show 0≤4*e*MR*K*t*L by positivity)
    have xx := mul_le_mul_of_nonneg_right eh (show 0≤e*Jx by positivity)
    refine (((a.sub b').add (Xjet t ht z)).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    · unfold C correctedNormalTimeBudget
      change 2*(2*L*Mc)*(e*J*t)+e*((1+1)*MR*(2*ν*K*t*L))+e*(e*ν)*Jx≤
        e*h*(4*L*Mc*J+4*MR*K*L+Jx)
      nlinarith only [step,nv,xx]
    · dsimp [E']
      ring
  have endReg : ContDiff ℝ 1 (E h) :=
    (Ureg h ⟨h0,le_rfl⟩).add (contDiff_const.mul rr)
  have final := time_integrate_base_first_jet (show 0≤e*h*C by positivity) h0 Ezero Eder Ej endReg
  change ∀ z, FiniteJetBound 1 (C*h^4*ν) (fun u=>N h u-e*V (Z h u)+ν*h^3*R3 u) z
  intro z
  refine ((final z).mono le_rfl (by dsimp [e]; ring_nf; rfl)).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  dsimp [E,U,e]
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

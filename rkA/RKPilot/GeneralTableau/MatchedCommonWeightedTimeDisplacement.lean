module
public import RKPilot.GeneralTableau.MatchedCommonWeightedStageCubic
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! The actual time path on the corrected graph has ν-small full
divided displacement in its first base jet. This uses the exact
normal equation and the actual small base increment; it is not
inferred from the value estimate of the displacement. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def correctedTimeDisplacementBudget (B M Mc L K : ℝ) : ℝ :=
  2*K*L+4*B*K*L+4*L*Mc*correctedNormalJetBudget M Mc L

set_option maxHeartbeats 3500000 in
theorem corrected_time_weighted_displacement {Sf V χ : Plane→ℝ}
    {w : Wing} {ν κ H K γ h B M Mc L lam : ℝ}
    {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (K0 : 0≤K) (B0 : 0≤B) (M0 : 0≤M) (Mc0 : 0≤Mc) (L1 : 1≤L) (lam0 : 0≤lam)
    (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, lam≤completedNormalDamping w ν κ χ Sf z)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (sr : ContDiff ℝ 1 (correctedReferenceGraph Sf V ν h))
    (ss : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalStrip Sf)
    (sl : ∀ z u, |correctedReferenceGraph Sf V ν h z-correctedReferenceGraph Sf V ν h u|≤L*‖z-u‖) :
    let S := correctedReferenceGraph Sf V ν h
    ∀ t∈Icc 0 h, ∀ z,
      FiniteJetBound 1 (ν*correctedTimeDisplacementBudget B M Mc L K*t)
        (fun u=>g (u,S u) t-(u,S u)) z := by
  let S := correctedReferenceGraph Sf V ν h
  let e := ν*h^2
  let c := completedNormalDamping w ν κ χ Sf
  let lift := fun z : Plane=>(z,S z)
  let Z := fun t z=>(g (lift z) t).1
  let N := fun t z=>relativeNormalOutput Sf (fun p=>g p t) (lift z)
  let Dn := correctedNormalJetBudget M Mc L
  let C := correctedTimeDisplacementBudget B M Mc L K
  have h0 := hh.1
  have L0 := zero_le_one.trans L1
  have e0 : 0≤e := by positivity
  have en : e≤ν := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 : h^2≤1) ν0).trans_eq (mul_one _)
  have Dn0 : 0≤Dn := by unfold Dn correctedNormalJetBudget; positivity
  have C0 : 0≤C := by unfold C correctedTimeDisplacementBudget correctedNormalJetBudget; positivity
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have fr : ContDiff ℝ 1 Sf := ref.1.of_le (by decide)
  have vr : ContDiff ℝ 1 V := vj.1.of_le (by decide)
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
    (((flow.short.regular t (htime t ht)).snd.comp lr).sub (fr.comp (Zreg t ht)))
  have Nzero (z : Plane) : N 0 z=e*V z := by
    change (g (lift z) 0).2-Sf (g (lift z) 0).1=e*V z
    rw [flow.short.initial]
    change Sf z+e*V z-Sf z=e*V z
    ring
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
      rw [Real.norm_eq_abs,read,read,←mul_sub,abs_mul,abs_of_nonneg e0,mul_assoc e Dn]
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
  have nd (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun u=>N u z) (-c (Z t z)*N t z) t := by
    have d := flow.exactRate (lift z) (ss z) t (htime t ht)
    exact completed_normal_path tang (fr.differentiable (by decide) (Z t z)) d.fst d.snd
  have Ajet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 1 (e*(4*L*Mc*Dn)) (fun u=>-c (Z t u)*N t u) z := by
    have c1 := scalar_over_base_jet (z:=z) (show 1≤2*L by linarith)
      (jet_mono' cj (by decide : 1≤5) le_rfl) (Zreg t ht).contDiffAt (norm_fderiv_le_of_lipschitz ℝ (Zlip t ht))
    refine (((scalar_product_first_jet c1 (Njet t ht z)).neg).mono le_rfl (by apply le_of_eq; ring)).congr_eventuallyEq
      (Eventually.of_forall fun u=>by dsimp [c]; ring)
  have Nj (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 1 (e*(4*L*Mc*Dn)*t) (fun u=>N t u-e*V u) z :=
    time_integrate_base_first_jet (show 0≤e*(4*L*Mc*Dn) by positivity) ht.1
      (fun u=>sub_eq_zero.mpr (Nzero u))
      (fun u s hs=>(nd u s ⟨hs.1,hs.2.trans ht.2⟩).sub_const (e*V u))
      (fun u s hs=>Ajet s ⟨hs.1,hs.2.trans ht.2⟩ u) ((Nreg t ht).sub (contDiff_const.mul vr)) z
  change ∀ t∈Icc 0 h, ∀ z, FiniteJetBound 1 (ν*C*t) (fun u=>g (lift u) t-lift u) z
  intro t ht z
  have t0 := ht.1
  have a := two_jet_scalar_base_difference (f:=Sf) (F:=id) B0 zero_le_one (jet_mono' ref (by decide : 2≤6) le_rfl)
    (Zreg t ht).contDiffAt contDiffAt_id (by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le) (Zjet t ht z)
  have b := (Nj t ht z)
  have vj' : FiniteJetBound 1 (ν*C*t) (fun u=>(g (lift u) t).2-S u) z := by
    refine ((a.add b).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    · unfold C correctedTimeDisplacementBudget
      have b := mul_le_mul_of_nonneg_right en (show 0≤4*L*Mc*Dn*t by positivity)
      nlinarith only [b,mul_nonneg (show 0≤2*ν*K*t by positivity) L0]
    · dsimp [N,Z,relativeNormalOutput,S,e,correctedReferenceGraph]
      ring
  have xj : FiniteJetBound 1 (ν*C*t) (fun u=>Z t u-u) z :=
    (Zjet t ht z).mono le_rfl (by
      unfold C correctedTimeDisplacementBudget
      have e := mul_nonneg (show 0≤ν*t by positivity) (show 0≤4*B*K*L+4*L*Mc*Dn by positivity)
      nlinarith only [e])
  exact xj.prodMk vj'

/-- Time integration on a local convex base neighborhood, with
actual state differences before taking the derivative. -/
theorem time_integrate_local_graph_first_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set Plane} {z : Plane} {R A : ℝ→Plane→Y} {C h : ℝ}
    (C0 : 0≤C) (h0 : 0≤h) (op : IsOpen O) (cv : Convex ℝ O) (hz : z∈O)
    (zero : ∀ u∈O, R 0 u=0)
    (der : ∀ u∈O, ∀ t∈Icc 0 h, HasDerivAt (fun s=>R s u) (A t u) t)
    (jets : ∀ u∈O, ∀ t∈Icc 0 h, FiniteJetBound 1 C (A t) u)
    (reg : ContDiffAt ℝ 1 (R h) z) :
    FiniteJetBound 1 (C*h) (R h) z := by
  have hm : h∈Icc 0 h := ⟨h0,le_rfl⟩
  have zm : (0:ℝ)∈Icc 0 h := ⟨le_rfl,h0⟩
  have val := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(der z hz t ht).hasDerivWithinAt) (fun t ht=>(jets z hz t ht).value) zm hm
  rw [zero z hz,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg h0] at val
  have lip : LipschitzOnWith ⟨C*h,mul_nonneg C0 h0⟩ (R h) O := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have b (t : ℝ) (ht : t∈Icc 0 h) : ‖A t u-A t v‖≤C*‖u-v‖ :=
      cv.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx=>(jets x hx t ht).regular.differentiableAt (by decide))
        (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (jets x hx t ht).bound 1 le_rfl) hv hu
    have e := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht=>((der u hu t ht).sub (der v hv t ht)).hasDerivWithinAt) b zm hm
    change ‖R h u-R h v-(R 0 u-R 0 v)‖≤C*‖u-v‖*‖h-0‖ at e
    rw [zero u hu,zero v hv,sub_self,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg h0] at e
    rw [dist_eq_norm,dist_eq_norm]
    change ‖R h u-R h v‖≤C*h*‖u-v‖
    exact e.trans_eq (by ring)
  exact firstJet_of reg val (norm_fderiv_le_of_lipschitzOn ℝ (op.mem_nhds hz) lip)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

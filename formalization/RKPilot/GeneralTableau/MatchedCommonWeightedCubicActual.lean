module
public import RKPilot.GeneralTableau.MatchedCommonWeightedCubicProjection
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Instantiate the cubic first-jet calculation on the actual
common-map completion. In particular, the time path and the
simultaneous RK stage branch use the same corrected physical input,
and the entire local time path is in the old agreement buffer. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def correctedCubicAffineBudget (P Bt Ks B M Mc L K A : ℝ) : ℝ :=
  let Af := affineTangencyBudget P B M
  let Jf := 2*P*L
  let Jr := 2*Bt*Ks*L
  let C := correctedTimeDisplacementBudget B M Mc L K
  let Jt := weightedAffineTimeJetBudget P C
  weightedStageThirdBudget P Bt Af Jr Jf+
    weightedAffineTimeThirdBudget P C Jt Jf+
    affineCorrectionCubicBudget P A Jf M

def correctedCubicDividedBudget (P Bt Ks B M Mc L K A : ℝ) : ℝ :=
  dividedCubicIncrementBudget P (correctedCubicAffineBudget P Bt Ks B M Mc L K A)
    (affineXYJetBudget P B A) (2*Bt*Ks*L)
    (weightedAffineTimeJetBudget P (correctedTimeDisplacementBudget B M Mc L K))

set_option maxHeartbeats 5000000 in
/-- The actual fourth-order first joint base jet of the numerical
minus ambient-time increment restricted to the corrected graph,
with its separate ν² base bound. The sole local construction is
an open neighborhood of each point of the closed cutoff support;
the physical sections, maps and stage selector are untouched. -/
theorem actual_corrected_weighted_cubic_increment {n : ℕ} {T : Table n} {U : Uniform}
    {w : Wing} {m ν h H κ γ K P Bt Ks B M Mc L A Q strip : ℝ}
    {Sf V : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    {RK : State→State} (buf : CompletionBuffer U w m)
    (valid : U.valid) (mp : 0<m) (ms : m≤U.δ/512)
    (νp : 0<ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (K1 : 1≤K) (P1 : 1≤P) (Bt1 : 1≤Bt) (Ks1 : 1≤Ks) (B0 : 0≤B)
    (M0 : 0≤M) (Mc0 : 0≤Mc) (L1 : 1≤L) (BL : B≤L) (A0 : 0≤A) (Q0 : 0≤Q)
    (move : 4*h*K≤min m (1/32:ℝ)) (small : h*Bt*Ks≤1/4) (smallA : h*Bt*(4*P+1)≤1/2)
    (ord : orderTwo T) (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (ha : |Cubic.alpha T|≤A) (hb : |Cubic.beta T|≤A)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤Ks)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤Ks*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ buf.χ₁ Sf))
    (clo : ∀ z, 0≤completedNormalDamping w ν κ buf.χ₁ Sf z)
    (tang : ∀ z, buf.χ₁ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (flow : AmbientTimeData w ν κ H K γ buf.χ₁ Sf sat g refg)
    (sfBound : ∀ z, |Sf z|≤strip)
    (sampleBound : ∀ p∈ambientSample U strip, ‖p‖≤P)
    (sr : ContDiff ℝ 1 (correctedReferenceGraph Sf V ν h))
    (ss : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalStrip Sf)
    (sl : ∀ z u, |correctedReferenceGraph Sf V ν h z-correctedReferenceGraph Sf V ν h u|≤L*‖z-u‖)
    (cut : boundedJointJet 1 Q buf.χ₀)
    (anchor : ∀ p : State, |p.2|<strip+2 →
      anchoredDifference buf.χ₀ Sf (localDifference RK (fun q=>g q h)) p=
        maskedDifference buf.χ₀ (localDifference RK (fun q=>g q h)) p)
    (actual : ∀ p∈normalStrip Sf, buf.χ₀ p.1≠0 → RK p=scaledDividedMap T ν (w.sign*h) p) :
    let Sc := correctedReferenceGraph Sf V ν h
    let time := fun p=>g p h
    let map := ambientCommonMap buf.χ₀ Sf RK time
    let R := fun u=>map (u,Sc u)-time (u,Sc u)-
      (buf.χ₀ u*(ν*(w.sign*h)^3)) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u
    ∀ z, FiniteJetBound 1 (ν*(2*Q*correctedCubicDividedBudget P Bt Ks B M Mc L K A)*h^4) R z ∧
      FiniteJetBound 1 (ν^2*(2*Q*correctedCubicAffineBudget P Bt Ks B M Mc L K A)*h^4) (fun u=>(R u).1) z := by
  let Sc := correctedReferenceGraph Sf V ν h
  let lift := fun z : Plane=>(z,Sc z)
  let time := fun p=>g p h
  let map := ambientCommonMap buf.χ₀ Sf RK time
  let σ := w.sign*h
  let F := affineGraphConstant ν Sc
  let Jf := 2*P*L
  let Af := affineTangencyBudget P B M
  let Jr := 2*Bt*Ks*L
  let C := correctedTimeDisplacementBudget B M Mc L K
  let Jt := weightedAffineTimeJetBudget P C
  let Cxy := affineXYJetBudget P B A
  let Cr := weightedStageThirdBudget P Bt Af Jr Jf
  let Cf := weightedAffineTimeThirdBudget P C Jt Jf
  let Cc := affineCorrectionCubicBudget P A Jf M
  let E := Cr+Cf+Cc
  let Cd := dividedCubicIncrementBudget P E Cxy Jr Jt
  have h0 := hh.1
  have K0 := zero_le_one.trans K1
  have P0 := zero_le_one.trans P1
  have Bt0 := zero_le_one.trans Bt1
  have Ks0 := zero_le_one.trans Ks1
  have L0 := zero_le_one.trans L1
  have Jf0 : 0≤Jf := by positivity
  have Af0 : 0≤Af := by unfold Af affineTangencyBudget; positivity
  have Jr0 : 0≤Jr := by positivity
  have C0 : 0≤C := by unfold C correctedTimeDisplacementBudget correctedNormalJetBudget; positivity
  have Jt0 : 0≤Jt := by unfold Jt weightedAffineTimeJetBudget; positivity
  have Cxy0 : 0≤Cxy := by unfold Cxy affineXYJetBudget; positivity
  have Cr0 : 0≤Cr := by unfold Cr weightedStageThirdBudget weightedStageSecondBudget weightedStageFirstBudget; positivity
  have Cf0 : 0≤Cf := by unfold Cf weightedAffineTimeThirdBudget weightedAffineTimeSecondBudget; positivity
  have Cc0 : 0≤Cc := by unfold Cc affineCorrectionCubicBudget; positivity
  have E0 : 0≤E := by positivity
  have Cd0 : 0≤Cd := by unfold Cd dividedCubicIncrementBudget; positivity
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have σabs : |σ|=h := by dsimp [σ]; rw [abs_mul,sg,one_mul,abs_of_nonneg h0]
  have htime (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,Hp],by linarith only [ht.2,hh.2,Hp]⟩
  have sr0 : ContDiff ℝ 1 Sf := ref.1.of_le (by decide)
  have sl0 (z u : Plane) : |Sf z-Sf u|≤L*‖z-u‖ :=
    ((bounded_slope (by decide : 1≤6) ref).2 z u).trans (mul_le_mul_of_nonneg_right BL (norm_nonneg _))
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have cap (z : Plane) : |Sc z|≤strip+1 := by
    have e := abs_add_le (Sc z-Sf z) (Sf z)
    rw [sub_add_cancel] at e
    have v : |Sc z-Sf z|≤1 := ss z
    linarith only [e,v,sfBound z]
  have disp := corrected_time_weighted_displacement (lam:=0) νp.le Hp hh h1 K0 B0 M0 Mc0 L1 le_rfl
    ref vj cj clo tang flow sr ss sl
  have fj {z : Plane} (pbd : ‖lift z‖≤P) : FiniteJetBound 1 Jf F z :=
    graph_restricted_first_jet L1 sr sl (scaled_constant_first_jet νp.le ν1 P1 pbd)
  have localJet (z : Plane) (hs : z∈tsupport buf.χ₀) :
      let R := fun u=>scaledDividedMap T ν σ (lift u)-time (lift u)-
        (ν*σ^3) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u
      FiniteJetBound 1 (ν*Cd*h^4) R z ∧ FiniteJetBound 1 (ν^2*E*h^4) (fun u=>(R u).1) z := by
    let b := min m (1/32:ℝ)
    have bp : 0<b := lt_min mp (by norm_num)
    have closed := defect_tsupport_subset buf hs
    have mem : lift z∈ambientSample U strip := defect_base_in_sample valid ms closed ((cap z).trans_lt (by linarith))
    have mf : (z,Sf z)∈ambientSample U strip := defect_base_in_sample valid ms closed ((sfBound z).trans_lt (by linarith))
    have op : IsOpen (lift ⁻¹' ambientSample U strip) := (ambient_sample_open U strip).preimage lr.continuous
    obtain ⟨e,ep,sub⟩ := Metric.isOpen_iff.mp op z mem
    let ε := min e (b/4)
    have εp : 0<ε := lt_min ep (by positivity)
    have εe : ε≤e := min_le_left ..
    have εb : ε≤b/4 := min_le_right ..
    let O := ball z ε
    have zm : z∈O := mem_ball_self εp
    have pm (u : Plane) (hu : u∈O) : lift u∈ambientSample U strip := sub (ball_subset_ball εe hu)
    have pb (u : Plane) (hu : u∈O) : ‖lift u‖≤P := sampleBound _ (pm u hu)
    have xb (u : Plane) (hu : u∈O) : |u.1|≤P := (norm_fst_le u).trans ((norm_fst_le (lift u)).trans (pb u hu))
    obtain ⟨v,hv,vd⟩ := Metric.mem_closure_iff.mp hs (b/4) (by positivity)
    have vz : ‖z-v‖<b/4 := by rwa [dist_eq_norm] at vd
    have nz : buf.χ₀ v≠0 := hv
    have buffer (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
        buf.χ₁ (g (lift u) t).1=1 := by
      apply buf.buffer v nz
      have tr := flow.baseTravel (lift u) t (htime t ht)
      rw [abs_of_nonneg ht.1] at tr
      have trb : ‖(g (lift u) t).1-u‖≤h*K := tr.trans (by
        have a := mul_le_mul ν1 ht.2 ht.1 zero_le_one
        nlinarith only [mul_le_mul_of_nonneg_right a K0])
      have ud : ‖u-z‖<ε := by
        change u∈ball z ε at hu
        simpa only [mem_ball,dist_eq_norm] using hu
      have hb : h*K≤b/4 := by linarith only [move]
      calc
        ‖(g (lift u) t).1-v‖=‖((g (lift u) t).1-u)+((u-z)+(z-v))‖ := by congr 1; abel
        _≤‖(g (lift u) t).1-u‖+‖(u-z)+(z-v)‖ := norm_add_le ..
        _≤h*K+(ε+b/4) := add_le_add trb ((norm_add_le ..).trans (add_le_add ud.le vz.le))
        _≤b := by linarith only [hb,εb,bp]
    have tn : ∀ᶠ u in 𝓝 z, u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0 :=
      (show ∀ᶠ u in 𝓝 z,u∈O from isOpen_ball.mem_nhds zm).mono fun u hu=>by
        have a := buffer u hu 0 ⟨le_rfl,h0⟩
        rw [flow.short.initial] at a
        exact tang u (by change buf.χ₁ (lift u).1≠0; rw [a]; norm_num)
    have timeRate (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
        HasDerivAt (g (lift u)) (w.sign • localDividedRate ν (g (lift u) t)) t := by
      apply (flow.exactRate (lift u) (ss u) t (htime t ht)).congr_deriv
      unfold dividedAmbientRate canonicalCompletedField localDividedRate
      rw [buffer u hu t ht]
      apply Prod.ext
      · apply Prod.ext
        · dsimp; ring
        · simp
      · dsimp; ring
    have fj' : FiniteJetBound 1 Jf (affineGraphConstant ν Sf) z :=
      graph_restricted_first_jet L1 sr0 sl0 (scaled_constant_first_jet νp.le ν1 P1 (sampleBound _ mf))
    have aj := corrected_affine_tangent_first_jet νp.le ν1 (pow_le_one₀ h0 h1) P1 (xb z zm) B0 M0 ref vj tn
    have rk := weighted_affine_scaled_stage_cubic (T:=T) νp.le ν1 P1 Bt1 Ks1 L1 Jf0 Af0
      (σabs ▸ h1) (σabs ▸ small) (σabs ▸ smallA) ord row wt bound lip reg sr sl (pb z zm) (fj (pb z zm)) aj
    have rk' : FiniteJetBound 1 (Jr*h) (fun u=>scaledStageOutput T ν σ (lift u)) z ∧
        FiniteJetBound 1 (ν*Cr*h^4) (fun u=>scaledStageOutput T ν σ (lift u)-
          affineThirdPolynomial ν σ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) Sc u) z := by
      simpa only [σabs,Jr,Cr] using rk
    have ft := weighted_affine_time_cubic (O:=O) νp ν1 h0 h1 P1 C0 Jf0 isOpen_ball (convex_ball z ε)
      xb sr (fun t ht=>flow.short.regular t (htime t ht)) flow.short.initial timeRate
      (fun u _ t ht=>flow.frozen (lift u) t (htime t ht))
      (fun t ht u _=>disp t ht u) (fun u hu=>fj (pb u hu)) z zm
    have coef := corrected_affine_cubic_coefficient_jet νp.le ν1 P1 (xb z zm) A0 Jf0 M0 ha hb vj (fj (pb z zm)) fj' tn
    have dj := weighted_affine_cubic_defect_jet (T:=T) νp.le h0 h1 σabs Cc0 rk'.2 ft.2 coef
    have xy := affine_cubic_xy_first_jet νp.le ν1 P1 (xb z zm) B0 A0 ha hb ref
    have j := divided_weighted_cubic_increment_jet νp.le ν1 h0 h1 σabs P1 (xb z zm) E0 Cxy0 Jr0 Jt0
      rk'.1 ft.1 xy dj (S:=Sc)
    have fe (u : Plane) : time (lift u)=affineIncrementState ν (lift u) (affineTimeReadback ν (lift u) (time (lift u))) :=
      affine_time_divided_readback νp (flow.frozen (lift u) h (htime h ⟨h0,le_rfl⟩))
    have eq (u : Plane) : affineIncrementState ν (lift u) (scaledStageOutput T ν σ (lift u))-
        affineIncrementState ν (lift u) (affineTimeReadback ν (lift u) (time (lift u)))-
        (ν*σ^3) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u =
        scaledDividedMap T ν σ (lift u)-time (lift u)-(ν*σ^3) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u := by
      rw [←fe u]
      rfl
    exact ⟨j.1.congr_eventuallyEq (Eventually.of_forall eq),
      j.2.congr_eventuallyEq (Eventually.of_forall fun u=>congrArg Prod.fst (eq u))⟩
  have id (u : Plane) : map (lift u)-time (lift u)=buf.χ₀ u • (scaledDividedMap T ν σ (lift u)-time (lift u)) := by
    unfold map ambientCommonMap commonMap
    rw [anchor (lift u) ((cap u).trans_lt (by linarith))]
    change time (lift u)+buf.χ₀ u • (RK (lift u)-time (lift u))-time (lift u)=_
    by_cases hz : buf.χ₀ u=0
    · simp [hz]
    · rw [actual (lift u) (ss u) hz]; abel
  have j := masked_weighted_cubic_increment_jet (ν:=ν) (h:=h) (τ:=σ) (S:=Sc)
    νp.le h0 Cd0 E0 Q0 cut id localJet
  dsimp only
  intro z
  exact ⟨(j z).1.mono le_rfl (le_of_eq (by unfold Cd correctedCubicDividedBudget correctedCubicAffineBudget E Cr Cf Cc Jf Af Jr C Jt Cxy; ring)),
    (j z).2.mono le_rfl (le_of_eq (by unfold correctedCubicAffineBudget E Cr Cf Cc Jf Af Jr C Jt; ring))⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

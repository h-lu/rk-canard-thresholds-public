module
public import RKPilot.GeneralTableau.MatchedCommonStageThirdJet
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeHessianCenter
import all RKPilot.GeneralTableau.MatchedCommonTimeSecondJet
import all RKPilot.GeneralTableau.MatchedCommonAmbientFlow
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCommonAmbientField

/-! Third field jet on the actual height room and second variation
of the same short time trajectories. The augmented variation is
taken in the original ambient state, without changing the flow
or projecting onto the reference graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

private theorem precompose_unit_jet_three {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→ℝ} {C : ℝ}
    (j : ∀ x, FiniteJetBound 3 C f x) (C0 : 0≤C) (A : F→L[ℝ] E) (A1 : ‖A‖≤1) :
    ∀ x, FiniteJetBound 3 C (fun p=>f (A p)) x := by
  have reg : ContDiff ℝ 3 f := contDiff_iff_contDiffAt.mpr fun p=>(j p).regular
  intro p
  refine ⟨(reg.comp A.contDiff).contDiffAt,fun k hk=>?_⟩
  change ‖iteratedFDeriv ℝ k (f ∘ A) p‖≤C
  rw [A.iteratedFDeriv_comp_right reg p (by exact_mod_cast hk)]
  have e := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ k f (A p))
    (fun _=>A)
  refine e.trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  calc _≤C*1 := mul_le_mul ((j (A p)).bound k hk)
        (pow_le_one₀ (norm_nonneg _) A1) (by positivity) C0
    _=_ := mul_one _

theorem uniform_ambient_rate_third_jet {U : Uniform} {w : Wing} {m B M Mc A : ℝ}
    (buf : CompletionBuffer U w m) (_B0 : 0≤B) (M1 : 1≤M) (Mc1 : 1≤Mc) (A0 : 0≤A) :
    ∃ K≥(1:ℝ), ∀ {ν κ : ℝ} {Sf : Plane→ℝ}, ν∈Icc 0 1 →
        boundedJointJet 6 B Sf →
        boundedJointJet 5 (ν*M) (completedBaseSpeed w ν buf.χ₁ Sf) →
        boundedJointJet 5 Mc (completedNormalDamping w ν κ buf.χ₁ Sf) →
        ∀ p : State, |p.2|≤A+2 → FiniteJetBound 3 K (ambientCompletedRate w ν κ buf.χ₁ Sf id) p := by
  let D := A+2
  have D1 : 1≤D := by unfold D; linarith
  have compact : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Q,Q1,jχ⟩ := masked_joint_jet (n:=3) compact (fun z nz=>(buf.support₁ z nz).2)
    (f:=fun _=>1) (by simpa using buf.smooth₁)
  simp only [mul_one] at jχ
  have Q0 := zero_le_one.trans Q1
  have D0 := zero_le_one.trans D1
  have M0 := zero_le_one.trans M1
  have Mc0 := zero_le_one.trans Mc1
  have B0 := _B0
  let Ka := M+8*Q*(D+B)
  let K := 1+Ka+8*B*Ka+8*Mc*(D+B)
  have Ka0 : 0≤Ka := by positivity
  have K1 : 1≤K := by
    dsimp [K]
    linarith only [Ka0,mul_nonneg (show 0≤8*B by positivity) Ka0,
      mul_nonneg (show 0≤8*Mc by positivity) (add_nonneg D0 B0)]
  have KaK : Ka≤K := by
    dsimp [K]
    linarith only [mul_nonneg (show 0≤8*B by positivity) Ka0,
      mul_nonneg (show 0≤8*Mc by positivity) (add_nonneg D0 B0)]
  refine ⟨K,K1,fun {ν κ Sf} hn sj bj cj=>?_⟩
  let fst := ContinuousLinearMap.fst ℝ Plane ℝ
  let snd := ContinuousLinearMap.snd ℝ Plane ℝ
  have jf := precompose_unit_jet_three (fun z=>jet_point (jet_mono' sj (show (3:ℕ)≤6 by decide) le_rfl) z)
    B0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have jx := precompose_unit_jet_three (fun z=>jet_point (jet_mono'
    (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) sj)
      (show (3:ℕ)≤5 by decide) le_rfl) z) B0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have jS (p : State) (hp : |p.2|≤D) : FiniteJetBound 3 D (fun q : State=>q.2) p :=
    FiniteJetBound.linear snd
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_snd_le q)).trans D1) hp 3
  have cut := precompose_unit_jet_three (jet_point jχ) Q0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have b := precompose_unit_jet_three (jet_point (jet_mono' bj (show (3:ℕ)≤5 by decide) le_rfl))
    (mul_nonneg hn.1 M0) fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have c := precompose_unit_jet_three (jet_point (jet_mono' cj (show (3:ℕ)≤5 by decide) le_rfl))
    Mc0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  intro p hp
  have data : FiniteJetBound 3 K (ambientCompletedRate w ν κ buf.χ₁ Sf id) p := by
    have n := (jS p hp).sub (jf p)
    have n0 : 0≤D+B := add_nonneg D0 B0
    have q := ((cut p).mul n).smul (ν*w.sign)
    rw [abs_mul,abs_of_nonneg hn.1,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],mul_one,
      max_eq_right Q0,max_eq_right n0,show (2:ℝ)^3=8 by norm_num] at q
    let a := fun p : State=>completedBaseSpeed w ν buf.χ₁ Sf p.1-
      ν*w.sign*buf.χ₁ p.1*(p.2-Sf p.1)
    have ja : FiniteJetBound 3 (ν*Ka) a p := by
      have eq : a=(fun p=>completedBaseSpeed w ν buf.χ₁ Sf (fst p)-
        (ν*w.sign) • (buf.χ₁ (fst p)*(snd p-Sf (fst p)))) := by
        funext u
        change a u=completedBaseSpeed w ν buf.χ₁ Sf u.1-
          (ν*w.sign) • (buf.χ₁ u.1*(u.2-Sf u.1))
        simp only [a,smul_eq_mul]
        ring
      rw [eq]
      exact ((b p).sub q).mono le_rfl (by dsimp [Ka]; ring_nf; rfl)
    have a0 : 0≤ν*Ka := mul_nonneg hn.1 Ka0
    have pair : FiniteJetBound 3 (ν*K) (fun p=>(a p,(0:ℝ))) p :=
      (ja.mono le_rfl (mul_le_mul_of_nonneg_left KaK hn.1)).prodMk
        (FiniteJetBound.const (0:ℝ) (by simpa using mul_nonneg hn.1 (zero_le_one.trans K1)) 3 p)
    have nj := ((jx p).mul ja).sub ((c p).mul n)
    rw [max_eq_right B0,max_eq_right a0,max_eq_right Mc0,max_eq_right n0,
      show (2:ℝ)^3=8 by norm_num] at nj
    have leν : ν*Ka≤Ka := mul_le_of_le_one_left Ka0 hn.2
    have nbound : 8*B*(ν*Ka)+8*Mc*(D+B)≤K := by
      dsimp [K]
      nlinarith only [mul_le_mul_of_nonneg_left leν (show 0≤8*B by positivity),Ka0]
    have rr := (pair.mono le_rfl (mul_le_of_le_one_left (zero_le_one.trans K1) hn.2)).prodMk
      (nj.mono le_rfl nbound)
    exact rr
  exact data

/-- Difference of two actual first variations. The initial values agree,
so the Gronwall-type absorption retains one full factor of the step. -/
private theorem uniform_actual_variation_lip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X→X} {g : X→ℝ→X} {O : Set X} {v : X→ℝ→X→L[ℝ] X} {h K C L : ℝ}
    (hp : 0<h) (K0 : 0≤K) (C0 : 0≤C) (L0 : 0≤L) (small : 2*h*K≤1)
    (v0 : ∀ p∈O,v p 0=ContinuousLinearMap.id ℝ X)
    (vd : ∀ p∈O, ∀ t∈Icc (-h) h,
      HasDerivWithinAt (v p) ((fderiv ℝ G (g p t)).comp (v p t)) (Icc (-h) h) t)
    (vb : ∀ p∈O, ∀ t∈Icc (-h) h, ‖v p t‖≤2)
    (fd : ∀ p∈O, ∀ t∈Icc (-h) h, ‖fderiv ℝ G (g p t)‖≤K)
    (dl : ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h,
      ‖fderiv ℝ G (g p t)-fderiv ℝ G (g q t)‖≤C*‖g p t-g q t‖)
    (lip : ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h, ‖g p t-g q t‖≤L*‖p-q‖) :
    ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h, ‖v p t-v q t‖≤4*h*C*L*‖p-q‖ := by
  intro p ps q qs t ht
  let D := fderiv ℝ G
  have e := short_path_absorb (f:=fun s=>v p s-v q s)
    (F:=fun s=>(D (g p s)).comp (v p s)-(D (g q s)).comp (v q s))
    hp (show 0≤2*C*L*‖p-q‖ by positivity) K0 (by linarith only [small] : h*K≤1/2)
    (fun s hs=>(vd p ps s hs).sub (vd q qs s hs)) (fun s hs=>?_) t ht
  · rw [v0 p ps,v0 q qs,sub_self,norm_zero,zero_add] at e
    exact e.trans_eq (by ring)
  · have de : (D (g p s)).comp (v p s)-(D (g q s)).comp (v q s)=
        (D (g p s)).comp (v p s-v q s)+(D (g p s)-D (g q s)).comp (v q s) := by
      rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
      abel
    rw [de]
    have a := (ContinuousLinearMap.opNorm_comp_le (D (g p s)) (v p s-v q s)).trans
      (mul_le_mul_of_nonneg_right (fd p ps s hs) (norm_nonneg _))
    have b := (ContinuousLinearMap.opNorm_comp_le (D (g p s)-D (g q s)) (v q s)).trans
      (mul_le_mul ((dl p ps q qs s hs).trans (mul_le_mul_of_nonneg_left (lip p ps q qs s hs) C0))
        (vb q qs s hs) (norm_nonneg _) (by positivity))
    exact (norm_add_le ..).trans ((add_le_add a b).trans_eq (by ring))

set_option maxHeartbeats 7000000 in
/-- A uniform Lipschitz bound on the full Hessian of the actual
time map, by comparing the variational paths of the augmented system.
All coefficient bounds are required only at points on the actual
trajectories. No derivative of a pointwise inequality is used. -/
theorem actual_short_time_hessian_variation {G : State→State} {g : State→ℝ→State}
    {O : Set State} {h K : ℝ} (hp : 0<h) (K1 : 1≤K) (small : 12*h*K≤1)
    (op : IsOpen O) (reg : ContDiff ℝ 3 G)
    (initial : ∀ p∈O,g p 0=p)
    (rate : ∀ p∈O, ∀ t∈Icc (-h) h, HasDerivAt (g p) (G (g p t)) t)
    (fd : ∀ p∈O, ∀ t∈Icc (-h) h, ‖fderiv ℝ G (g p t)‖≤K)
    (dd : ∀ p∈O, ∀ t∈Icc (-h) h, ‖fderiv ℝ (fderiv ℝ G) (g p t)‖≤K)
    (dl : ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h,
      ‖fderiv ℝ G (g p t)-fderiv ℝ G (g q t)‖≤K*‖g p t-g q t‖)
    (ddl : ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h,
      ‖fderiv ℝ (fderiv ℝ G) (g p t)-fderiv ℝ (fderiv ℝ G) (g q t)‖≤K*‖g p t-g q t‖)
    (lip : ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h, ‖g p t-g q t‖≤2*‖p-q‖) :
    (∀ p∈O, ContDiffAt ℝ 2 (fun u=>g u h) p) ∧
    ∀ p∈O, ∀ q∈O,
      ‖fderiv ℝ (fun u=>g u h) p-fderiv ℝ (fun u=>g u h) q‖≤8*h*K*‖p-q‖ ∧
      ‖iteratedFDeriv ℝ 2 (fun u=>g u h) p-iteratedFDeriv ℝ 2 (fun u=>g u h) q‖≤240*h*K*‖p-q‖ := by
  refine ⟨actual_short_time_c2 hp K1
    (by linarith only [small,mul_nonneg hp.le (zero_le_one.trans K1)]) op reg initial rate fd dd lip,?_⟩
  let E := State→L[ℝ] State
  let X := State×E
  let I := Icc (-h) h
  let O' := O ×ˢ ball (0:E) 2
  let D := fderiv ℝ G
  let Id := ContinuousLinearMap.id ℝ State
  let G' := fun q : X=>(G q.1,(D q.1).comp q.2)
  have dr : ContDiff ℝ 2 D := reg.fderiv_right (by decide)
  have gr : ContDiff ℝ 2 G' := ((reg.of_le (by decide : (2:ℕ∞ω)≤3)).comp contDiff_fst).prodMk
    ((dr.comp contDiff_fst).clm_comp contDiff_snd)
  have K0 := zero_le_one.trans K1
  have small' : 2*h*K≤1 := by linarith only [small,mul_nonneg hp.le K0]
  obtain ⟨v,v0,vd,vbd,vread,_⟩ := short_actual_variations hp K1 small' op (reg.of_le (by decide))
    initial (fun p ps t ht=>(rate p ps t ht).hasDerivWithinAt) fd
    (fun p ps=>⟨2,zero_le_two,(show ∀ᶠ q in 𝓝 p, q∈O from op.mem_nhds ps).mono fun q qs t ht=>lip q qs p ps t ht⟩)
  have vlip := uniform_actual_variation_lip hp K0 K0 zero_le_two small' v0 vd vbd fd dl lip
  let g' := fun q : X=>fun t=>(g q.1 t,(v q.1 t).comp q.2)
  have op' : IsOpen O' := op.prod isOpen_ball
  have init' (q : X) (qs : q∈O') : g' q 0=q := by
    change (g q.1 0,(v q.1 0).comp q.2)=q
    rw [initial q.1 qs.1,v0 q.1 qs.1,ContinuousLinearMap.id_comp]
  have rate' (q : X) (qs : q∈O') (t : ℝ) (ht : t∈I) :
      HasDerivWithinAt (g' q) (G' (g' q t)) I t := by
    have a := (vd q.1 qs.1 t ht).clm_comp (hasDerivWithinAt_const t I q.2)
    rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_zero,add_zero] at a
    exact (rate q.1 qs.1 t ht).hasDerivWithinAt.prodMk a
  have radius' (q : X) (qs : q∈O') (t : ℝ) (ht : t∈I) : ‖(g' q t).2‖≤4 :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_mul (vbd q.1 qs.1 t ht) (mem_ball_zero_iff.mp qs.2).le
        (norm_nonneg _) zero_le_two).trans_eq (by norm_num))
  have row (y u : X) : fderiv ℝ G' y u=(D y.1 u.1,
        (D y.1).comp u.2+(fderiv ℝ D y.1 u.1).comp y.2) := by
    have d1 := (reg.differentiable (by decide) y.1).hasFDerivAt.comp y
      (ContinuousLinearMap.fst ℝ State E).hasFDerivAt
    have d2 := ((dr.differentiable (by decide) y.1).hasFDerivAt.comp y
      (ContinuousLinearMap.fst ℝ State E).hasFDerivAt).clm_comp
      (ContinuousLinearMap.snd ℝ State E).hasFDerivAt
    have df : HasFDerivAt G' _ y := d1.prodMk d2
    rw [df.fderiv]
    rfl
  have afd (q : X) (qs : q∈O') (t : ℝ) (ht : t∈I) :
      ‖fderiv ℝ G' (g' q t)‖≤6*K := by
    let y := g' q t
    have yna := radius' q qs t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖fderiv ℝ G' y u‖≤_
    rw [row,norm_prod_le_iff]
    have b1 := ((D y.1).le_of_opNorm_le (fd q.1 qs.1 t ht) u.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) K0)
    refine ⟨b1.trans (by nlinarith only [mul_nonneg K0 (norm_nonneg u)]),?_⟩
    have b2 := ((fderiv ℝ D y.1).le_of_opNorm_le (dd q.1 qs.1 t ht) u.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) K0)
    have b3 := (ContinuousLinearMap.opNorm_comp_le (D y.1) u.2).trans
      (mul_le_mul (fd q.1 qs.1 t ht) (norm_snd_le u) (norm_nonneg _) K0)
    have b4 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ D y.1 u.1) y.2).trans
      (mul_le_mul b2 yna (norm_nonneg _) (by positivity))
    exact (norm_add_le ..).trans ((add_le_add b3 b4).trans (by nlinarith only [mul_nonneg K0 (norm_nonneg u)]))
  have adl (p : X) (ps : p∈O') (q : X) (qs : q∈O') (t : ℝ) (ht : t∈I) :
      ‖fderiv ℝ G' (g' p t)-fderiv ℝ G' (g' q t)‖≤6*K*‖g' p t-g' q t‖ := by
    let y := g' p t
    let z := g' q t
    have b1 : ‖D y.1-D z.1‖≤K*‖y-z‖ :=
      (dl p.1 ps.1 q.1 qs.1 t ht).trans (mul_le_mul_of_nonneg_left (norm_fst_le (y-z)) K0)
    have b2 : ‖fderiv ℝ D y.1-fderiv ℝ D z.1‖≤K*‖y-z‖ :=
      (ddl p.1 ps.1 q.1 qs.1 t ht).trans (mul_le_mul_of_nonneg_left (norm_fst_le (y-z)) K0)
    have b3 : ‖fderiv ℝ D z.1‖≤K := dd q.1 qs.1 t ht
    have ybd : ‖y.2‖≤4 := radius' p ps t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖(fderiv ℝ G' y-fderiv ℝ G' z) u‖≤_
    rw [sub_apply,row,row,norm_prod_le_iff]
    have a := ((ContinuousLinearMap.le_of_opNorm_le _ b1 u.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) (by positivity)))
    refine ⟨a.trans (by nlinarith only [show 0≤K*‖y-z‖*‖u‖ by positivity]),?_⟩
    change ‖(D y.1).comp u.2+(fderiv ℝ D y.1 u.1).comp y.2-
      ((D z.1).comp u.2+(fderiv ℝ D z.1 u.1).comp z.2)‖≤_
    have eq : (D y.1).comp u.2+(fderiv ℝ D y.1 u.1).comp y.2-
      ((D z.1).comp u.2+(fderiv ℝ D z.1 u.1).comp z.2)=
        (D y.1-D z.1).comp u.2+
        ((fderiv ℝ D y.1-fderiv ℝ D z.1) u.1).comp y.2+
        (fderiv ℝ D z.1 u.1).comp (y.2-z.2) := by
      simp only [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,sub_apply]
      abel
    rw [eq]
    have a1 := (ContinuousLinearMap.opNorm_comp_le (D y.1-D z.1) u.2).trans
      (mul_le_mul b1 (norm_snd_le u) (norm_nonneg _) (by positivity))
    have a2 := (ContinuousLinearMap.opNorm_comp_le ((fderiv ℝ D y.1-fderiv ℝ D z.1) u.1) y.2).trans
      (mul_le_mul ((ContinuousLinearMap.le_of_opNorm_le _ b2 u.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le u) (by positivity))) ybd (norm_nonneg _) (by positivity))
    have a3 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ D z.1 u.1) (y.2-z.2)).trans
      (mul_le_mul ((ContinuousLinearMap.le_of_opNorm_le _ b3 u.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le u) K0)) (norm_snd_le (y-z)) (norm_nonneg _) (by positivity))
    exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add a1 a2)) a3).trans_eq (by ring))
  have alip (p : X) (ps : p∈O') (q : X) (qs : q∈O') (t : ℝ) (ht : t∈I) :
      ‖g' p t-g' q t‖≤10*‖p-q‖ := by
    change ‖(g p.1 t-g q.1 t,(v p.1 t).comp p.2-(v q.1 t).comp q.2)‖≤_
    rw [norm_prod_le_iff]
    have horiz := (lip p.1 ps.1 q.1 qs.1 t ht).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) zero_le_two)
    refine ⟨horiz.trans (by nlinarith only [norm_nonneg (p-q)]),?_⟩
    have eq : (v p.1 t).comp p.2-(v q.1 t).comp q.2=
        (v p.1 t-v q.1 t).comp q.2+(v p.1 t).comp (p.2-q.2) := by
      rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
      abel
    rw [eq]
    have V : ‖v p.1 t-v q.1 t‖≤4*‖p-q‖ := by
      refine (vlip p.1 ps.1 q.1 qs.1 t ht).trans ?_
      have d := mul_le_mul_of_nonneg_right (show 4*h*K*2≤4 by linarith only [small']) (norm_nonneg (p.1-q.1))
      exact d.trans (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) (by norm_num))
    have b := (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul V (mem_ball_zero_iff.mp qs.2).le (norm_nonneg _) (by positivity))
    have e := (ContinuousLinearMap.opNorm_comp_le (v p.1 t) (p.2-q.2)).trans
      (mul_le_mul (vbd p.1 ps.1 t ht) (norm_snd_le (p-q)) (norm_nonneg _) zero_le_two)
    exact (norm_add_le ..).trans ((add_le_add b e).trans_eq (by ring))
  have sm : 2*h*(6*K)≤1 := by linarith only [small]
  obtain ⟨a,a0,ad,abd,ader,_⟩ := short_actual_variations (G:=G') (g:=g') (O:=O') (K:=6*K)
    hp (by linarith) sm op' gr init' rate' afd
      (fun p ps=>⟨10,by norm_num,(show ∀ᶠ q in 𝓝 p, q∈O' from op'.mem_nhds ps).mono fun q qs t ht=>alip q qs p ps t ht⟩)
  have av := uniform_actual_variation_lip hp (show 0≤6*K by positivity) (show 0≤6*K by positivity)
    (show 0≤(10:ℝ) by norm_num) sm a0 ad abd afd adl alip
  have ht : h∈I := ⟨by linarith,le_rfl⟩
  have inId : Id∈ball (0:E) 2 :=
    mem_ball_zero_iff.mpr (ContinuousLinearMap.norm_id_le.trans_lt (by norm_num))
  let J : State→L[ℝ] X := (ContinuousLinearMap.id ℝ State).prod (0:State→L[ℝ] E)
  let pr := ContinuousLinearMap.snd ℝ State E
  have J1 : ‖J‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
    change max ‖u‖ ‖(0:E)‖≤1*‖u‖
    simp
  have pr1 : ‖pr‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
    rw [one_mul]; exact norm_snd_le u
  let f := fun u=>g u h
  have df (p : State) (ps : p∈O) : fderiv ℝ (fderiv ℝ f) p=
      pr.comp ((a (p,Id) h).comp J) := by
    have ins : HasFDerivAt (fun z : State=>(z,Id)) J p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const Id p)
    have dd' := pr.hasFDerivAt.comp p ((ader (p,Id) ⟨ps,inId⟩ h ht).comp p ins)
    refine (dd'.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [op.mem_nhds ps] with z zs
    change fderiv ℝ f z=(v z h).comp Id
    rw [(vread z zs h ht).fderiv,ContinuousLinearMap.comp_id]
  intro p ps q qs
  refine ⟨?_,?_⟩
  · rw [(vread p ps h ht).fderiv,(vread q qs h ht).fderiv]
    exact (vlip p ps q qs h ht).trans_eq (by ring)
  · have e := av (p,Id) ⟨ps,inId⟩ (q,Id) ⟨qs,inId⟩ h ht
    have normEq : ‖((p,Id):X)-(q,Id)‖=‖p-q‖ := by simp [Prod.norm_def]
    rw [normEq] at e
    have bd : ‖fderiv ℝ (fderiv ℝ f) p-fderiv ℝ (fderiv ℝ f) q‖≤240*h*K*‖p-q‖ := by
      rw [df p ps,df q qs,←ContinuousLinearMap.comp_sub,←ContinuousLinearMap.sub_comp]
      have b := (ContinuousLinearMap.opNorm_comp_le (a (p,Id) h-a (q,Id) h) J).trans
        ((mul_le_mul e J1 (norm_nonneg J) (by positivity)).trans_eq (mul_one _))
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans
        ((mul_le_mul pr1 b (norm_nonneg _) zero_le_one).trans_eq (by ring))
    apply second_variation_difference_norm (by positivity)
    intro u v'
    rw [SecondVariation.apply_eq,SecondVariation.apply_eq,←sub_apply,←sub_apply]
    exact ((ContinuousLinearMap.le_opNorm _ v').trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bd (norm_nonneg _)) (norm_nonneg _)))

set_option maxHeartbeats 4500000 in
/-- Uniform actual time-map Hessian variation on the retained open
normal strip. The paths and every comparison segment stay in the
larger convex height strip, even when the base is not compact. -/
theorem ambient_actual_time_hessian_variation {w : Wing} {ν κ H K γ h A M B : ℝ}
    {χ Sf : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (hp : 0<h) (Hh : h≤H) (K0 : 0≤K) (M1 : 1≤M) (small : 12*h*M≤1)
    (move : h*K≤1/2)
    (sr : boundedJointJet 6 B Sf) (cr : ContDiff ℝ ∞ χ) (strip : ∀ z, |Sf z|≤A)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (jet : ∀ p : State, |p.2|≤A+2 → FiniteJetBound 3 M (ambientCompletedRate w ν κ χ Sf id) p)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg) :
    (∀ p∈normalOpenStrip Sf, ContDiffAt ℝ 2 (fun u=>g u h) p) ∧
    ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf,
      ‖fderiv ℝ (fun u=>g u h) p-fderiv ℝ (fun u=>g u h) q‖≤8*h*M*‖p-q‖ ∧
      ‖iteratedFDeriv ℝ 2 (fun u=>g u h) p-iteratedFDeriv ℝ 2 (fun u=>g u h) q‖≤240*h*M*‖p-q‖ := by
  let G := dividedAmbientRate w ν κ χ Sf
  have op : IsOpen (normalOpenStrip Sf) := isOpen_lt
    ((continuous_snd.sub (sr.1.continuous.comp continuous_fst)).abs) continuous_const
  have sub (t : ℝ) (ht : t∈Icc (-h) h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,Hh,hp],by linarith only [ht.2,Hh,hp]⟩
  have gr : ContDiff ℝ 3 G := by
    have rc : ContDiff ℝ 3 χ := cr.of_le (by simp)
    have rf : ContDiff ℝ 3 Sf := sr.1.of_le (by decide)
    have sx := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) sr
    have rx : ContDiff ℝ 3 (axisPartial (1,0) Sf) := sx.1.of_le (by decide)
    unfold G dividedAmbientRate canonicalCompletedField
    fun_prop
  have gj (p : State) (ps : |p.2|≤A+2) : FiniteJetBound 3 M G p :=
    (jet p ps).congr_eventuallyEq (Eventually.of_forall fun q=>ambient_rate_agreement tang (rfl : id q.2=q.2))
  let Hstrip : Set State := univ ×ˢ Icc (-(A+2)) (A+2)
  have cv : Convex ℝ Hstrip := (convex_univ : Convex ℝ (univ:Set Plane)).prod (convex_Icc ..)
  have inc (p : State) (ps : p∈normalOpenStrip Sf) (t : ℝ) (ht : t∈Icc (-h) h) :
      g p t∈Hstrip := by
    have b : |p.2-Sf p.1|<1 := ps
    have a := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at a
    have trav : ‖g p t-p‖≤1/2 := (flow.short.travel p t (sub t ht)).trans
      ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) K0).trans (by linarith only [move]))
    have c := abs_add_le ((g p t).2-p.2) p.2
    rw [sub_add_cancel] at c
    have e : |(g p t).2-p.2|≤1/2 := (norm_snd_le (g p t-p)).trans trav
    exact ⟨mem_univ _,abs_le.mp (show |(g p t).2|≤A+2 by linarith only [a,b,strip p.1,c,e])⟩
  have fj (p : State) (ps : p∈Hstrip) : FiniteJetBound 3 M G p := gj p (abs_le.mpr ps.2)
  have dr : ContDiff ℝ 2 (fderiv ℝ G) := gr.fderiv_right (by decide)
  have ddr : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := dr.fderiv_right (by decide)
  apply actual_short_time_hessian_variation hp M1 small op gr
    (fun p _=>flow.short.initial p)
    (fun p ps t ht=>flow.exactRate p (show |p.2-Sf p.1|<1 from ps).le t (sub t ht)) ?_ ?_ ?_ ?_
    (fun p _ q _ t ht=>flow.short.lip p q t (sub t ht))
  · intro p ps t ht
    rw [←norm_iteratedFDeriv_one]
    exact (fj _ (inc p ps t ht)).bound 1 (by decide)
  · intro p ps t ht
    rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (fj _ (inc p ps t ht)).bound 2 (by decide)
  · intro p ps q qs t ht
    exact cv.norm_image_sub_le_of_norm_fderiv_le
      (fun u _=>dr.differentiable (by decide) u)
      (fun u us=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (fj u us).bound 2 (by decide))
      (inc q qs t ht) (inc p ps t ht)
  · intro p ps q qs t ht
    exact cv.norm_image_sub_le_of_norm_fderiv_le
      (fun u _=>ddr.differentiable (by decide) u)
      (fun u us=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]; exact (fj u us).bound 3 le_rfl)
      (inc q qs t ht) (inc p ps t ht)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

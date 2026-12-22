module
public import RKPilot.GeneralTableau.MatchedCommonAmbientFlow
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! A bounded smooth realization of the R08 field. Saturation is only
used outside a larger height strip to obtain an ambient ODE on the
whole Euclidean lift. The field and its actual trajectories on the
retained strip are exactly the R08 field. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem exists_height_saturation (A : ℝ) (A0 : 0≤A) :
    ∃ sat : ℝ→ℝ, ∃ D≥1, (∀ v, |v|≤A+2 → sat v=v) ∧
      ∀ v, FiniteJetBound 2 D sat v := by
  let bump : ContDiffBump (0:ℝ) := ⟨A+2,A+3,by positivity,by linarith⟩
  let sat := fun v=>bump v*v
  have reg : ContDiff ℝ ∞ sat := bump.contDiff.mul contDiff_id
  obtain ⟨D,D1,j⟩ := compact_finite_jet_bound (isCompact_closedBall (0:ℝ) (A+3))
    (fun _ _=>reg.contDiffAt) 2
  refine ⟨sat,D,D1,fun v hv=>?_,fun v=>?_⟩
  · have one : bump v=1 := bump.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero]; exact hv)
    simp [sat,one]
  · by_cases hv : v∈closedBall (0:ℝ) (A+3)
    · exact j v hv
    · have eq : sat=ᶠ[𝓝 v] (fun _=>(0:ℝ)) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hv] with u hu
        have z : bump u=0 := bump.zero_of_le_dist (by
          change u∉closedBall (0:ℝ) (A+3) at hu
          rw [mem_closedBall] at hu
          exact (lt_of_not_ge hu).le)
        simp [sat,z]
      exact (FiniteJetBound.const (0:ℝ) (by simpa using zero_le_one.trans D1) 2 v).congr_eventuallyEq eq.symm

private theorem precompose_unit_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→ℝ} {C : ℝ}
    (j : ∀ x, FiniteJetBound 2 C f x) (C0 : 0≤C) (A : F→L[ℝ] E) (A1 : ‖A‖≤1) :
    ∀ x, FiniteJetBound 2 C (fun p=>f (A p)) x := by
  have reg : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr fun p=>(j p).regular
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

/-- Normal-form extension, in the original divided height coordinate.
The saturation is not applied to the base or the physical sections. -/
def ambientCompletedRate (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ) (sat : ℝ→ℝ)
    (p : State) : State :=
  let n := sat p.2-Sf p.1
  let a := completedBaseSpeed w ν χ Sf p.1-ν*w.sign*χ p.1*n
  ((a,0),axisPartial (1,0) Sf p.1*a-completedNormalDamping w ν κ χ Sf p.1*n)

def dividedAmbientRate (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ) (p : State) : State :=
  (((canonicalCompletedField w ν κ χ Sf p.1 p.2).1,0),
    (canonicalCompletedField w ν κ χ Sf p.1 p.2).2)

theorem ambient_rate_agreement {w : Wing} {ν κ : ℝ} {χ Sf : Plane→ℝ} {sat : ℝ→ℝ}
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    {p : State} (same : sat p.2=p.2) :
    ambientCompletedRate w ν κ χ Sf sat p=dividedAmbientRate w ν κ χ Sf p := by
  have base := completed_base_normal_form w ν κ χ Sf p.1 p.2
  have norm := completed_normal_rate (w:=w) (κ:=κ) tang p.1 p.2
  have lin (a : ℝ) : fderiv ℝ Sf p.1 (a,0)=a*axisPartial (1,0) Sf p.1 := by
    unfold axisPartial
    rw [show ((a,0):Plane)=a • ((1,0):Plane) by simp,map_smul,smul_eq_mul]
  rw [lin,base] at norm
  unfold ambientCompletedRate dividedAmbientRate
  rw [same,base]
  apply Prod.ext
  · rfl
  · dsimp only
    linarith only [norm]

/-- Uniform first and second ambient jets, and the additional ν
factor in every base-rate derivative. The fixed cutoff and
saturation bounds precede r and the reference. -/
theorem uniform_ambient_rate {U : Uniform} {w : Wing} {m B M Mc A : ℝ}
    (buf : CompletionBuffer U w m) (_B0 : 0≤B) (M1 : 1≤M) (Mc1 : 1≤Mc) (A0 : 0≤A) :
    ∃ sat : ℝ→ℝ, (∀ v, |v|≤A+2 → sat v=v) ∧
      ∃ K≥(1:ℝ), ∀ {ν κ : ℝ} {Sf : Plane→ℝ}, ν∈Icc 0 1 →
        boundedJointJet 6 B Sf →
        boundedJointJet 5 (ν*M) (completedBaseSpeed w ν buf.χ₁ Sf) →
        boundedJointJet 5 Mc (completedNormalDamping w ν κ buf.χ₁ Sf) →
        (∀ p, FiniteJetBound 2 K (ambientCompletedRate w ν κ buf.χ₁ Sf sat) p) ∧
        ∀ p, FiniteJetBound 2 (ν*K) (fun p=>(ambientCompletedRate w ν κ buf.χ₁ Sf sat p).1) p := by
  obtain ⟨sat,D,D1,same,satj⟩ := exists_height_saturation A A0
  have compact : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Q,Q1,jχ⟩ := masked_joint_jet (n:=2) compact (fun z nz=>(buf.support₁ z nz).2)
    (f:=fun _=>1) (by simpa using buf.smooth₁)
  simp only [mul_one] at jχ
  have Q0 := zero_le_one.trans Q1
  have D0 := zero_le_one.trans D1
  have M0 := zero_le_one.trans M1
  have Mc0 := zero_le_one.trans Mc1
  have B0 := _B0
  let Ka := M+4*Q*(D+B)
  let K := 1+Ka+4*B*Ka+4*Mc*(D+B)
  have Ka0 : 0≤Ka := by positivity
  have K1 : 1≤K := by
    dsimp [K]
    linarith only [Ka0,mul_nonneg (show 0≤4*B by positivity) Ka0,
      mul_nonneg (show 0≤4*Mc by positivity) (add_nonneg D0 B0)]
  have KaK : Ka≤K := by
    dsimp [K]
    linarith only [mul_nonneg (show 0≤4*B by positivity) Ka0,
      mul_nonneg (show 0≤4*Mc by positivity) (add_nonneg D0 B0)]
  refine ⟨sat,same,K,K1,fun {ν κ Sf} hn sj bj cj=>?_⟩
  let fst := ContinuousLinearMap.fst ℝ Plane ℝ
  let snd := ContinuousLinearMap.snd ℝ Plane ℝ
  have jf := precompose_unit_jet (fun z=>jet_point (jet_mono' sj (show (2:ℕ)≤6 by decide) le_rfl) z)
    B0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have jx := precompose_unit_jet (fun z=>jet_point (jet_mono'
    (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) sj)
      (show (2:ℕ)≤5 by decide) le_rfl) z) B0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have jS := precompose_unit_jet satj D0 snd (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.2‖≤‖p‖; exact norm_snd_le p))
  have cut := precompose_unit_jet (jet_point jχ) Q0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have b := precompose_unit_jet (jet_point (jet_mono' bj (show (2:ℕ)≤5 by decide) le_rfl))
    (mul_nonneg hn.1 M0) fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have c := precompose_unit_jet (jet_point (jet_mono' cj (show (2:ℕ)≤5 by decide) le_rfl))
    Mc0 fst (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p))
  have data (p : State) :
      FiniteJetBound 2 K (ambientCompletedRate w ν κ buf.χ₁ Sf sat) p ∧
        FiniteJetBound 2 (ν*K) (fun p=>(ambientCompletedRate w ν κ buf.χ₁ Sf sat p).1) p := by
    have n := (jS p).sub (jf p)
    have n0 : 0≤D+B := add_nonneg D0 B0
    have q := ((cut p).mul n).smul (ν*w.sign)
    rw [abs_mul,abs_of_nonneg hn.1,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],mul_one,
      max_eq_right Q0,max_eq_right n0,show (2:ℝ)^2=4 by norm_num] at q
    let a := fun p : State=>completedBaseSpeed w ν buf.χ₁ Sf p.1-
      ν*w.sign*buf.χ₁ p.1*(sat p.2-Sf p.1)
    have ja : FiniteJetBound 2 (ν*Ka) a p := by
      have eq : a=(fun p=>completedBaseSpeed w ν buf.χ₁ Sf (fst p)-
        (ν*w.sign) • (buf.χ₁ (fst p)*(sat (snd p)-Sf (fst p)))) := by
        funext u
        change a u=completedBaseSpeed w ν buf.χ₁ Sf u.1-
          (ν*w.sign) • (buf.χ₁ u.1*(sat u.2-Sf u.1))
        simp only [a,smul_eq_mul]
        ring
      rw [eq]
      exact ((b p).sub q).mono le_rfl (by dsimp [Ka]; ring_nf; rfl)
    have a0 : 0≤ν*Ka := mul_nonneg hn.1 Ka0
    have pair : FiniteJetBound 2 (ν*K) (fun p=>(a p,(0:ℝ))) p :=
      (ja.mono le_rfl (mul_le_mul_of_nonneg_left KaK hn.1)).prodMk
        (FiniteJetBound.const (0:ℝ) (by simpa using mul_nonneg hn.1 (zero_le_one.trans K1)) 2 p)
    have nj := ((jx p).mul ja).sub ((c p).mul n)
    rw [max_eq_right B0,max_eq_right a0,max_eq_right Mc0,max_eq_right n0,
      show (2:ℝ)^2=4 by norm_num] at nj
    have leν : ν*Ka≤Ka := mul_le_of_le_one_left Ka0 hn.2
    have nbound : 4*B*(ν*Ka)+4*Mc*(D+B)≤K := by
      dsimp [K]
      nlinarith only [mul_le_mul_of_nonneg_left leν (show 0≤4*B by positivity),Ka0]
    have rr := (pair.mono le_rfl (mul_le_of_le_one_left (zero_le_one.trans K1) hn.2)).prodMk
      (nj.mono le_rfl nbound)
    exact ⟨rr,pair⟩
  exact ⟨fun p=>(data p).1,fun p=>(data p).2⟩

theorem ambient_flow_of_jet {G : State→State} {H K : ℝ}
    (Hp : 0<H) (K1 : 1≤K) (small : 8*H*K≤1)
    (jet : ∀ p, FiniteJetBound 2 K G p) :
    ∃ g : State→ℝ→State, ShortAmbientFlow G H K g := by
  have reg : ContDiff ℝ 2 G := contDiff_iff_contDiffAt.mpr fun p=>(jet p).regular
  have fd : ∀ p, ‖fderiv ℝ G p‖≤K := fun p=>by rw [←norm_iteratedFDeriv_one]; exact (jet p).bound 1 (by decide)
  exact exists_short_ambient_flow Hp K1 small reg (fun p=>(jet p).value) fd
    (fun p q=>(convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>reg.differentiable (by decide) x) (fun x _=>fd x) (mem_univ q) (mem_univ p))
    (fun p q=>(convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>(reg.fderiv_right (m:=1) (by decide)).differentiable (by decide) x)
      (fun x _=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (jet x).bound 2 le_rfl)
      (mem_univ q) (mem_univ p))

/-- Actual paths preserve the frozen detuning. The base increment
and its Lipschitz bound carry ν, before graph restriction. -/
theorem ambient_base_bounds {G : State→State} {H K ν : ℝ} {g : State→ℝ→State}
    (Hp : 0<H) (ν0 : 0≤ν) (K0 : 0≤K)
    (flow : ShortAmbientFlow G H K g)
    (jet : ∀ p, FiniteJetBound 2 (ν*K) (fun p=>(G p).1) p)
    (frozen : ∀ p, (G p).1.2=0) :
    (∀ p t, t∈Icc (-(2*H)) (2*H) →
      (g p t).1.2=p.1.2 ∧ ‖(g p t).1-p.1‖≤ν*K*|t|) ∧
    ∀ p q t, t∈Icc (-(2*H)) (2*H) →
      ‖((g p t).1-p.1)-((g q t).1-q.1)‖≤2*ν*K*|t| *‖p-q‖ := by
  let I := Icc (-(2*H)) (2*H)
  have zero : (0:ℝ)∈I := ⟨by linarith,by linarith⟩
  have d (p : State) (t : ℝ) (ht : t∈I) :
      HasDerivAt (fun s=>(g p s).1) (G (g p t)).1 t :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt t (flow.ode p t ht)
  have lip (p q : State) : ‖(G p).1-(G q).1‖≤ν*K*‖p-q‖ := by
    have reg : ContDiff ℝ 2 (fun p=>(G p).1) := contDiff_iff_contDiffAt.mpr fun p=>(jet p).regular
    exact (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>reg.differentiable (by decide) x)
      (fun x _=>by rw [←norm_iteratedFDeriv_one]; exact (jet x).bound 1 (by decide)) (mem_univ q) (mem_univ p)
  constructor
  · intro p t ht
    have ds (s : ℝ) (hs : s∈I) : HasDerivAt (fun u=>(g p u).1.2) 0 s := by
      have e := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (d p s hs)
      change HasDerivAt (fun u=>(g p u).1.2) (G (g p s)).1.2 s at e
      rw [frozen] at e
      exact e
    have f := (convex_Icc (-(2*H)) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs=>(ds s hs).hasDerivWithinAt) (fun _ _=>by simp : ∀ _∈I, ‖(0:ℝ)‖≤0) zero ht
    rw [flow.initial,zero_mul,norm_le_zero_iff,sub_eq_zero] at f
    have v := (convex_Icc (-(2*H)) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs=>(d p s hs).hasDerivWithinAt) (fun s _=>(jet (g p s)).value) zero ht
    rw [flow.initial,sub_zero,Real.norm_eq_abs] at v
    exact ⟨f,v⟩
  · intro p q t ht
    let e := fun s=>(g p s).1-(g q s).1
    have d' (s : ℝ) (hs : s∈I) :
        HasDerivWithinAt e ((G (g p s)).1-(G (g q s)).1) I s :=
      ((d p s hs).sub (d q s hs)).hasDerivWithinAt
    have bd (s : ℝ) (hs : s∈I) : ‖(G (g p s)).1-(G (g q s)).1‖≤2*ν*K*‖p-q‖ :=
      ((lip _ _).trans (mul_le_mul_of_nonneg_left (flow.lip p q s hs) (mul_nonneg ν0 K0))).trans_eq (by ring)
    have b := (convex_Icc (-(2*H)) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le d' bd zero ht
    have eq : e t-e 0=((g p t).1-p.1)-((g q t).1-q.1) := by simp [e,flow.initial]; abel
    rw [eq,sub_zero,Real.norm_eq_abs] at b
    exact b.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

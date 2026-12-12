module
public import RKPilot.GeneralTableau.MatchedCommonAmbientGeometry
import all RKPilot.GeneralTableau.MatchedCommonAmbientField

/-! Regularity of the actual ambient numerical completion. The
normal primitive is proved equal to the masked RK-minus-time-map
increment throughout a larger open strip, not merely on S_f. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow MeasureTheory
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

private theorem unit_image_jet {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E→F} {C : ℝ} {n : ℕ} {p : E}
    (j : FiniteJetBound n C f p) (L : F→L[ℝ] G) (L1 : ‖L‖≤1) :
    FiniteJetBound n C (fun p=>L (f p)) p := by
  refine ⟨L.contDiff.contDiffAt.comp p j.regular,fun k hk=>?_⟩
  have e := L.norm_iteratedFDeriv_comp_left j.regular (by exact_mod_cast hk)
  exact e.trans ((mul_le_mul L1 (j.bound k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem mask_first_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E→ℝ} {f : E→F}
    {p : E} {C D : ℝ} (cj : FiniteJetBound 1 C χ p) (fj : FiniteJetBound 1 D f p) :
    FiniteJetBound 1 (2*C*D) (fun p=>χ p • f p) p := by
  have C0 := (norm_nonneg _).trans cj.value
  have D0 := (norm_nonneg _).trans fj.value
  refine ⟨cj.regular.smul fj.regular,?_⟩
  intro k hk
  rcases k with _|k
  · rw [norm_iteratedFDeriv_zero,norm_smul]
    exact (mul_le_mul cj.value fj.value (norm_nonneg _) C0).trans (by nlinarith only [mul_nonneg C0 D0])
  have k0 : k=0 := by omega
  subst k
  have der := (cj.regular.differentiableAt (by decide)).hasFDerivAt.smul
    (fj.regular.differentiableAt (by decide)).hasFDerivAt
  have cd : ‖fderiv ℝ χ p‖≤C := by rw [←norm_iteratedFDeriv_one]; exact cj.bound 1 le_rfl
  have df : ‖fderiv ℝ f p‖≤D := by rw [←norm_iteratedFDeriv_one]; exact fj.bound 1 le_rfl
  rw [norm_iteratedFDeriv_one]
  have d : fderiv ℝ (fun p=>χ p • f p) p=
      χ p • fderiv ℝ f p+(fderiv ℝ χ p).smulRight (f p) := der.fderiv
  rw [d]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
  exact (add_le_add (mul_le_mul cj.value df (norm_nonneg _) C0)
    (mul_le_mul cd fj.value (norm_nonneg _) C0)).trans_eq (by ring)

theorem scaled_divided_increment_jets {n : ℕ} {T : Table n} {ν τ P K Bt : ℝ} {p : State}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (K1 : 1≤K) (Bt1 : 1≤Bt)
    (hp : ‖p‖≤P) (small : |τ| *Bt*K≤1/4)
    (reg : ContDiffAt ℝ ω (scaledStageOutput T ν τ) p)
    (bd : ‖scaledStageOutput T ν τ p‖≤|τ| *Bt*K)
    (fd : ‖fderiv ℝ (scaledStageOutput T ν τ) p‖≤2*|τ| *Bt*K) :
    let C := (3+4*P)*(2*Bt*K)
    FiniteJetBound 1 (C*|τ|) (fun q=>scaledDividedMap T ν τ q-q) p ∧
      FiniteJetBound 1 (ν*C*|τ|) (fun q=>(scaledDividedMap T ν τ q).1-q.1) p := by
  let J := 2*|τ| *Bt*K
  have J0 : 0≤J := by positivity
  have J1 : J≤1 := by dsimp [J]; nlinarith only [small]
  have P0 := zero_le_one.trans P1
  let u := scaledStageOutput T ν τ
  have j : FiniteJetBound 1 J u p := by
    refine ⟨reg.of_le (by decide),fun k hk=>?_⟩
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      exact bd.trans (by
        have e : 0≤|τ| *Bt*K := by positivity
        dsimp [J]
        linarith only [e])
    · have k0 : k=0 := by omega
      subst k
      rw [norm_iteratedFDeriv_one]
      exact fd
  have jx := unit_image_jet j (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_fst_le q))
  have jy := unit_image_jet j (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_snd_le q))
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  have X1 : ‖X‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by
    rw [one_mul]; exact (norm_fst_le q.1).trans (norm_fst_le q))
  have xj := FiniteJetBound.linear X (X1.trans P1)
    ((norm_fst_le p.1).trans ((norm_fst_le p).trans hp)) 1
  have hor := jx.smul ν
  rw [abs_of_nonneg ν0] at hor
  have hy := ((xj.mul jx).smul (2:ℝ))
  have sq := ((jx.mul jx).smul ν)
  rw [abs_of_nonneg ν0,max_eq_right J0,pow_one] at sq
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2),max_eq_right P0,max_eq_right J0,pow_one] at hy
  let C := (3+4*P)*(2*Bt*K)
  have b : ν*J≤ν*C*|τ| := by
    dsimp [J,C]
    nlinarith only [mul_nonneg (by positivity : 0≤ν*(2*Bt*K)*|τ|) (show 0≤2+4*P by positivity)]
  have C0 : 0≤C := by positivity
  have base : FiniteJetBound 1 (ν*C*|τ|) (fun q=>(scaledDividedMap T ν τ q).1-q.1) p := by
    have z : FiniteJetBound 1 (ν*C*|τ|) (fun _ : State=>(0:ℝ)) p :=
      FiniteJetBound.const _ (by simp; positivity) 1 p
    have eq : (fun q=>(scaledDividedMap T ν τ q).1-q.1)=fun q=>(ν • (u q).1,0) := by
      funext q; apply Prod.ext <;> simp [scaledDividedMap,u,smul_eq_mul]
    rw [eq]
    exact (hor.mono le_rfl b).prodMk z
  have yy := (jy.sub hy).sub sq
  have b2 : J+2*(2*P*J)+ν*(2*J*J)≤C*|τ| := by
    have e := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left J0 ν1) (show 0≤2*J by positivity)
    have e' := mul_le_mul_of_nonneg_left J1 (show 0≤2*J by positivity)
    have h : ν*(2*J*J)≤2*J := by nlinarith only [e,e']
    dsimp [C] at *
    dsimp [J] at *
    nlinarith only [h]
  have eq : (fun q=>scaledDividedMap T ν τ q-q)=fun q=>
      ((scaledDividedMap T ν τ q).1-q.1,(u q).2-(2:ℝ) • (X q*(u q).1)-ν • ((u q).1*(u q).1)) := by
    funext q; apply Prod.ext
    · rfl
    · simp only [scaledDividedMap,u,smul_eq_mul]
      dsimp [X]
      ring
  dsimp only
  rw [eq]
  exact ⟨(base.mono le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left C0 ν1) (abs_nonneg τ))).prodMk (yy.mono le_rfl b2),base⟩

theorem local_rk_increment_from_scaled {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {w : Wing} {φ : ℝ→ℝ} {A d ν h C : ℝ}
    (eq : ∀ p∈ambientSample U A,
      originalMap T (canonicalDatum ρ) φ w d ν h p=scaledDividedMap (oriented T w) ν (w.sign*h) p)
    (jet : ∀ p∈ambientSample U A,
      FiniteJetBound 1 (C*h) (fun q=>scaledDividedMap (oriented T w) ν (w.sign*h) q-q) p ∧
        FiniteJetBound 1 (ν*C*h) (fun q=>(scaledDividedMap (oriented T w) ν (w.sign*h) q).1-q.1) p) :
    ∀ p∈ambientSample U A,
      FiniteJetBound 1 (C*h) (fun q=>originalMap T (canonicalDatum ρ) φ w d ν h q-q) p ∧
        FiniteJetBound 1 (ν*C*h) (fun q=>(originalMap T (canonicalDatum ρ) φ w d ν h q).1-q.1) p := by
  intro p hp
  have near : ∀ᶠ q in 𝓝 p, q∈ambientSample U A := (ambient_sample_open U A).mem_nhds hp
  exact ⟨(jet p hp).1.congr_eventuallyEq (near.mono fun q hq=>by dsimp only; rw [eq q hq]),
    (jet p hp).2.congr_eventuallyEq (near.mono fun q hq=>by dsimp only; rw [eq q hq])⟩

/-- Flow increments in value and derivative. The base bound is the
actual ν-scaled bound, not division of a full-state estimate. -/
theorem ambient_time_increment_jets {w : Wing} {ν κ H K γ : ℝ} {χ Sf : Plane→ℝ}
    {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (ν0 : 0≤ν) (K0 : 0≤K) {h : ℝ} (hh : h∈Icc 0 H) (Hp : 0<H) (p : State) :
    FiniteJetBound 1 (2*K*h) (fun q=>g q h-q) p ∧
      FiniteJetBound 1 (2*ν*K*h) (fun q=>(g q h).1-q.1) p := by
  have ht : h∈Icc (-(2*H)) (2*H) := ⟨by linarith only [hh.1,Hp],by linarith only [hh.2,Hp]⟩
  have reg := flow.short.regular h ht
  have jr : ContDiff ℝ 1 (fun q=>g q h-q) := reg.sub contDiff_id
  have b := flow.short.travel p h ht
  rw [abs_of_nonneg hh.1] at b
  have der := flow.short.derivative p h ht
  rw [abs_of_nonneg hh.1] at der
  have qder : fderiv ℝ (fun q=>g q h-q) p=
      fderiv ℝ (fun q=>g q h) p-ContinuousLinearMap.id ℝ State :=
    (((reg.differentiable (by decide) p).hasFDerivAt).sub (hasFDerivAt_id p)).fderiv
  have br : ContDiff ℝ 1 (fun q=>(g q h).1-q.1) := reg.fst.sub contDiff_fst
  have lip : LipschitzWith ⟨2*ν*K*h,by exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ν0) K0) hh.1⟩ (fun q=>(g q h).1-q.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro q u
    rw [dist_eq_norm,dist_eq_norm]
    have e := flow.baseLip q u h ht
    rwa [abs_of_nonneg hh.1] at e
  refine ⟨⟨jr.contDiffAt,?_⟩,⟨br.contDiffAt,?_⟩⟩
  · intro k hk
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      exact b.trans (by nlinarith only [mul_nonneg K0 hh.1])
    · have e : k=0 := by omega
      subst k
      rw [norm_iteratedFDeriv_one,qder]
      exact der
  · intro k hk
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      have e := flow.baseTravel p h ht
      rw [abs_of_nonneg hh.1] at e
      exact e.trans (by nlinarith only [mul_nonneg (mul_nonneg ν0 K0) hh.1])
    · have e : k=0 := by omega
      subst k
      rw [norm_iteratedFDeriv_one]
      exact norm_fderiv_le_of_lipschitz ℝ lip

def ambientCommonMap (χ Sf : Plane→ℝ) (RK F : State→State) : State→State :=
  commonMap F (anchoredDifference χ Sf (localDifference RK F))

/-- Exact anchored primitive on a whole open absolute-height strip.
The zero-cutoff case does not need any germ of the physical solver. -/
theorem ambient_anchor_readback {U : Uniform} {w : Wing} {m A : ℝ}
    (valid : U.valid) (ms : m≤U.δ/512) (buf : CompletionBuffer U w m)
    {Sf : Plane→ℝ} {RK F : State→State} (strip : ∀ z, |Sf z|≤A)
    (rkreg : ∀ p∈ambientSample U A, ContDiffAt ℝ 1 RK p)
    (freg : ContDiff ℝ 1 F) (p : State) (hp : |p.2|<A+2) :
    anchoredDifference buf.χ₀ Sf (localDifference RK F) p=
      maskedDifference buf.χ₀ (localDifference RK F) p := by
  by_cases hz : buf.χ₀ p.1=0
  · simp [anchoredDifference,maskedDifference,hz]
  have mem := defect_closed_support buf _ hz
  let f := fun v : ℝ=>(localDifference RK F (p.1,v)).2
  let S := Ioo (-(A+2)) (A+2)
  have cd : ContDiffOn ℝ 1 f S := by
    intro v hv
    have loc := rkreg (p.1,v) (defect_base_in_sample valid ms mem (abs_lt.mpr hv))
    exact (((loc.sub freg.contDiffAt).comp v (contDiffAt_const.prodMk contDiffAt_id)).snd).contDiffWithinAt
  have sub : uIcc (Sf p.1) p.2⊆S := by
    intro v hv
    have a : Sf p.1∈S := abs_lt.mp ((strip _).trans_lt (by linarith))
    have b : p.2∈S := abs_lt.mp hp
    change v∈Ioo (-(A+2)) (A+2)
    rcases le_total (Sf p.1) p.2 with h|h
    · rw [uIcc_of_le h] at hv
      exact ⟨a.1.trans_le hv.1,hv.2.trans_lt b.2⟩
    · rw [uIcc_of_ge h] at hv
      exact ⟨b.1.trans_le hv.1,hv.2.trans_lt a.2⟩
  have dc := cd.continuousOn_deriv_of_isOpen isOpen_Ioo (by decide)
  exact anchored_equals_masked p.1 p.2
    (fun v hv=>((cd v (sub hv)).differentiableWithinAt (by decide) |>.differentiableAt
      (isOpen_Ioo.mem_nhds (sub hv))).hasDerivAt)
    (dc.mono sub).intervalIntegrable

/-- On the larger open height strip, the literal anchored map has
uniform first jets of its increments. The exterior is exact flow.
At a support boundary we use the full local physical stage germ;
there is no differentiation of an arbitrary fallback selector. -/
theorem ambient_common_increment_jets {U : Uniform} {w : Wing} {m A ν h K C Q : ℝ}
    (valid : U.valid) (ms : m≤U.δ/512) (buf : CompletionBuffer U w m)
    {Sf : Plane→ℝ} {RK F : State→State}
    (ν0 : 0≤ν) (hp : 0≤h) (K0 : 0≤K) (C0 : 0≤C) (Q0 : 0≤Q)
    (strip : ∀ z, |Sf z|≤A) (freg : ContDiff ℝ 1 F)
    (fj : ∀ p, FiniteJetBound 1 (2*K*h) (fun q=>F q-q) p ∧
      FiniteJetBound 1 (2*ν*K*h) (fun q=>(F q).1-q.1) p)
    (rj : ∀ p∈ambientSample U A,
      FiniteJetBound 1 (C*h) (fun q=>RK q-q) p ∧
      FiniteJetBound 1 (ν*C*h) (fun q=>(RK q).1-q.1) p)
    (cj : ∀ p : State, FiniteJetBound 1 Q (fun q=>buf.χ₀ q.1) p) :
    let D := 2*K+2*Q*(C+2*K)
    ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>ambientCommonMap buf.χ₀ Sf RK F q-q) p ∧
      FiniteJetBound 1 (ν*D*h) (fun q=>(ambientCommonMap buf.χ₀ Sf RK F q).1-q.1) p := by
  classical
  let D := 2*K+2*Q*(C+2*K)
  dsimp only
  have rkreg (p : State) (hp : p∈ambientSample U A) : ContDiffAt ℝ 1 RK p := by
    have r := ((rj p hp).1.regular).add (contDiffAt_id (x:=p))
    exact r.congr_of_eventuallyEq (Eventually.of_forall fun q=>by simp)
  intro p hv
  have near : ∀ᶠ q : State in 𝓝 p, |q.2|<A+2 :=
    (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hv
  have eq (q : State) (hq : |q.2|<A+2) :
      ambientCommonMap buf.χ₀ Sf RK F q=F q+buf.χ₀ q.1 • (RK q-F q) := by
    unfold ambientCommonMap commonMap
    rw [ambient_anchor_readback valid ms buf strip rkreg freg q hq]
    rfl
  by_cases hz : p.1∈defectClosedBase U m
  · have mem := defect_base_in_sample valid ms hz hv
    have dj := (rj p mem).1.sub (fj p).1
    have bj := (rj p mem).2.sub (fj p).2
    have md := mask_first_jet (cj p) dj
    have mb := mask_first_jet (cj p) bj
    have j1 := (fj p).1.add md
    have j2 := (fj p).2.add mb
    refine ⟨(j1.mono le_rfl (by apply le_of_eq; ring)).congr_eventuallyEq
      (near.mono fun q hq=>?_),
      (j2.mono le_rfl (by apply le_of_eq; ring)).congr_eventuallyEq
      (near.mono fun q hq=>?_)⟩
    · dsimp only
      rw [eq q hq]
      change F q-q+buf.χ₀ q.1 • (RK q-q-(F q-q))=
        F q+buf.χ₀ q.1 • (RK q-F q)-q
      rw [sub_sub_sub_cancel_right]
      abel
    · dsimp only
      rw [eq q hq]
      change (F q).1-q.1+buf.χ₀ q.1 • ((RK q).1-q.1-((F q).1-q.1))=
        (F q).1+buf.χ₀ q.1 • ((RK q).1-(F q).1)-q.1
      rw [sub_sub_sub_cancel_right]
      abel
  · have closed : IsClosed (defectClosedBase U m) := isClosed_Icc.prod isClosed_Icc
    have ev : ∀ᶠ q : State in 𝓝 p, q.1∉defectClosedBase U m :=
      (continuous_fst.continuousAt (x:=p)).eventually (closed.isOpen_compl.mem_nhds hz)
    have zero : ∀ᶠ q : State in 𝓝 p, buf.χ₀ q.1=0 :=
      ev.mono fun q hq=>by by_contra ne; exact hq (defect_closed_support buf _ ne)
    have e : ∀ᶠ q in 𝓝 p, ambientCommonMap buf.χ₀ Sf RK F q=F q := (near.and zero).mono fun q ⟨hq,z⟩=>by rw [eq q hq,z,zero_smul,add_zero]
    exact ⟨((fj p).1.mono le_rfl (by nlinarith only [mul_nonneg (mul_nonneg Q0 (add_nonneg C0 (by positivity : 0≤2*K))) hp])).congr_eventuallyEq (e.mono fun q h=>by dsimp only; rw [h]),
      ((fj p).2.mono le_rfl (by have b := mul_nonneg (mul_nonneg Q0 (add_nonneg C0 (by positivity : 0≤2*K))) (mul_nonneg ν0 hp); nlinarith only [b])).congr_eventuallyEq (e.mono fun q h=>by dsimp only; rw [h])⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

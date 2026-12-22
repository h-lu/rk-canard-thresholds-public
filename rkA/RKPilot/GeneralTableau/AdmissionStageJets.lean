module
public import RKPilot.GeneralTableau.AdmissionHigherJet
public import RKPilot.GeneralTableau.StripHessian
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.BaseField

/-! Higher stage jets in the actual physical coordinates, with radius
squared and signed step as independent base variables. We keep the
original boxStages selector and its zero-step continuation. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets
open scoped ContDiff Topology BigOperators
noncomputable section

section JetCalculus
variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {m : ℕ} {C D : ℝ} {f : E → Y} {x : E}

theorem jet_map (j : JetBound (𝕜 := ℝ) m C f x) (L : Y →L[ℝ] Z)
    (normL : ‖L‖ ≤ D) : JetBound (𝕜 := ℝ) m (D*C) (L ∘ f) x := by
  refine ⟨L.contDiff.contDiffAt.comp x j.regular,fun i hi => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left j.regular (by simp)).trans
    (mul_le_mul normL (j.bound i hi) (norm_nonneg _) ((norm_nonneg _).trans normL))

theorem jet_add {g : E → Y} (j : JetBound (𝕜 := ℝ) m C f x)
    (k : JetBound (𝕜 := ℝ) m D g x) : JetBound (𝕜 := ℝ) m (C+D) (fun t => f t+g t) x := by
  refine ⟨j.regular.add k.regular,fun i hi => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (j.regular.of_le (by simp)) (k.regular.of_le (by simp))]
  exact (norm_add_le ..).trans (add_le_add (j.bound i hi) (k.bound i hi))

theorem jet_sub {g : E → Y} (j : JetBound (𝕜 := ℝ) m C f x)
    (k : JetBound (𝕜 := ℝ) m D g x) : JetBound (𝕜 := ℝ) m (C+D) (fun t => f t-g t) x := by
  refine ⟨j.regular.sub k.regular,fun i hi => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply (j.regular.of_le (by simp)) (k.regular.of_le (by simp))]
  exact (norm_sub_le ..).trans (add_le_add (j.bound i hi) (k.bound i hi))

theorem jet_scale (a : ℝ) (j : JetBound (𝕜 := ℝ) m C f x) :
    JetBound (𝕜 := ℝ) m (|a| * C) (fun t => a • f t) x := by
  refine ⟨j.regular.const_smul _,fun i hi => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (j.regular.of_le (by simp)),norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (j.bound _ hi) (abs_nonneg _)

theorem jet_pi {n : ℕ} (C0 : 0 ≤ C) {g : Fin n → E → Y}
    (jets : ∀ i, JetBound (𝕜 := ℝ) m C (g i) x) :
    JetBound (𝕜 := ℝ) m C (fun t i => g i t) x := by
  have reg : ContDiffAt ℝ ω (fun t i => g i t) x := contDiffAt_pi.mpr fun i => (jets i).regular
  refine ⟨reg,fun k hk => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound C0
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let e : (Fin n → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
  have eq := e.iteratedFDeriv_comp_left reg (show (↑k : ℕ∞ω) ≤ ω by simp)
  have q := congrArg (fun D : E [×k]→L[ℝ] Y => D v) eq
  have qe : (iteratedFDeriv ℝ k (g i) x v) =
      (iteratedFDeriv ℝ k (fun t i => g i t) x v) i := q
  rw [← qe]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((jets i).bound k hk) (by positivity))

/-- Bounds for every stage row and for the signed RK weight row, without
introducing a factor depending on the number of stages. -/
theorem jet_weighted {n : ℕ} {b : Fin n → ℝ} {B : ℝ} {g : Fin n → E → Plane}
    (C0 : 0 ≤ C) (hb : ∑ i, |b i| ≤ B)
    (jets : ∀ i, JetBound (𝕜 := ℝ) m C (g i) x) :
    JetBound (𝕜 := ℝ) m (B*C) (fun t => ∑ i, b i • g i t) x := by
  refine ⟨ContDiffAt.sum (fun i _ => (jets i).regular.const_smul _),fun k hk => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((jets i).regular.const_smul (b i)).of_le (by simp))]
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ k (fun t => b i • g i t) x‖ := norm_sum_le _ _
    _ ≤ ∑ i, |b i| * C := Finset.sum_le_sum fun i _ => (jet_scale (b i) (jets i)).bound k hk
    _ = (∑ i, |b i|)*C := by rw [Finset.sum_mul]
    _ ≤ B*C := mul_le_mul_of_nonneg_right hb C0

end JetCalculus

/-- Treat signed step as a base parameter. Rescaling the field here is
only an algebraic equivalence of the simultaneous stage equations,
and the selector is identified with the literal physical one. -/
theorem variable_step_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {T : Table n} {V : E × Plane → Plane} {q : E → Plane} {τ : E → ℝ}
    {d B K : ℝ} {z : E} {s : Fin n → Plane}
    (inside : ‖s‖ < d) (rows : Stages T.1 (fun y => V (z,y)) (τ z) (q z) s)
    (regQ : ContDiffAt ℝ ω q z) (regτ : ContDiffAt ℝ ω τ z)
    (regV : ∀ i, ContDiffAt ℝ ω V (z,s i))
    (kp : 0 ≤ K) (row : A06.RowBound T.1 B) (small : B*K ≤ 1/2)
    (lip : ∀ᶠ a in 𝓝 z, ∀ y u, ‖y‖ ≤ d → ‖u‖ ≤ d →
      ‖τ a • V (a,y)-τ a • V (a,u)‖ ≤ K*‖y-u‖) :
    let S := fun a => boxStages T (fun y => V (a,y)) d (τ a) (q a)
    ContDiffAt ℝ ω S z ∧ ∀ᶠ a in 𝓝 z,
      Stages T.1 (fun y => V (a,y)) (τ a) (q a) (S a) := by
  let VV := fun p : E × Plane => τ p.1 • V p
  have equiv (p : E) (u : Fin n → Plane) :
      Stages T.1 (fun y => VV (p,y)) 1 (q p) u ↔
      Stages T.1 (fun y => V (p,y)) (τ p) (q p) u := by
    unfold Stages VV
    simp only [Finset.smul_sum,smul_smul,one_mul]
    simp_rw [mul_comm (τ p)]
  have eq (p : E) : boxStages T (fun y => VV (p,y)) d 1 (q p) =
      boxStages T (fun y => V (p,y)) d (τ p) (q p) := by
    classical
    let A := fun u : Fin n → Plane => ‖u‖ < d ∧ Stages T.1 (fun y => VV (p,y)) 1 (q p) u
    let B := fun u : Fin n → Plane => ‖u‖ < d ∧ Stages T.1 (fun y => V (p,y)) (τ p) (q p) u
    change (if h : ∃ u, A u then h.choose else 0) = (if h : ∃ u, B u then h.choose else 0)
    rw [show A=B from funext fun u => propext (and_congr_right fun _ => equiv p u)]
  have germ := parameter_stage_germ (V := VV) (τ := 1) inside ((equiv z s).mpr rows)
    regQ (fun i => (regτ.comp _ contDiffAt_fst).smul (regV i)) kp row
    (by simpa using small) lip
  dsimp only at germ ⊢
  have e : (fun p => boxStages T (fun y => VV (p,y)) d 1 (q p)) =
      fun p => boxStages T (fun y => V (p,y)) d (τ p) (q p) := funext eq
  exact ⟨e ▸ germ.1,germ.2.mono fun p hp => (equiv p _).mp (eq p ▸ hp)⟩


/-- Local output and stage jet estimates with constants independent of the
stage count. The scaled joint field U is the actual signed step rate
τ(p) • V(p,y), not a divided normal-form surrogate. -/
theorem implicit_stage_output_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {T : Table n} {q : E → Plane} {U : E × Plane → Plane}
    {S : E → Fin n → Plane} {p : E} {d B K C : ℝ}
    (m : ℕ) (C1 : 1 ≤ C) (B1 : 1 ≤ B) (K0 : 0 ≤ K)
    (small : B*K ≤ 1/2) (row : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (pbound : ‖p‖ ≤ C) (sbound : ‖S p‖ ≤ C) (inside : ‖S p‖ < d)
    (qjet : JetBound (𝕜 := ℝ) m C q p)
    (field : ∀ i, JetBound (𝕜 := ℝ) m C U (p,S p i))
    (regular : ContDiffAt ℝ ω S p)
    (rows : ∀ᶠ a in 𝓝 p, Stages T.1 (fun y => U (a,y)) 1 (q a) (S a))
    (lip : ∀ y u, ‖y‖ ≤ d → ‖u‖ ≤ d → ‖U (p,y)-U (p,u)‖ ≤ K*‖y-u‖) :
    let A := (B+1)*((m.factorial : ℝ)*C*C^m)
    let D := implicitBudget A m
    JetBound (𝕜 := ℝ) m D S p ∧
      JetBound (𝕜 := ℝ) m (C+B*((m.factorial : ℝ)*C*D^m))
        (fun a => q a+∑ j, T.2.1 j • U (a,S a j)) p := by
  let E' := E × (Fin n → Plane)
  let z : E' := (p,S p)
  let P := ContinuousLinearMap.fst ℝ E (Fin n → Plane)
  let F (i : Fin n) : E' →L[ℝ] E × Plane :=
    P.prod ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Fin n → Plane)))
  let J := (m.factorial : ℝ)*C*C^m
  let A := (B+1)*J
  let D := implicitBudget A m
  have C0 := zero_le_one.trans C1
  have B0 := zero_le_one.trans B1
  have fac : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have Jc : C ≤ J := by
    dsimp [J]
    have e := le_mul_of_one_le_left C0 fac
    exact e.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ C1))
  have A1 : 1 ≤ A := (C1.trans Jc).trans (le_mul_of_one_le_left (by linarith only [C1,Jc]) (by linarith))
  have CA : C ≤ A := Jc.trans (le_mul_of_one_le_left (by linarith only [C1,Jc]) (by linarith))
  have D1 := implicitBudget_one A1 m
  have CD : C ≤ D := CA.trans (implicitBudget_mono (D := A) (Nat.zero_le m))
  have normz : ‖z‖ ≤ C := norm_prod_le_iff.mpr ⟨pbound,sbound⟩
  have PF : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa [P] using norm_fst_le v)
  have NF (i : Fin n) : ‖F i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact norm_prod_le_iff.mpr ⟨norm_fst_le v,(norm_le_pi_norm v.2 i).trans (norm_snd_le v)⟩
  have jetF (i : Fin n) : JetBound (𝕜 := ℝ) m C (F i) z :=
    JetBound.linear _ ((NF i).trans C1)
      (((F i).le_of_opNorm_le (NF i) z).trans (by simpa using normz)) m
  have jetP : JetBound (𝕜 := ℝ) m C P z := JetBound.linear _ (PF.trans C1) pbound m
  have jq := qjet.comp jetP C1
  have jf (i : Fin n) : JetBound (𝕜 := ℝ) m J (fun a : E' => U (a.1,a.2 i)) z :=
    (field i).comp (f := F i) (jetF i) C1
  let g : E' → Fin n → Plane := fun a => stageUpdate T.1 (fun y => U (a.1,y)) (1,q a.1) a.2
  have ambient : JetBound (𝕜 := ℝ) m A g z := by
    apply jet_pi (by linarith only [A1])
    intro i
    have jj := jet_add jq (jet_weighted (show 0 ≤ J by linarith only [Jc,C1]) (row i) jf)
    have equ : (fun a : E' => g a i) =
        fun a => (q ∘ P) a+∑ j, T.1 i j • U (a.1,a.2 j) := by
      funext a; simp [g,stageUpdate,P]
    rw [equ]
    exact jj.mono le_rfl (by dsimp [A,J]; ring_nf; exact le_rfl)
  have fix : S =ᶠ[𝓝 p] fun a => g (a,S a) :=
    rows.mono fun a ha => funext fun i => ha i
  have con : ‖fderiv ℝ (fun u : Fin n → Plane => g (p,u)) (S p)‖ ≤ 1/2 := by
    apply norm_fderiv_le_of_lip' ℝ (by norm_num)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds inside] with u hu
    exact update_contraction (p := (1,q p)) K0 row lip (by simpa using small) hu.le inside.le
  have normVert (v : Fin n → Plane) : ‖fderiv ℝ g z (0,v)‖ ≤ (1/2)*‖v‖ := by
    have hg := ambient.regular.differentiableAt (by simp)
    have ds := hg.hasFDerivAt.comp (S p) (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (S p))
    exact ((fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ E _)).le_of_opNorm_le
      (ds.fderiv ▸ con) v
  have sj : JetBound (𝕜 := ℝ) m D S p :=
    implicit_jet_bound A1 m regular (sbound.trans CA) ambient fix normVert
  have graph : JetBound (𝕜 := ℝ) m D (fun a => (a,S a)) p :=
    (JetBound.linear (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.norm_id_le.trans D1)
      (pbound.trans CD) m).prodMk sj
  refine ⟨sj,?_⟩
  have each (i : Fin n) : JetBound (𝕜 := ℝ) m ((m.factorial : ℝ)*C*D^m)
      (fun a => U (a,S a i)) p := by
    have fj : JetBound (𝕜 := ℝ) m D (fun a => (a,S a i)) p := graph.map (F i) (NF i)
    exact (field i).comp (f := fun a : E => (a,S a i)) fj D1
  exact jet_add qjet (jet_weighted (by positivity) wt each)

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

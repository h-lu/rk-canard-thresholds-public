module
public import RKPilot.GeneralTableau.AdmissionBridgeLimit

/-! The finite-order within-domain limit retains the *literal* mixed
jets, by evaluating its joint derivatives in the same coordinate
directions as those of the steps. No loss of the anisotropic bound
is incurred by the coarse compactness norm at fixed positive r. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Physical ReferenceJets
open scoped ContDiff Topology
noncomputable section

theorem partial_within_column {I Λ : Set ℝ} {g : Graph}
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (reg : DifferentiableOn ℝ (Function.uncurry g) (I ×ˢ Λ)) (b : Bool) :
    EqOn (Function.uncurry (partialWithin I Λ b g))
      (fun p => fderivWithin ℝ (Function.uncurry g) (I ×ˢ Λ) p (partialDir b)) (I ×ˢ Λ) := by
  rintro ⟨x,l⟩ hp
  have d := (reg (x,l) hp).hasFDerivWithinAt
  cases b
  · change derivWithin (g x) Λ l=fderivWithin ℝ (Function.uncurry g) (I ×ˢ Λ) (x,l) (0,1)
    have dr := d.comp_hasDerivWithinAt l
      (((hasDerivAt_const l x).prodMk (hasDerivAt_id' l)).hasDerivWithinAt)
      (show MapsTo (fun t : ℝ => (x,t)) Λ (I ×ˢ Λ) from fun t ht => ⟨hp.1,ht⟩)
    exact dr.derivWithin (uniL l hp.2)
  · change derivWithin (g · l) I x=fderivWithin ℝ (Function.uncurry g) (I ×ˢ Λ) (x,l) (1,0)
    have dr := d.comp_hasDerivWithinAt x
      (((hasDerivAt_id' x).prodMk (hasDerivAt_const x l)).hasDerivWithinAt)
      (show MapsTo (fun t : ℝ => (t,l)) I (I ×ˢ Λ) from fun t ht => ⟨ht,hp.2⟩)
    exact dr.derivWithin (uniX x hp.1)

theorem partial_within_regular {I Λ : Set ℝ} {g : Graph} {n : ℕ}
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (reg : ContDiffOn ℝ (↑(n+1)) (Function.uncurry g) (I ×ˢ Λ)) (b : Bool) :
    ContDiffOn ℝ (↑n) (Function.uncurry (partialWithin I Λ b g)) (I ×ˢ Λ) := by
  have r := reg.fderivWithin (m := (n:ℕ∞ω)) (uniX.prod uniL) (by simp [Nat.cast_add])
  have sm := (ContinuousLinearMap.apply ℝ ℝ (partialDir b)).contDiff.comp_contDiffOn r
  exact sm.congr (partial_within_column uniX uniL (reg.differentiableOn (by simp)) b)

theorem word_within_regular {I Λ : Set ℝ} {g : Graph} {n : ℕ}
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (reg : ContDiffOn ℝ (↑n) (Function.uncurry g) (I ×ˢ Λ))
    (ds : List Bool) (len : ds.length≤n) :
    ContDiffOn ℝ (↑(n-ds.length)) (Function.uncurry (withinWord I Λ ds g)) (I ×ˢ Λ) := by
  induction ds using List.reverseRecOn generalizing n g with
  | nil => simpa [withinWord] using reg
  | append_singleton ds b ih =>
    have nn : n=(n-1)+1 := by simp at len; omega
    have r : ContDiffOn ℝ (↑(n-1)) (Function.uncurry (partialWithin I Λ b g)) (I ×ˢ Λ) :=
      partial_within_regular uniX uniL (by rw [← nn]; exact reg) b
    have result := ih r (by simp at len; omega)
    have same : n-1-ds.length=n-(ds++[b]).length := by simp; omega
    rw [same] at result
    simpa only [withinWord,List.foldr_append,List.foldr_cons,List.foldr_nil] using result

/-- The directions depend on the word, not on the graph or the
parameter index. This is the evaluation used to pass weighted
coordinate derivatives to the limit. -/
theorem word_within_value {I Λ : Set ℝ} (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (ds : List Bool) :
    ∃ k : ℕ, k=ds.length ∧ ∃ v : Fin k→Plane,
      ∀ g : Graph, ContDiffOn ℝ (↑k) (Function.uncurry g) (I ×ˢ Λ) →
        ∀ p∈I ×ˢ Λ, (withinWord I Λ ds g) p.1 p.2=
          iteratedFDerivWithin ℝ k (Function.uncurry g) (I ×ˢ Λ) p v := by
  let s := I ×ˢ Λ
  have uni := uniX.prod uniL
  induction ds using List.reverseRecOn with
  | nil =>
    refine ⟨0,rfl,Fin.elim0,fun g _ p _ => ?_⟩
    rw [iteratedFDerivWithin_zero_apply]; rfl
  | append_singleton ds b ih =>
    obtain ⟨k,kl,v,e⟩ := ih
    refine ⟨k+1,by simp [kl],Fin.snoc v (partialDir b),?_⟩
    intro g reg p hp
    let g' := partialWithin I Λ b g
    let f := Function.uncurry g
    have r := partial_within_regular uniX uniL reg b
    have val := e g' r p hp
    have df := reg.fderivWithin (m := (k:ℕ∞ω)) uni (by simp [Nat.cast_add])
    let A := ContinuousLinearMap.apply ℝ ℝ (partialDir b)
    have eq : EqOn (Function.uncurry g') (A ∘ fderivWithin ℝ f s) s :=
      partial_within_column uniX uniL (reg.differentiableOn (by simp)) b
    have deq := A.iteratedFDerivWithin_comp_left (df p hp) uni hp le_rfl
    rw [iteratedFDerivWithin_congr eq hp k,deq] at val
    have goal : withinWord I Λ (ds++[b]) g=withinWord I Λ ds g' := by
      simp [withinWord,List.foldr_append,g']
    rw [goal,val,iteratedFDerivWithin_succ_apply_right uni hp,Fin.init_snoc,Fin.snoc_last]
    rfl

/-- Uniform estimates of exactly the mixed words being retained pass
to a within-domain C6 limit. This applies both to the collar
difference and to the physical bridge height. -/
theorem mixed_of_joint_limit {ι : Type*} (u : Ultrafilter ι) {I Λ : Set ℝ}
    {f : ι→Graph} {g : Graph} {B : ℕ→ℝ}
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (rg : ContDiffOn ℝ 6 (Function.uncurry g) (I ×ˢ Λ))
    (rf : ∀ a, ContDiffOn ℝ 6 (Function.uncurry (f a)) (I ×ˢ Λ))
    (lim : ∀ p∈I ×ˢ Λ, ∀ k≤6, Tendsto
      (fun a => iteratedFDerivWithin ℝ k (Function.uncurry (f a)) (I ×ˢ Λ) p) (u : Filter ι)
        (𝓝 (iteratedFDerivWithin ℝ k (Function.uncurry g) (I ×ˢ Λ) p)))
    (mixed : ∀ a, jetBounds (f a) I Λ 4 2 B) : jetBounds g I Λ 4 2 B := by
  intro i hi j hj
  let ds := List.replicate i true++List.replicate j false
  have len : ds.length≤6 := by simp [ds]; omega
  have r := word_within_regular uniX uniL rg ds len
  rw [word_mixed] at r
  have eqn : 6-ds.length=6-i-j := by simp [ds]; omega
  rw [eqn] at r
  refine ⟨r.continuousOn,?_⟩
  intro x hx L hl
  let p : Plane := (x,L)
  have hp : p∈I ×ˢ Λ := ⟨hx,hl⟩
  obtain ⟨k,klen,v,val⟩ := word_within_value uniX uniL ds
  have k6 : k≤6 := klen ▸ len
  have value (G : Graph) (smooth : ContDiffOn ℝ 6 (Function.uncurry G) (I ×ˢ Λ)) :
      RKPilot.SmallStep.mixed I Λ i j G x L=
        iteratedFDerivWithin ℝ k (Function.uncurry G) (I ×ˢ Λ) p v := by
    have e := val G (smooth.of_le (by exact_mod_cast k6)) p hp
    rw [word_mixed] at e
    exact e
  have tl := ((continuous_eval_const v).tendsto _).comp (lim p hp k k6)
  rw [← value g rg] at tl
  have exactlim : Tendsto (fun a => RKPilot.SmallStep.mixed I Λ i j (f a) x L) (u : Filter ι)
      (𝓝 (RKPilot.SmallStep.mixed I Λ i j g x L)) :=
    tl.congr' (Eventually.of_forall fun a => (value (f a) (rf a)).symm)
  refine ⟨le_of_tendsto exactlim.abs (Eventually.of_forall fun a => ((mixed a i hi j hj).2 x hx L hl).1),
    fun ip => ?_,fun iz jq => ?_⟩
  · have df := (r.differentiableOn (by exact_mod_cast (show 6-i-j≠0 by omega)) p hp).hasFDerivWithinAt
    exact (df.comp_hasDerivWithinAt x (((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt)
      (show MapsTo (fun s : ℝ => (s,L)) I (I ×ˢ Λ) from fun s hs => ⟨hs,hl⟩)).differentiableWithinAt
  · have df := (r.differentiableOn (by exact_mod_cast (show 6-i-j≠0 by omega)) p hp).hasFDerivWithinAt
    exact (df.comp_hasDerivWithinAt L (((hasDerivAt_const L x).prodMk (hasDerivAt_id' L)).hasDerivWithinAt)
      (show MapsTo (fun s : ℝ => (x,s)) Λ (I ×ˢ Λ) from fun s hs => ⟨hx,hs⟩)).differentiableWithinAt

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

module
public import RKPilot.GeneralTableau.AdmissionMixedReadback
public import RKPilot.GeneralTableau.AdmissionBridgeScaledJets

/-! Literal within-rectangle mixed derivatives from local ambient
extensions at the closed faces. The directional product, rather than
the total-order physical operator norm, retains the unscaled L jets. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Physical ReferenceJets CoupledTransport.SelectedWing
open scoped ContDiff Topology BigOperators
noncomputable section

def withinWord (I Λ : Set ℝ) (ds : List Bool) (g : Graph) : Graph :=
  ds.foldr (partialWithin I Λ) g

def axisWord (ds : List Bool) (f : Plane→ℝ) : Plane→ℝ :=
  ds.foldr (fun b => axisPartial (partialDir b)) f

theorem word_mixed (I Λ : Set ℝ) (g : Graph) (i j : ℕ) :
    withinWord I Λ (List.replicate i true++List.replicate j false) g=mixed I Λ i j g := by
  unfold withinWord mixed
  rw [List.foldr_append]
  have e (b : Bool) (k : ℕ) (f : Graph) :
      (List.replicate k b).foldr (partialWithin I Λ) f=((partialWithin I Λ b)^[k]) f := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ,List.foldr_cons,ih,Function.iterate_succ_apply']
  rw [e,e]
  rfl

theorem slice_x_eq {I Λ : Set ℝ} {g : Graph} {f : Plane→ℝ} {p : Plane}
    (eq : Function.uncurry g =ᶠ[𝓝[I ×ˢ Λ] p] f) (hp : p∈I ×ˢ Λ) :
    (g · p.2) =ᶠ[𝓝[I] p.1] fun x => f (x,p.2) := by
  have t : Tendsto (fun x : ℝ => (x,p.2)) (𝓝[I] p.1) (𝓝[I ×ˢ Λ] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨
      (show ContinuousAt (fun x : ℝ => (x,p.2)) p.1 from continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ x in 𝓝[I] p.1, x∈I from self_mem_nhdsWithin).mono fun x hx => ⟨hx,hp.2⟩⟩
  exact t.eventually eq

theorem slice_L_eq {I Λ : Set ℝ} {g : Graph} {f : Plane→ℝ} {p : Plane}
    (eq : Function.uncurry g =ᶠ[𝓝[I ×ˢ Λ] p] f) (hp : p∈I ×ˢ Λ) :
    g p.1 =ᶠ[𝓝[Λ] p.2] fun l => f (p.1,l) := by
  have t : Tendsto (fun l : ℝ => (p.1,l)) (𝓝[Λ] p.2) (𝓝[I ×ˢ Λ] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨
      (show ContinuousAt (fun l : ℝ => (p.1,l)) p.2 from continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ l in 𝓝[Λ] p.2, l∈Λ from self_mem_nhdsWithin).mono fun l hl => ⟨hp.1,hl⟩⟩
  exact t.eventually eq

/-- Read one derivative on its actual closed interval; the germ can
change with the target without changing the within derivative. -/
theorem partial_local_germ {I Λ : Set ℝ} {g : Graph} {f : Plane→ℝ} {p : Plane}
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (eq : Function.uncurry g =ᶠ[𝓝[I ×ˢ Λ] p] f)
    (reg : ContDiffAt ℝ 1 f p) (b : Bool) :
    Function.uncurry (partialWithin I Λ b g) =ᶠ[𝓝[I ×ˢ Λ] p] axisPartial (partialDir b) f := by
  have near := eventually_eventually_nhdsWithin.mpr eq
  filter_upwards [self_mem_nhdsWithin,near,(reg.eventually (by decide)).filter_mono nhdsWithin_le_nhds]
    with q hq same smooth
  rcases q with ⟨x,l⟩
  cases b
  · change derivWithin (g x) Λ l=axisPartial (0,1) f (x,l)
    rw [(slice_L_eq same hq).derivWithin_eq_of_mem hq.2]
    exact (((smooth.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt l
      ((hasDerivAt_const l x).prodMk (hasDerivAt_id' l))).hasDerivWithinAt.derivWithin (uniL l hq.2))
  · change derivWithin (g · l) I x=axisPartial (1,0) f (x,l)
    rw [(slice_x_eq same hq).derivWithin_eq_of_mem hq.1]
    exact (((smooth.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x l))).hasDerivWithinAt.derivWithin (uniX x hq.1))

theorem axis_regular_local {f : Plane→ℝ} {p : Plane} {n : ℕ} (d : Plane)
    (hf : ContDiffAt ℝ (↑(n+1)) f p) : ContDiffAt ℝ (↑n) (axisPartial d f) p :=
  (ContinuousLinearMap.apply ℝ ℝ d).contDiff.contDiffAt.comp p
    (hf.fderiv_right (by simp [Nat.cast_add]))

theorem local_word_germ {I Λ : Set ℝ} {g : Graph} {f : Plane→ℝ} {p : Plane} {n : ℕ}
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (eq : Function.uncurry g =ᶠ[𝓝[I ×ˢ Λ] p] f) (reg : ContDiffAt ℝ (↑n) f p)
    (ds : List Bool) (len : ds.length≤n) :
    (Function.uncurry (withinWord I Λ ds g) =ᶠ[𝓝[I ×ˢ Λ] p] axisWord ds f) ∧
      ContDiffAt ℝ (↑(n-ds.length)) (axisWord ds f) p := by
  induction ds using List.reverseRecOn generalizing g f n with
  | nil => simpa [axisWord,withinWord] using And.intro eq reg
  | append_singleton ds b ih =>
    have nn : 1≤n := by simp at len; omega
    have nn' : n=(n-1)+1 := by omega
    have e := partial_local_germ uniX uniL eq (reg.of_le (by exact_mod_cast nn)) b
    have r : ContDiffAt ℝ (↑(n-1)) (axisPartial (partialDir b) f) p :=
      axis_regular_local _ (by rw [← nn']; exact reg)
    have e' := ih e r (by simp at len; omega)
    have same : n-1-ds.length=n-(ds++[b]).length := by simp; omega
    rw [same] at e'
    simpa only [withinWord,axisWord,List.foldr_append,List.foldr_cons,List.foldr_nil] using e'

/-- The actual mixed ambient derivative can be read as a single
multilinear derivative with precisely the chosen argument directions.
Return its directions with the product identity for arbitrary scale
maps, avoiding a total-order norm over the unscaled physical base. -/
theorem ambient_word_value {f : Plane→ℝ} {p : Plane} (ds : List Bool)
    (reg : ContDiffAt ℝ (↑ds.length) f p) :
    ∃ n : ℕ, n=ds.length ∧ ∃ v : Fin n→Plane,
      axisWord ds f p=iteratedFDeriv ℝ n f p v ∧
      ∀ A : Plane→L[ℝ] Plane, (∏ i, ‖A (v i)‖)=(ds.map fun b => ‖A (partialDir b)‖).prod := by
  induction ds using List.reverseRecOn generalizing f with
  | nil =>
    refine ⟨0,rfl,Fin.elim0,?_,fun A => by simp⟩
    rw [iteratedFDeriv_zero_apply]
    rfl
  | append_singleton ds b ih =>
    have r : ContDiffAt ℝ (↑(ds.length+1)) f p := by simpa using reg
    have r' := axis_regular_local (partialDir b) r
    obtain ⟨n,nn,v,value,product⟩ := ih r'
    let d := partialDir b
    let F := fun s => fderiv ℝ f s
    have fr : ContDiffAt ℝ (↑n) F p := r.fderiv_right (by simp [nn,Nat.cast_add])
    let A := ContinuousLinearMap.apply ℝ ℝ d
    have eq : iteratedFDeriv ℝ n (axisPartial d f) p =
        A.compContinuousMultilinearMap (iteratedFDeriv ℝ n F p) :=
      A.iteratedFDeriv_comp_left fr le_rfl
    refine ⟨n+1,by simp [nn],Fin.snoc v d,?_,?_⟩
    · rw [show axisWord (ds++[b]) f=axisWord ds (axisPartial d f) by
        simp [axisWord,List.foldr_append,d],value,eq,iteratedFDeriv_succ_apply_right,
        Fin.init_snoc,Fin.snoc_last]
      rfl
    · intro A'
      have e : (fun i : Fin (n+1) => ‖A' (Fin.snoc (α := fun _ => Plane) v d i)‖)=Fin.snoc (fun i => ‖A' (v i)‖) ‖A' d‖ := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      rw [e,Fin.prod_snoc,product]
      simp [List.map_append,List.prod_append,d]

/-- Scale only x, not L. The proof checks the literal mixed derivatives
including the two closed coordinate faces. A local extension is
sufficient even when a new inverse phase is needed at an adjacent seam. -/
theorem physical_mixed_from_local {I Λ : Set ℝ} {g : Graph} {φ : ℝ→ℝ}
    {r B P : ℝ} (w : Wing) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (P0 : 0≤P)
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (curve : ∀ x∈I, JetBound (𝕜 := ℝ) 6 P φ x)
    (loc : ∀ q∈I ×ˢ Λ, ∃ f : Plane→ℝ,
      let p := (outward w*q.1/r,q.2)
      ContDiffAt ℝ 6 f p ∧ (∀ k≤6, ‖iteratedFDeriv ℝ k f p‖≤B) ∧
      Function.uncurry g =ᶠ[𝓝[I ×ˢ Λ] q] fun b => φ b.1+r^2*f (outward w*b.1/r,b.2)) :
    jetBounds g I Λ 4 2 (fun i => (P+B)/r^(i-2)) := by
  let A : Plane→L[ℝ] Plane :=
    ((outward w/r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  have ax (b : Bool) : ‖A (partialDir b)‖=if b then 1/r else 1 := by
    cases b <;> simp [A,partialDir,Prod.norm_def,Real.norm_eq_abs,
      show |outward w|=1 by cases w <;> norm_num [outward],abs_of_pos rp,rp.le]
  have idnorm (b : Bool) : ‖(ContinuousLinearMap.id ℝ Plane) (partialDir b)‖=1 := by
    cases b <;> norm_num [partialDir,Prod.norm_def]
  intro i hi j hj
  let ds := List.replicate i true++List.replicate j false
  let d := I ×ˢ Λ
  have len : ds.length≤6 := by simp [ds]; omega
  let v := mixed I Λ i j g
  have germ (q : Plane) (hq : q∈d) :
      ∃ F : Plane→ℝ, Function.uncurry v =ᶠ[𝓝[d] q] F ∧
        ContDiffAt ℝ (↑(6-i-j)) F q ∧ |F q|≤(P+B)/r^(i-2) := by
    obtain ⟨f,fr,fb,eq⟩ := loc q hq
    let p := A q
    let ψ := φ ∘ X
    let F := fun t : Plane => ψ t+r^2*f (A t)
    have aj (b : Plane) : A b=(outward w*b.1/r,b.2) := by
      apply Prod.ext
      · change outward w/r*b.1=outward w*b.1/r; ring
      · rfl
    have eq' : Function.uncurry g =ᶠ[𝓝[d] q] F := by
      refine eq.trans (Eventually.of_forall fun b => ?_)
      change φ b.1+r^2*f (outward w*b.1/r,b.2)=φ b.1+r^2*f (A b)
      rw [aj b]
    have tr : ContDiffAt ℝ 6 f (A q) := (aj q).symm ▸ fr
    have cr := (curve q.1 hq.1).regular.of_le (by simp : (6:ℕ∞ω)≤ω)
    have pr : ContDiffAt ℝ 6 ψ q := cr.comp q X.contDiff.contDiffAt
    have sr : ContDiffAt ℝ 6 (f ∘ A) q := tr.comp q A.contDiff.contDiffAt
    have reg : ContDiffAt ℝ 6 F q := pr.add (sr.const_smul (r^2))
    have ⟨read,regular⟩ := local_word_germ uniX uniL eq' reg ds len
    rw [word_mixed] at read
    have eqn : 6-ds.length=6-i-j := by simp [ds]; omega
    rw [eqn] at regular
    refine ⟨axisWord ds F,read,regular,?_⟩
    obtain ⟨k,kl,dirs,value,prod⟩ := ambient_word_value ds (reg.of_le (by exact_mod_cast len))
    have k6 : k≤6 := kl ▸ len
    have fder : ‖iteratedFDeriv ℝ k f (A q)‖≤B := by rw [aj q]; exact fb k k6
    have prod1 : (∏ i, ‖dirs i‖)=1 := by
      have e := prod (ContinuousLinearMap.id ℝ Plane)
      rw [show (fun b => ‖(ContinuousLinearMap.id ℝ Plane) (partialDir b)‖)=(fun _ : Bool => (1:ℝ)) from funext idnorm] at e
      simpa [ds,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate] using e
    have prodA : (∏ i, ‖A (dirs i)‖)=(1/r)^i := by
      rw [prod A]
      simp [ds,ax,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]
    have Xn : ‖X‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun p => by simpa [X] using norm_fst_le p)
    have ψbound : ‖iteratedFDeriv ℝ k ψ q‖≤P := by
      have b := affine_jet_norm (g := φ) (L := X) (c := 0) (x := q) (k := k)
        (by rw [zero_add]; exact cr.of_le (by exact_mod_cast k6)) P0
        (by rw [zero_add]; exact (curve q.1 hq.1).bound k k6) Xn
      rw [show (fun p => φ (0+X p))=ψ by funext p; rw [zero_add]; rfl,one_pow,mul_one] at b
      exact b
    have φpart := (iteratedFDeriv ℝ k ψ q).le_of_opNorm_le ψbound dirs
    rw [prod1,mul_one] at φpart
    have fpart := (iteratedFDeriv ℝ k f (A q)).le_of_opNorm_le fder (fun i => A (dirs i))
    rw [prodA] at fpart
    have eqd : iteratedFDeriv ℝ k (f ∘ A) q =
        (iteratedFDeriv ℝ k f (A q)).compContinuousLinearMap (fun _ => A) := by
      simpa only [zero_add,Function.comp_def] using affine_jet A 0 q k
        (by rw [zero_add]; exact tr.of_le (by exact_mod_cast k6))
    rw [value,show F=(fun t => ψ t+r^2 • (f ∘ A) t) from rfl,
      fun_iteratedFDeriv_add_apply (pr.of_le (by exact_mod_cast k6))
        ((sr.of_le (by exact_mod_cast k6)).const_smul _),
      iteratedFDeriv_const_smul_apply' (sr.of_le (by exact_mod_cast k6)),eqd]
    simp only [add_apply,smul_apply,smul_eq_mul,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have b : |(iteratedFDeriv ℝ k ψ q) dirs+
        r^2*(iteratedFDeriv ℝ k f (A q)) (fun i => A (dirs i))|≤P+r^2*(B*(1/r)^i) := by
      refine (abs_add_le ..).trans (add_le_add φpart ?_)
      rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul_of_nonneg_left fpart (sq_nonneg r)
    have pow : r^(i-2)≤1 := pow_le_one₀ rp.le r1
    have pbound : P≤P/r^(i-2) := le_div_self P0 (pow_pos rp _) pow
    have nbound : r^2*(B*(1/r)^i)≤B/r^(i-2) := by
      by_cases i2 : 2 ≤ i
      · have e : (1/r)^i=(1/r)^(i-2)*(1/r)^2 := by
          rw [← pow_add,show i-2+2=i by omega]
        rw [e]
        simp only [div_pow,one_pow]
        field_simp [rp.ne']
        exact le_rfl
      · have i2' : i≤2 := by omega
        have e : i-2=0 := by omega
        rw [e,pow_zero,div_one]
        have b : r^2*(1/r)^i≤1 := by
          rw [one_div,inv_pow,← div_eq_mul_inv]
          apply (div_le_iff₀ (pow_pos rp _)).mpr
          simpa using pow_le_pow_of_le_one rp.le r1 i2'
        nlinarith only [mul_le_mul_of_nonneg_left b B0]
    exact b.trans (by rw [add_div]; exact add_le_add pbound nbound)
  refine ⟨fun q hq => ?_,?_⟩
  · obtain ⟨F,eq,reg,b⟩ := germ q hq
    exact reg.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem eq hq
  intro x hx L hL
  let q : Plane := (x,L)
  have hq : q∈d := ⟨hx,hL⟩
  obtain ⟨F,eq,reg,bd⟩ := germ q hq
  refine ⟨?_,fun ip => ?_,fun iz jq => ?_⟩
  · have same : mixed I Λ i j g x L=F q := eq.eq_of_nhdsWithin hq
    rw [same]
    exact bd
  · have df := (reg.differentiableAt (by exact_mod_cast (show 6-i-j≠0 by omega))).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L))
    exact df.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem (slice_x_eq eq hq) hx
  · have df := (reg.differentiableAt (by exact_mod_cast (show 6-i-j≠0 by omega))).hasFDerivAt.comp_hasDerivAt L
      ((hasDerivAt_const L x).prodMk (hasDerivAt_id' L))
    exact df.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem (slice_L_eq eq hq) hL

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

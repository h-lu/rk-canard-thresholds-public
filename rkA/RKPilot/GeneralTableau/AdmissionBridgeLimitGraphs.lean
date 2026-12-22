module
public import RKPilot.GeneralTableau.AdmissionBridgeLimitMixed
public import RKPilot.GeneralTableau.AdmissionFlowCollar

/-! A joint C7 bound on the closed pasted graph at each fixed radius,
and the same-collar finite-jet limit. The coarse norm used for
compactness may depend on r; the bounds passed to that limit are the
original weighted mixed bounds with a constant independent of r. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning
open scoped ContDiff Topology
noncomputable section

theorem paste_interval (δ : ℝ) (δp : 0<δ) (w : Wing) :
    collar δ w ∪ bridge δ w =
      match w with
      | .attracting => Icc (-2*δ) 0
      | .repelling => Icc 0 (2*δ) := by
  ext x
  cases w <;> simp only [collar,bridge,mem_union,mem_Icc]
  · constructor
    · rintro (h|h) <;> constructor <;> linarith only [h.1,h.2,δp]
    · intro h
      by_cases b : x≤ -δ/2
      · exact Or.inl ⟨h.1,b⟩
      · exact Or.inr ⟨by linarith only [b,δp],h.2⟩
  · constructor
    · rintro (h|h) <;> constructor <;> linarith only [h.1,h.2,δp]
    · intro h
      by_cases b : δ/2≤x
      · exact Or.inl ⟨b,h.2⟩
      · exact Or.inr ⟨h.1,by linarith only [b,δp]⟩

theorem paste_convex {δ : ℝ} (δp : 0<δ) (w : Wing) :
    Convex ℝ (collar δ w ∪ bridge δ w) := by
  rw [paste_interval δ δp]
  cases w <;> exact convex_Icc ..

theorem paste_unique {δ : ℝ} (δp : 0<δ) (w : Wing) :
    UniqueDiffOn ℝ (collar δ w ∪ bridge δ w) := by
  rw [paste_interval δ δp]
  cases w <;> apply uniqueDiffOn_Icc <;> linarith

theorem bridge_unique {δ : ℝ} (δp : 0<δ) (w : Wing) :
    UniqueDiffOn ℝ (bridge δ w) := by
  cases w <;> simp only [bridge] <;> apply uniqueDiffOn_Icc <;> linarith

theorem physical_joint_from_local {s : Set Plane} {g : Plane→ℝ} {φ : ℝ→ℝ}
    {r B P : ℝ} (w : Wing) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (P0 : 0≤P)
    (uni : UniqueDiffOn ℝ s)
    (curve : ∀ q∈s, JetBound (𝕜 := ℝ) 7 P φ q.1)
    (loc : ∀ q∈s, ∃ f : Plane→ℝ, ContDiffAt ℝ 7 f (outward w*q.1/r,q.2) ∧
      (∀ k≤7, ‖iteratedFDeriv ℝ k f (outward w*q.1/r,q.2)‖≤B) ∧
      g =ᶠ[𝓝[s] q] fun b => φ b.1+r^2*f (outward w*b.1/r,b.2)) :
    ContDiffOn ℝ 7 g s ∧ ∀ q∈s, ∀ k≤7, ‖iteratedFDerivWithin ℝ k g s q‖≤P+B*(1/r)^7 := by
  let A : Plane→L[ℝ] Plane :=
    ((outward w/r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  have rinv : 1≤1/r := (le_div_iff₀ rp).mpr (by simpa using r1)
  have An : ‖A‖≤1/r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans rinv)
    intro p
    apply norm_prod_le_iff.mpr
    refine ⟨?_,(norm_snd_le p).trans (le_mul_of_one_le_left (norm_nonneg p) rinv)⟩
    change |outward w/r*p.1|≤_
    rw [abs_mul,abs_div,show |outward w|=1 by cases w <;> norm_num [outward],abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) (by positivity)
  have Xn : ‖X‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun p => by simpa [X] using norm_fst_le p)
  have aj (b : Plane) : A b=(outward w*b.1/r,b.2) := by
    apply Prod.ext
    · change outward w/r*b.1=outward w*b.1/r; ring
    · rfl
  have r2 : r^2≤1 := pow_le_one₀ rp.le r1
  have loc' (q : Plane) (hq : q∈s) : ∃ F : Plane→ℝ, g =ᶠ[𝓝[s] q] F ∧
      ContDiffAt ℝ 7 F q ∧ ∀ k≤7, ‖iteratedFDeriv ℝ k F q‖≤P+B*(1/r)^7 := by
    obtain ⟨f,fr,fb,eq⟩ := loc q hq
    let ψ := φ ∘ X
    let F := fun t : Plane => ψ t+r^2 • (f ∘ A) t
    have tr : ContDiffAt ℝ 7 f (A q) := (aj q).symm ▸ fr
    have cr := (curve q hq).regular.of_le (by simp : (7:ℕ∞ω)≤ω)
    have pr : ContDiffAt ℝ 7 ψ q := cr.comp q X.contDiff.contDiffAt
    have sr : ContDiffAt ℝ 7 (f ∘ A) q := tr.comp q A.contDiff.contDiffAt
    refine ⟨F,eq.trans (Eventually.of_forall fun p => ?_),pr.add (sr.const_smul _),?_⟩
    · change φ p.1+r^2*f (outward w*p.1/r,p.2)=φ p.1+r^2*f (A p)
      rw [aj]
    · intro k hk
      have p := affine_jet_norm (g := φ) (L := X) (c := 0) (x := q) (k := k)
        (by rw [zero_add]; exact cr.of_le (by exact_mod_cast hk)) P0
        (by rw [zero_add]; exact (curve q hq).bound k hk) Xn
      rw [show (fun p => φ (0+X p))=ψ by funext p; rw [zero_add]; rfl,one_pow,mul_one] at p
      have b := affine_jet_norm (g := f) (L := A) (c := 0) (x := q) (k := k)
        (by rw [zero_add]; exact tr.of_le (by exact_mod_cast hk)) B0
        (by rw [zero_add,aj]; exact fb k hk) An
      rw [show (fun p => f (0+A p))=f ∘ A by funext p; rw [zero_add]; rfl] at b
      rw [show F=(fun p => ψ p+r^2 • (f ∘ A) p) from rfl,
        fun_iteratedFDeriv_add_apply (pr.of_le (by exact_mod_cast hk))
          ((sr.of_le (by exact_mod_cast hk)).const_smul _),
        iteratedFDeriv_const_smul_apply' (sr.of_le (by exact_mod_cast hk))]
      refine (norm_add_le ..).trans (add_le_add p ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left b (sq_nonneg r)).trans
        ((mul_le_of_le_one_left (by positivity) r2).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rinv hk) B0))
  refine ⟨fun q hq => ?_,fun q hq k hk => ?_⟩
  · obtain ⟨F,eq,reg,_⟩ := loc' q hq
    exact reg.contDiffWithinAt.congr_of_eventuallyEq_of_mem eq hq
  · obtain ⟨F,eq,reg,bound⟩ := loc' q hq
    rw [eq.iteratedFDerivWithin_eq (eq.eq_of_nhdsWithin hq) k,
      iteratedFDerivWithin_eq_iteratedFDeriv uni (reg.of_le (by exact_mod_cast hk)) hq]
    exact bound k hk

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B D P : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

theorem HighBridgeSeed.paste_joint (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (P0 : 0≤P)
    (small : U.driftHi*h*r^2<U.δ/8)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (jets : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
      let q := scaledPhase T J φ w d r h S i
      ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
        ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D) :
    let s := (collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi
    let f := fun q : Plane => gluedHeight T J φ U w d r h S a N (outward w*q.1,q.2)
    ContDiffOn ℝ 7 f s ∧
      ∀ q∈s, ∀ k≤7, ‖iteratedFDerivWithin ℝ k f s q‖≤P+max B D*(1/r)^7 := by
  apply physical_joint_from_local w rp r1 (B0.trans (le_max_left ..)) P0
    ((paste_unique valid.1 w).prod (uniqueDiffOn_Icc valid.2.1))
  · intro q hq
    have x : |q.1|≤2*U.δ := by
      rcases hq.1 with hc|hb
      · exact collar_coordinate_bound valid w hc
      · exact (bridge_coordinate_bound valid w hb).trans (by linarith only [valid.1])
    exact curve q.1 (x.trans_lt (by linarith only [valid.1]))
  · exact g.paste_local valid rp r1 B0 small curve jets

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

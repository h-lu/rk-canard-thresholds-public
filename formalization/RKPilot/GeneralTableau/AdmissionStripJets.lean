module
public import RKPilot.GeneralTableau.AdmissionDividedJets
import all RKPilot.GeneralTableau.CoupledInverse

/-! Higher derivatives of the actual cutoff-completed collar map. On
the open height plateau we retain the two small factors of the raw
divided increments. Outside the compact base cutoff the map is affine.
No derivative of a different cutoff or chart is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets
open scoped ContDiff Topology BigOperators
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_smooth_jet_bound {f : E → ℝ} {s : Set E} (com : IsCompact s)
    (smooth : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ x∈s, ∀ k≤m, ‖iteratedFDeriv ℝ k f x‖≤C := by
  induction m with
  | zero =>
    obtain ⟨C,hC⟩ := com.bddAbove_image (f := fun x => ‖f x‖) smooth.continuous.norm.continuousOn
    refine ⟨max 1 C,le_max_left ..,fun x hx k hk => ?_⟩
    have eq : k=0 := by omega
    rw [eq,norm_iteratedFDeriv_zero]
    exact (hC (mem_image_of_mem _ hx)).trans (le_max_right ..)
  | succ m ih =>
    obtain ⟨C,C1,old⟩ := ih
    obtain ⟨D,hD⟩ := com.bddAbove_image (f := fun x => ‖iteratedFDeriv ℝ (m+1) f x‖)
      ((smooth.of_le (show (↑(m+1) : ℕ∞ω)≤∞ by simp)).continuous_iteratedFDeriv').norm.continuousOn
    refine ⟨max C D,C1.trans (le_max_left ..),fun x hx k hk => ?_⟩
    by_cases km : k≤m
    · exact (old x hx k km).trans (le_max_left ..)
    · have eq : k=m+1 := by omega
      rw [eq]
      exact (hD (mem_image_of_mem _ hx)).trans (le_max_right ..)

theorem local_product_jets {f g : E → ℝ} {x : E} {C D : ℝ} {m : ℕ}
    (fr : ContDiffAt ℝ ∞ f x) (gr : ContDiffAt ℝ ∞ g x)
    (C0 : 0≤C) (D0 : 0≤D)
    (fb : ∀ k≤m, ‖iteratedFDeriv ℝ k f x‖≤C)
    (gb : ∀ k≤m, ‖iteratedFDeriv ℝ k g x‖≤D) :
    ∀ k≤m, ‖iteratedFDeriv ℝ k (fun t => f t*g t) x‖≤(2:ℝ)^m*C*D := by
  intro k hk
  -- Finite regularity suffices; the open neighbourhood is chosen
  -- at order k (the C^infty locus itself need not be open).
  let P := {y | ContDiffAt ℝ (↑k) f y ∧ ContDiffAt ℝ (↑k) g y}
  have op : IsOpen P := isOpen_iff_mem_nhds.mpr fun y hy =>
    (hy.1.eventually (by simp)).and (hy.2.eventually (by simp))
  have own : x∈P := ⟨fr.of_le (by simp),gr.of_le (by simp)⟩
  have fP : ContDiffOn ℝ (↑k) f P := fun y hy => hy.1.contDiffWithinAt
  have gP : ContDiffOn ℝ (↑k) g P := fun y hy => hy.2.contDiffWithinAt
  have b := norm_iteratedFDerivWithin_mul_le fP gP op.uniqueDiffOn own (n := k) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ op own] at b
  refine b.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*C*D := by
      apply Finset.sum_le_sum
      intro i hi
      have a : i≤k := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      apply mul_le_mul _ (gb _ (by omega)) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (fb _ (a.trans hk)) (by positivity)
    _ = (2:ℝ)^k*C*D := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose k
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) C0) D0
end

def stripHigher (T : BaseInput → Plane) (V : BaseInput → ℝ)
    (A ν h C : ℝ) (m : ℕ) : Prop :=
  ∀ z v, |v|≤A → ∀ k, 2≤k → k≤m →
    ‖iteratedFDeriv ℝ k T (z,v)‖≤C*h*ν ∧ ‖iteratedFDeriv ℝ k V (z,v)‖≤C*h

theorem cutoff_higher_budget {U : Uniform} {A : ℝ} {χ : Wing → Plane → ℝ} {K : ℝ}
    (cut : ∀ w, ChartCutoff U w (χ w) K) (m : ℕ) :
    ∃ Z≥(1:ℝ), ∀ w z, z∈chartRectangle U → ∀ v, |v|≤A → ∀ k≤m,
      ‖iteratedFDeriv ℝ k (fun t : BaseInput => χ w t.1) (z,v)‖≤Z := by
  have com : IsCompact (chartRectangle U ×ˢ Icc (-A) A) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have one (w : Wing) := compact_smooth_jet_bound com ((cut w).smooth.comp contDiff_fst) m
  choose Z one bounds using one
  refine ⟨max (Z .attracting) (Z .repelling),(one .attracting).trans (le_max_left ..),?_⟩
  intro w z hz v hv k hk
  exact (bounds w (z,v) ⟨hz,abs_le.mp hv⟩ k hk).trans (by cases w <;> first | exact le_max_left .. | exact le_max_right ..)

theorem cutoff_product_jets {U : Uniform} {w : Wing} {A K Z M : ℝ} {χ : Plane → ℝ}
    (cut : ChartCutoff U w χ K) (Z0 : 0≤Z) (M0 : 0≤M) (m : ℕ)
    (cb : ∀ z∈chartRectangle U, ∀ v, |v|≤A → ∀ k≤m,
      ‖iteratedFDeriv ℝ k (fun t : BaseInput => χ t.1) (z,v)‖≤Z)
    {f : BaseInput → ℝ} (raw : ∀ z∈chartRectangle U, ∀ v, |v|≤A → JetBound (𝕜 := ℝ) m M f (z,v))
    (z : Plane) (v : ℝ) (hv : |v|≤A) :
    ContDiffAt ℝ ∞ (fun t : BaseInput => χ t.1*f t) (z,v) ∧
    ∀ k≤m, ‖iteratedFDeriv ℝ k (fun t : BaseInput => χ t.1*f t) (z,v)‖≤(2:ℝ)^m*Z*M := by
  by_cases hz : z∈chartRectangle U
  · have gr : ContDiffAt ℝ ∞ (fun t : BaseInput => χ t.1) (z,v) := (cut.smooth.comp contDiff_fst).contDiffAt
    have fj := raw z hz v hv
    have fr := fj.regular.of_le (show (∞ : ℕ∞ω)≤ω by simp)
    exact ⟨gr.mul fr,local_product_jets gr fr Z0 M0 (cb z hz v hv) fj.bound⟩
  · have closed : IsClosed (chartRectangle U) := isClosed_Icc.prod isClosed_Icc
    have zero : (fun t : BaseInput => χ t.1*f t) =ᶠ[𝓝 (z,v)] fun _ => 0 := by
      filter_upwards [(closed.isOpen_compl.preimage continuous_fst).mem_nhds (x := (z,v)) hz] with t ht
      have e : χ t.1=0 := by
        by_contra nz
        obtain ⟨hx,hL⟩ := cut.support t.1 nz
        exact ht ⟨abs_le.mp hx.1,hL⟩
      simp [e]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq zero,fun k _ => ?_⟩
    rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
    by_cases kn : k=0
    · rw [kn,norm_iteratedFDeriv_zero,norm_zero]
      positivity
    · rw [iteratedFDeriv_const_of_ne kn,Pi.zero_apply,norm_zero]
      positivity

set_option maxHeartbeats 800000 in
/-- From the proved buffered physical jets to the very same completed
map. This is the higher-order analogue of stripSecond in the parent. -/
theorem completed_strip_higher {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d ν h A κ C K M Z : ℝ} {a1 : 1≤A} {χ : Plane → ℝ} {E P D}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (mp : 0≤M) (hp : 0≤h) (vp : 0≤ν) (κp : 0≤κ) (zp : 0≤Z)
    (m : ℕ)
    (cb : ∀ z∈chartRectangle U, ∀ v, |v|≤A → ∀ k≤m,
      ‖iteratedFDeriv ℝ k (fun t : BaseInput => χ t.1) (z,v)‖≤Z)
    (raw : let p := fun s : BaseInput => chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1
      ∀ z∈chartRectangle U, ∀ v, |v|≤A+1 →
        JetBound (𝕜 := ℝ) m (M*h*ν) (fun s => (p s).1-s.1.1) (z,v) ∧
        JetBound (𝕜 := ℝ) m (M*h) (fun s => dividedHeight φ ν (p s)-s.2) (z,v)) :
    stripHigher (fun t => E t.2 t.1) (fun t => P t.1 t.2) A ν h ((2:ℝ)^m*Z*(M+κ*(A+1))) m := by
  let p := fun s : BaseInput => chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1
  let X := fun s => χ s.1*((p s).1-s.1.1)
  let N := fun s => χ s.1*(dividedHeight φ ν (p s)-(1-κ*h)*s.2)
  let base := ContinuousLinearMap.fst ℝ Plane ℝ
  let normal := (1-κ*h) • ContinuousLinearMap.snd ℝ Plane ℝ
  let K₀ := M+κ*(A+1)
  have K0 : 0≤K₀ := by dsimp [K₀]; positivity
  have rawN (z) (hz : z∈chartRectangle U) (v) (hv : |v|≤A) :
      JetBound (𝕜 := ℝ) m (K₀*h) (fun s : BaseInput => dividedHeight φ ν (p s)-(1-κ*h)*s.2) (z,v) := by
    let L := (κ*h) • ContinuousLinearMap.snd ℝ Plane ℝ
    have Ln : ‖L‖≤κ*h*(A+1) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg κp hp)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg κp hp)
      apply ContinuousLinearMap.opNorm_le_bound _ (by linarith only [a1])
      intro u
      change ‖u.2‖≤_
      exact (norm_snd_le u).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [a1]))
    have Lval : ‖L (z,v)‖≤κ*h*(A+1) := by
      change |κ*h*v|≤_
      rw [abs_mul,abs_of_nonneg (mul_nonneg κp hp)]
      exact mul_le_mul_of_nonneg_left (hv.trans (by linarith)) (mul_nonneg κp hp)
    have jj := jet_add (raw z hz v (by linarith)).2 (JetBound.linear L Ln Lval m)
    have e : (fun s : BaseInput => dividedHeight φ ν (p s)-(1-κ*h)*s.2) =
        fun s => dividedHeight φ ν (p s)-s.2+L s := by
      funext s; change _ = _+κ*h*s.2; ring
    rw [e]
    exact jj.mono le_rfl (by dsimp [K₀]; ring_nf; exact le_rfl)
  intro z v hv k k2 km
  have nx := cutoff_product_jets cut zp (mul_nonneg (mul_nonneg mp hp) vp) m cb
    (fun z hz v hv => (raw z hz v (by linarith)).1) z v hv
  have nn := cutoff_product_jets cut zp (mul_nonneg K0 hp) m cb rawN z v hv
  have near : ∀ᶠ t : BaseInput in 𝓝 (z,v), |t.2| < A+1/4 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by change |v|<A+1/4; linarith)
  have ne : (fun t : BaseInput => P t.1 t.2) =ᶠ[𝓝 (z,v)] fun t => normal t+N t :=
    near.mono fun t ht => (c.normal_formula t.1).1 _ ht.le
  have be : (fun t : BaseInput => E t.2 t.1) =ᶠ[𝓝 (z,v)] fun t => base t+(X t,(0:ℝ)) := by
    filter_upwards [near] with t ht
    have one := (normalTaper A a1).one_of_mem_closedBall (x := t.2)
      (by simpa [normalTaper,Real.dist_eq] using ht.le)
    rw [c.fixed.cutoff,one,one_mul]
    exact Prod.ext rfl (add_zero _).symm
  have highN (q : BaseInput) : iteratedFDeriv ℝ k normal q=0 := linear_high_zero normal q (by omega)
  have highB (q : BaseInput) : iteratedFDeriv ℝ k base q=0 := linear_high_zero base q (by omega)
  have nreg : ContDiffAt ℝ (↑k) N (z,v) := nn.1.of_le (by simp)
  have xreg : ContDiffAt ℝ (↑k) X (z,v) := nx.1.of_le (by simp)
  constructor
  · rw [(be.iteratedFDeriv ℝ k).eq_of_nhds,
      fun_iteratedFDeriv_add_apply base.contDiff.contDiffAt (xreg.prodMk contDiffAt_const),
      highB,zero_add,iteratedFDeriv_prodMk xreg contDiffAt_const le_rfl,
      ContinuousMultilinearMap.opNorm_prod,iteratedFDeriv_const_of_ne (by omega : k≠0),
      Pi.zero_apply,norm_zero,max_eq_left (norm_nonneg _)]
    exact (nx.2 k km).trans (by
      have e : M≤K₀ := by dsimp [K₀]; linarith only [mul_nonneg κp (by linarith only [a1] : 0≤A+1)]
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e (show 0≤(2:ℝ)^m*Z by positivity)) hp) vp)
      ring_nf; exact le_rfl)
  · rw [(ne.iteratedFDeriv ℝ k).eq_of_nhds,
      fun_iteratedFDeriv_add_apply normal.contDiff.contDiffAt nreg,highN,zero_add]
    exact (nn.2 k km).trans_eq (by dsimp [K₀]; ring)

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

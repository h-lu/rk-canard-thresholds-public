module
public import RKPilot.GeneralTableau.AdmissionGraphChainRule
import all RKPilot.GeneralTableau.GraphTransform
import all InvariantGraphHessian

/-! Uniform higher jets on the actual invariant collar. The principal
term is absorbed by N/β^j  ≤  1-κh/2. Every other term pays h; in
particular there is no division by a bare step in the resulting bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Metric Filter Physical
open scoped ContDiff Topology BigOperators
noncomputable section

def partitionBudget (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (Fintype.card (OrderedFinpartition i):ℝ)

theorem partitionBudget_ge {j n : ℕ} (jn : j ≤ n) :
    (Fintype.card (OrderedFinpartition j):ℝ)  ≤  partitionBudget n :=
  Finset.single_le_sum (f := fun i => (Fintype.card (OrderedFinpartition i):ℝ))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))

theorem partitionBudget_nonneg (n : ℕ) : 0 ≤ partitionBudget n := by unfold partitionBudget; positivity

def baseJetBudget (n : ℕ) (C Q D : ℝ) :=
  C*D+partitionBudget n*Q*D^n

def graphForcingBudget (n : ℕ) (C Q ℓ D : ℝ) :=
  partitionBudget n*Q*D^n*(1+ℓ)+
    partitionBudget n*D*baseJetBudget n C Q D*(max 2 (baseJetBudget n C Q D))^n

theorem vertical_derivative_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : BaseInput → Y} {p : BaseInput} {M : ℝ}
    (reg : DifferentiableAt ℝ f p) (M0 : 0 ≤ M)
    (lip : ∀ u v : ℝ, ‖f (p.1,u)-f (p.1,v)‖ ≤ M*|u-v|) (v : ℝ) :
    ‖fderiv ℝ f p (0,v)‖ ≤ M*|v| := by
  have der := reg.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have n := norm_fderiv_le_of_lip' ℝ M0 (f := fun u => f (p.1,u)) (x₀ := p.2)
    (Eventually.of_forall fun u => lip u p.2)
  rw [show fderiv ℝ (fun u => f (p.1,u)) p.2 = _ from der.fderiv] at n
  exact ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ Plane ℝ)).le_of_opNorm_le n v

theorem graph_jets_compact_support {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d ν h A κ C K : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D}
    {S : Plane → ℝ} (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (fixed : invariantStripGraph E P A S) (pos : 0<κ*h) :
    HasCompactSupport S := by
  have com : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  apply HasCompactSupport.intro' com com.isClosed
  intro z hz
  have zero : χ z=0 := by
    by_contra ne
    obtain ⟨hx,hL⟩ := cut.support z ne
    exact hz ⟨abs_le.mp hx.1,hL⟩
  have fw : E (S z) z=z := by rw [c.fixed.cutoff,zero]; simp
  have eq := fixed.2.1 z
  change S (E (S z) z)=P z (S z) at eq
  rw [fw,(c.normal_formula z).1 (S z) ((fixed.1 z).trans (by linarith))] at eq
  simp only [zero,zero_mul,add_zero] at eq
  exact (mul_eq_zero.mp (by linarith only [eq] : κ*h*S z=0)).resolve_left pos.ne'

set_option maxHeartbeats 1500000 in
/-- The exact invariant graph recurrence at any order 2  ≤  j  ≤  7.
D bounds the already obtained lower jets. The forcing budget depends
only on the common chart constants, j and D; it does not depend on
the selected positive h or r. -/
theorem graph_higher_step {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d ν h A κ C ℓ K Q B : ℝ}
    {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) (fixed : invariantStripGraph E P A S)
    (reg : ContDiff ℝ 7 S) (slope : ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ)
    {j : ℕ} (hj : 2 ≤ j) (j7 : j ≤ 7)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q j)
    (hp : 0<h) (h1 : h ≤ 1) (κp : 0<κ) (cp : 0 ≤ C) (qp : 0 ≤ Q) (νb : ν∈Icc 0 1)
    (B1 : 1 ≤ B) (lower : ∀ z i, i < j → ‖iteratedFDeriv ℝ i S z‖ ≤ B) :
    ∀ y, ‖iteratedFDeriv ℝ j S y‖ ≤ 256*graphForcingBudget j C Q ℓ B/κ := by
  let T₀ := fun s : BaseInput => E s.2 s.1
  let V := fun s : BaseInput => P s.1 s.2
  let q := fun z : Plane => (z,S z)
  let k := C*h*ν
  let m := 1-κ*h
  let β := 1-k*(1+ℓ)
  let N := m+ℓ*k
  let L := partitionBudget j
  let F₀ := L*Q*B^j
  let E₀ := baseJetBudget j C Q B
  let E₁ := max 2 E₀
  let F := graphForcingBudget j C Q ℓ B
  have lp := (norm_nonneg _).trans (slope 0)
  have ν0 := νb.1
  have kp : 0 ≤ k := mul_nonneg (mul_nonneg cp hp.le) νb.1
  have m0 : 0 ≤ m := by dsimp [m]; linarith only [rates.gap_cap]
  have N0 : 0 ≤ N := add_nonneg m0 (mul_nonneg lp kp)
  have βhalf : 1/2 ≤ β := by dsimp [β,k]; linarith only [rates.small]
  have βp : 0<β := by linarith only [βhalf]
  have L0 : 0 ≤ L := partitionBudget_nonneg j
  have F00 : 0 ≤ F₀ := by dsimp [F₀]; positivity
  have E00 : 0 ≤ E₀ := by dsimp [E₀,baseJetBudget]; have := partitionBudget_nonneg j; positivity
  have E11 : 1 ≤ E₁ := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)
  have F0 : 0 ≤ F := by
    change 0 ≤ F₀*(1+ℓ)+L*B*E₀*E₁^j
    positivity
  have eq : (D : BaseInput→BaseInput) = fun s => (T₀ s,V s) := funext fun ⟨z,v⟩ => c.forward z v
  have ambient := c.smooth
  rw [eq] at ambient
  have tr : ContDiff ℝ ∞ T₀ := ambient.fst
  have vr : ContDiff ℝ ∞ V := ambient.snd
  obtain ⟨er,br,_⟩ := c.graph_regularity step.inverse (mul_nonneg kp (by linarith)) rates.small
    (show (7:ℕ∞ω)≠0 by decide) (by simp) reg
  have qreg : ContDiff ℝ 7 q := contDiff_id.prodMk reg
  have eEq : (e : Plane→Plane)=T₀ ∘ q := funext fun z => step.inverse.forward z
  have inv : S ∘ (e : Plane→Plane)=V ∘ q := funext fun z => by
    change S (e z)=P z (S z)
    rw [step.inverse.forward,fixed.2.1]
  have qder (z : Plane) (i : ℕ) (hi : 1 < i) (i7 : i ≤ 7) (v : Fin i → Plane) :
      iteratedFDeriv ℝ i q z v=(0,iteratedFDeriv ℝ i S z v) := by
    have e := iteratedFDeriv_prodMk (contDiff_id.contDiffAt : ContDiffAt ℝ 7 (id : Plane→Plane) z)
      reg.contDiffAt (by exact_mod_cast i7)
    change iteratedFDeriv ℝ i q z=(iteratedFDeriv ℝ i (id : Plane→Plane) z).prod (iteratedFDeriv ℝ i S z) at e
    rw [e,show (id : Plane→Plane)=ContinuousLinearMap.id ℝ Plane from rfl,linear_high_zero _ _ hi]
    rfl
  have qlow (z : Plane) (i : ℕ) (ip : 1 ≤ i) (hi : i < j) : ‖iteratedFDeriv ℝ i q z‖ ≤ B := by
    by_cases one : i=1
    · subst i
      rw [norm_iteratedFDeriv_one,show fderiv ℝ q z = _ from
        ((hasFDerivAt_id z).prodMk (reg.differentiable (by decide) z).hasFDerivAt).fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans B1)
      intro v
      refine norm_prod_le_iff.mpr ⟨le_mul_of_one_le_left (norm_nonneg _) B1,?_⟩
      apply ContinuousLinearMap.le_of_opNorm_le _ _
      rw [← norm_iteratedFDeriv_one]
      exact lower z 1 hi
    · apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans B1)
      intro v
      rw [qder z i (by omega) (by omega),Prod.norm_def]
      simpa only [norm_zero,max_eq_right (norm_nonneg _)] using
        (iteratedFDeriv ℝ i S z).le_of_opNorm_le (lower z i hi) v
  have vcol (z : Plane) (v : ℝ) : ‖fderiv ℝ V (q z) (0,v)‖ ≤ m*|v| :=
    vertical_derivative_bound (vr.differentiable (by simp) _) m0 (c.graphBlocks.normalHeight z) v
  have tcol (z : Plane) (v : ℝ) : ‖fderiv ℝ T₀ (q z) (0,v)‖ ≤ k*|v| :=
    vertical_derivative_bound (tr.differentiable (by simp) _) kp (c.graphBlocks.height z) v
  have tailT (z : Plane) (i : ℕ) (i2 : 2 ≤ i) (ij : i ≤ j) :
      ‖iteratedFDeriv ℝ i T₀ (q z)‖ ≤ Q*h*ν := (jets z (S z) (fixed.1 z) i i2 ij).1
  have tailV (z : Plane) (i : ℕ) (i2 : 2 ≤ i) (ij : i ≤ j) :
      ‖iteratedFDeriv ℝ i V (q z)‖ ≤ Q*h := (jets z (S z) (fixed.1 z) i i2 ij).2
  have tTail (z : Plane) (i : ℕ) (i2 : 2 ≤ i) (ij : i ≤ j) :
      ‖iteratedFDeriv ℝ i (e : Plane→Plane) z -
        (fderiv ℝ T₀ (q z)).compContinuousMultilinearMap (iteratedFDeriv ℝ i q z)‖ ≤ F₀*h*ν := by
    rw [eEq]
    have est := composition_tail (by omega : 1 < i) (qreg.contDiffAt.of_le (by exact_mod_cast (show i ≤ 7 by omega)))
      (tr.contDiffAt.of_le (by simp)) (mul_nonneg (mul_nonneg qp hp.le) νb.1) B1
      (fun k k2 ki => tailT z k k2 (ki.trans ij)) (fun k kp ki => qlow z k kp (ki.trans_le ij))
    exact est.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_right (partitionBudget_ge ij) (mul_nonneg (mul_nonneg qp hp.le) νb.1))
      (pow_le_pow_right₀ B1 ij) (by positivity) (by positivity)).trans_eq (by dsimp [F₀,L]; ring))
  have vTail (z : Plane) :
      ‖iteratedFDeriv ℝ j (V ∘ q) z -
        (fderiv ℝ V (q z)).compContinuousMultilinearMap (iteratedFDeriv ℝ j q z)‖ ≤ F₀*h := by
    have est := composition_tail (by omega : 1 < j) (qreg.contDiffAt.of_le (by exact_mod_cast j7))
      (vr.contDiffAt.of_le (by simp)) (mul_nonneg qp hp.le) B1 (tailV z) (qlow z)
    exact est.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (partitionBudget_ge (le_refl j)) (mul_nonneg qp hp.le)) (pow_nonneg (zero_le_one.trans B1) _)).trans_eq
      (by dsimp [F₀,L]; ring))
  have baseHigh (z : Plane) (i : ℕ) (i2 : 2 ≤ i) (ij : i < j) :
      ‖iteratedFDeriv ℝ i (e : Plane→Plane) z‖ ≤ E₀*h*ν := by
    have principal : ‖(fderiv ℝ T₀ (q z)).compContinuousMultilinearMap (iteratedFDeriv ℝ i q z)‖ ≤ k*B := by
      apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
      intro v
      change ‖fderiv ℝ T₀ (q z) (iteratedFDeriv ℝ i q z v)‖ ≤ _
      rw [qder z i (by omega) (by omega)]
      exact (tcol z _).trans ((mul_le_mul_of_nonneg_left
        ((iteratedFDeriv ℝ i S z).le_of_opNorm_le (lower z i ij) v) kp).trans_eq (by ring))
    have b := norm_le_norm_sub_add (iteratedFDeriv ℝ i (e : Plane→Plane) z)
      ((fderiv ℝ T₀ (q z)).compContinuousMultilinearMap (iteratedFDeriv ℝ i q z))
    exact (b.trans (add_le_add (tTail z i i2 ij.le) principal)).trans_eq (by dsimp [E₀,k,baseJetBudget,F₀,L]; ring)
  have baseFirst (z : Plane) : ‖fderiv ℝ (e : Plane→Plane) z‖ ≤ 2 := by
    have sec (t : Plane) := step.inverse.increment t z
    have psmall := rates.small
    apply norm_fderiv_le_of_lip' ℝ (by norm_num)
    apply Eventually.of_forall
    intro t
    have r := norm_le_norm_sub_add (e t-e z) (t-z)
    have inc : ‖(e t-e z)-(t-z)‖ ≤ k*(1+ℓ)*‖t-z‖ := by
      rw [show e t-e z-(t-z) = (e t-t)-(e z-z) by abel]
      exact sec t
    exact (r.trans (add_le_add inc le_rfl)).trans (by
      have b := mul_le_mul_of_nonneg_right psmall (norm_nonneg (t-z))
      linarith only [b,norm_nonneg (t-z)])
  have baseLow (z : Plane) (i : ℕ) (ip : 1 ≤ i) (ij : i < j) :
      ‖iteratedFDeriv ℝ i (e : Plane→Plane) z‖ ≤ E₁ := by
    by_cases one : i=1
    · rw [one,norm_iteratedFDeriv_one]
      exact (baseFirst z).trans (le_max_left ..)
    · exact (baseHigh z i (by omega) ij).trans
        (((mul_le_of_le_one_right (mul_nonneg E00 hp.le) νb.2).trans
          (mul_le_of_le_one_right E00 h1)).trans (le_max_right ..))
  have middle (z : Plane) :
      ‖iteratedFDeriv ℝ j (S ∘ (e : Plane→Plane)) z -
        (fderiv ℝ S (e z)).compContinuousMultilinearMap (iteratedFDeriv ℝ j (e : Plane→Plane) z) -
        (iteratedFDeriv ℝ j S (e z)).compContinuousLinearMap (fun _ => fderiv ℝ (e : Plane→Plane) z)‖ ≤ 
        L*B*E₀*E₁^j*h := by
    have est := composition_middle (by omega : 1 < j) (er.contDiffAt.of_le (by exact_mod_cast j7))
      (reg.contDiffAt.of_le (by exact_mod_cast j7)) (zero_le_one.trans B1) E11
      (mul_nonneg (mul_nonneg E00 hp.le) νb.1) (fun i _ hi => lower (e z) i hi) (baseLow z) (baseHigh z)
    have e0 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (partitionBudget_ge (le_refl j)) (zero_le_one.trans B1))
      (mul_nonneg E00 hp.le)) (pow_nonneg (zero_le_one.trans E11) j))
    refine est.trans ?_
    calc
      _ = ((Fintype.card (OrderedFinpartition j):ℝ)*B*(E₀*h)*E₁^j)*ν := by ring
      _ ≤ (L*B*(E₀*h)*E₁^j)*ν := mul_le_mul_of_nonneg_right e0 νb.1
      _ ≤ L*B*(E₀*h)*E₁^j := mul_le_of_le_one_right (by positivity) νb.2
      _ = L*B*E₀*E₁^j*h := by ring
  let SSet := Set.range (fun z => ‖iteratedFDeriv ℝ j S z‖)
  let M := sSup SSet
  have cs := graph_jets_compact_support c cut fixed (mul_pos κp hp)
  obtain ⟨M₀,bM₀⟩ := (reg.of_le (show (↑j : ℕ∞ω) ≤ 7 by exact_mod_cast j7)).continuous_iteratedFDeriv'.bounded_above_of_compact_support (cs.iteratedFDeriv j)
  have bounded : BddAbove SSet := ⟨M₀,fun _ ⟨z,hz⟩ => hz ▸ bM₀ z⟩
  have cap (z : Plane) : ‖iteratedFDeriv ℝ j S z‖ ≤ M := le_csSup bounded (Set.mem_range_self z)
  have Mp := (norm_nonneg _).trans (cap 0)
  have source (z : Plane) (v : Fin j → Plane) :
      |iteratedFDeriv ℝ j S (e z) (fun i => fderiv ℝ (e : Plane→Plane) z (v i))|  ≤ 
        (N*M+F*h)*∏ i, ‖v i‖ := by
    let a := iteratedFDeriv ℝ j S z v
    let qj := iteratedFDeriv ℝ j q z
    let d := fderiv ℝ S (e z)
    let x := iteratedFDeriv ℝ j (e : Plane→Plane) z
    let vj := iteratedFDeriv ℝ j (V ∘ q) z
    let u := iteratedFDeriv ℝ j S (e z) (fun i => fderiv ℝ (e : Plane→Plane) z (v i))
    let Rt := (x-(fderiv ℝ T₀ (q z)).compContinuousMultilinearMap qj)
    let Rv := (vj-(fderiv ℝ V (q z)).compContinuousMultilinearMap qj)
    let Rs := (iteratedFDeriv ℝ j (S ∘ (e : Plane→Plane)) z -
        d.compContinuousMultilinearMap x -
        (iteratedFDeriv ℝ j S (e z)).compContinuousLinearMap (fun _ => fderiv ℝ (e : Plane→Plane) z))
    have ee : u=fderiv ℝ V (q z) (0,a)-d (fderiv ℝ T₀ (q z) (0,a))+
        Rv v-d (Rt v)-Rs v := by
      unfold u Rv Rt Rs
      rw [inv]
      simp only [sub_apply]
      change _ = _ + (vj v-fderiv ℝ V (q z) (qj v))-
        d (x v-fderiv ℝ T₀ (q z) (qj v))-(vj v-d (x v)-u)
      rw [show qj v=(0,a) from qder z j (by omega) j7 v,map_sub]
      abel
    let p := ∏ i, ‖v i‖
    have p0 : 0 ≤ p := by dsimp [p]; positivity
    have av : |a| ≤ M*p := (iteratedFDeriv ℝ j S z).le_of_opNorm_le (cap z) v
    have lead : |fderiv ℝ V (q z) (0,a)-d (fderiv ℝ T₀ (q z) (0,a))| ≤ N*(M*p) := by
      have dv := (d.le_of_opNorm_le (slope (e z)) _).trans (mul_le_mul_of_nonneg_left (tcol z a) lp)
      exact ((abs_sub ..).trans (add_le_add (vcol z a) dv)).trans
        ((show m*|a|+ℓ*(k*|a|)=N*|a| by dsimp [N]; ring).le.trans (mul_le_mul_of_nonneg_left av N0))
    have rt := Rt.le_of_opNorm_le (tTail z j hj le_rfl) v
    have rv := Rv.le_of_opNorm_le (vTail z) v
    have rs := Rs.le_of_opNorm_le (middle z) v
    have drt := (d.le_of_opNorm_le (slope (e z)) (Rt v)).trans (mul_le_mul_of_nonneg_left rt lp)
    have ret : |u| ≤ N*(M*p)+F₀*h*p+ℓ*(F₀*h*ν*p)+(L*B*E₀*E₁^j*h)*p := by
      rw [ee]
      exact ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add lead rv)) drt)) rs))
    have e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg F00 hp.le) νb.2) (mul_nonneg lp p0)
    change |u| ≤ _
    dsimp only [F,graphForcingBudget]
    change |u| ≤ (N*M+(F₀*(1+ℓ)+L*B*E₀*E₁^j)*h)*p
    nlinarith only [ret,e]
  have pre (y : Plane) : ‖fderiv ℝ (e.symm : Plane→Plane) y‖ ≤ β⁻¹ :=
    norm_fderiv_le_of_lip' ℝ (inv_nonneg.mpr βp.le) (Eventually.of_forall fun t => by
      rw [← div_eq_inv_mul]; apply (le_div_iff₀ βp).mpr
      rw [mul_comm _ β]; exact step.inverse.lower t y)
  have sup : M ≤ (N*M+F*h)*(β⁻¹)^j := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y,rfl⟩
    have p0 : 0 ≤ N*M+F*h := by positivity
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    let z := e.symm y
    let a := fderiv ℝ (e.symm : Plane→Plane) y
    have eq : (fun t : Plane => e (e.symm t))=id := funext e.apply_symm_apply
    have di := (er.differentiable (by decide) z).hasFDerivAt.comp y (br.differentiable (by decide) y).hasFDerivAt
    have inv (t : Plane) : fderiv ℝ (e : Plane→Plane) z (a t)=t :=
      congrArg (fun A : Plane→L[ℝ] Plane => A t) (di.unique ((hasFDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall (congrFun eq))))
    have est := source z (fun i => a (v i))
    simp only [inv,show e z=y from e.apply_symm_apply _] at est
    have prod : ∏ i, ‖a (v i)‖ ≤ (β⁻¹)^j*∏ i, ‖v i‖ := by
      calc
        _  ≤  ∏ i : Fin j, β⁻¹*‖v i‖ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => a.le_of_opNorm_le (pre y) _)
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    exact est.trans ((mul_le_mul_of_nonneg_left prod p0).trans_eq (by ring))
  have bi : β⁻¹ ≤ 2 := by rw [inv_le_comm₀ βp (by norm_num : (0:ℝ)<2)]; simpa using βhalf
  have bi0 : 0 ≤ β⁻¹ := inv_nonneg.mpr βp.le
  have bpow : (β⁻¹)^j ≤ 128 :=
    (pow_le_pow_left₀ bi0 bi j).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) j7).trans_eq (by norm_num))
  have gap : N/β^j ≤ 1-κ*h/2 := rates.powers j j7
  rw [show (N*M+F*h)*(β⁻¹)^j=(N/β^j)*M+F*h*(β⁻¹)^j by rw [div_eq_mul_inv,inv_pow]; ring] at sup
  have close : κ*h/2*M ≤ 128*(F*h) := by
    linarith only [sup,mul_le_mul_of_nonneg_right gap Mp,mul_le_mul_of_nonneg_left bpow (mul_nonneg F0 hp.le)]
  intro y
  apply (cap y).trans
  apply (le_div_iff₀ κp).mpr
  apply le_of_mul_le_mul_left (a := h) _ hp
  linarith only [close]


def graphJetBudget (A ℓ C Q κ : ℝ) : ℕ → ℝ
  | 0 => max 1 (max A ℓ)
  | j+1 => max (graphJetBudget A ℓ C Q κ j)
      (256*graphForcingBudget (j+1) C Q ℓ (graphJetBudget A ℓ C Q κ j)/κ)

theorem graphJetBudget_mono {A ℓ C Q κ : ℝ} : Monotone (graphJetBudget A ℓ C Q κ) :=
  monotone_nat_of_le_succ fun _ => le_max_left ..

theorem graphJetBudget_one (A ℓ C Q κ : ℝ) (j : ℕ) : 1 ≤ graphJetBudget A ℓ C Q κ j :=
  (le_max_left .. : 1 ≤ max 1 (max A ℓ)).trans (graphJetBudget_mono (Nat.zero_le j))

/-- Complete the finite derivative induction, with the step-independent
budget chosen before the radius, step and invariant graph. -/
theorem graph_all_jets {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d ν h A κ C ℓ K Q : ℝ}
    {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) (fixed : invariantStripGraph E P A S)
    (reg : ContDiff ℝ 7 S) (slope : ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 7)
    (hp : 0 < h) (h1 : h ≤ 1) (κp : 0 < κ) (cp : 0 ≤ C) (qp : 0 ≤ Q) (νb : ν∈Icc 0 1) :
    ∀ z k, k ≤ 7 → ‖iteratedFDeriv ℝ k S z‖ ≤ graphJetBudget A ℓ C Q κ 7 := by
  have bound (j : ℕ) (j7 : j ≤ 7) :
      ∀ z k, k ≤ j → ‖iteratedFDeriv ℝ k S z‖ ≤ graphJetBudget A ℓ C Q κ j := by
    induction j with
    | zero =>
      intro z k hk
      have e : k=0 := by omega
      rw [e,norm_iteratedFDeriv_zero]
      exact (fixed.1 z).trans ((le_max_left A ℓ).trans (le_max_right ..))
    | succ j ih =>
      intro z k hk
      by_cases old : k ≤ j
      · exact (ih (by omega) z k old).trans (le_max_left ..)
      have e : k=j+1 := by omega
      subst k
      by_cases z0 : j=0
      · subst j
        rw [zero_add,norm_iteratedFDeriv_one]
        exact (slope z).trans ((le_max_right A ℓ).trans ((le_max_right 1 (max A ℓ)).trans (le_max_left ..)))
      · have new := graph_higher_step c cut rates step fixed reg slope (j := j+1) (by omega) j7
          (fun z v hv k k2 kj => jets z v hv k k2 (kj.trans j7)) hp h1 κp cp qp νb
          (graphJetBudget_one A ℓ C Q κ j) (fun z k hk => ih (by omega) z k (by omega)) z
        exact new.trans (le_max_right ..)
  exact bound 7 le_rfl

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

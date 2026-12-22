module
public import RKPilot.GeneralTableau.ReferenceCriticalJets
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Finite-order jet estimates used in the construction of admitted RK
graphs. In the nonlinear composition estimate we separate the *single*
highest inner derivative from all lower-jet terms. This is needed both
for an implicit stage solve and for invariant graph transport: estimating
the entire composition by a factorial majorant would destroy the
normal contraction when h tends to zero. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter
open scoped ContDiff Topology BigOperators
noncomputable section

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem partSize_lt_of_length {n : ℕ} (c : OrderedFinpartition n)
    (hc : 1 < c.length) (i : Fin c.length) : c.partSize i < n := by
  classical
  have total : ∑ j, c.partSize j = n := by
    simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma
  have : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have s : {i,j} ⊆ (Finset.univ : Finset (Fin c.length)) := Finset.subset_univ _
  have b := Finset.sum_le_sum_of_subset_of_nonneg (f := c.partSize) s (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hj.symm,total] at b
  have p := c.partSize_pos j
  omega

theorem linear_high_zero (L : E →L[ℝ] Y) (x : E) {n : ℕ} (hn : 1 < n) :
    iteratedFDeriv ℝ n L x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
    iteratedFDeriv_const_of_ne (show k ≠ 0 by omega),Pi.zero_apply,norm_zero]

/-- Strong form of the higher chain rule estimate. The leading derivative
is kept exactly, without multiplying its operator norm by a combinatorial
constant. The other terms only involve lower inner derivatives. -/
theorem composition_tail {f : E → F} {g : F → Y} {x : E} {n : ℕ} {A D : ℝ}
    (hn : 1 < n) (hf : ContDiffAt ℝ (↑n) f x) (hg : ContDiffAt ℝ (↑n) g (f x))
    (a0 : 0 ≤ A) (d1 : 1 ≤ D)
    (outer : ∀ i, 2 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ A)
    (inner : ∀ i, 1 ≤ i → i < n → ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x -
      (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)‖ ≤
      (Fintype.card (OrderedFinpartition n) : ℝ)*A*D^n := by
  let L := fderiv ℝ g (f x)
  let R := g - (L : F → Y)
  have hr : ContDiffAt ℝ (↑n) R (f x) := hg.sub L.contDiff.contDiffAt
  have eq : iteratedFDeriv ℝ n (R ∘ f) x =
      iteratedFDeriv ℝ n (g ∘ f) x -
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) := by
    change iteratedFDeriv ℝ n ((g ∘ f) - (L ∘ f)) x = _
    rw [iteratedFDeriv_sub_apply (hg.comp x hf) (L.contDiff.contDiffAt.comp x hf),
      L.iteratedFDeriv_comp_left hf le_rfl]
  have r1 : iteratedFDeriv ℝ 1 R (f x) = 0 := by
    have der := (hg.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))).hasFDerivAt.sub L.hasFDerivAt
    have e : fderiv ℝ R (f x) = 0 := by
      change fderiv ℝ (g - (L : F → Y)) (f x) = 0
      rw [der.fderiv]
      exact sub_self _
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_one,e,norm_zero]
  have rhi (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ n) :
      ‖iteratedFDeriv ℝ i R (f x)‖ ≤ A := by
    change ‖iteratedFDeriv ℝ i (g - (L : F → Y)) (f x)‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast hi')) L.contDiff.contDiffAt,
      linear_high_zero L _ (by omega),sub_zero]
    exact outer i hi hi'
  rw [← eq,iteratedFDeriv_comp hr hf le_rfl,FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  have term (c : OrderedFinpartition n) :
      ‖(ftaylorSeries ℝ R (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c‖ ≤ A*D^n := by
    have lpos := c.length_pos (by omega : 0 < n)
    have lcap := c.length_le
    by_cases lone : c.length = 1
    · have z : ftaylorSeries ℝ R (f x) c.length = 0 := by
        rw [lone]; exact r1
      have b := c.norm_compAlongOrderedFinpartition_le (ftaylorSeries ℝ R (f x) c.length)
        (fun j => ftaylorSeries ℝ f x (c.partSize j))
      change ‖c.compAlongOrderedFinpartition (ftaylorSeries ℝ R (f x) c.length)
        (fun j => ftaylorSeries ℝ f x (c.partSize j))‖ ≤ _
      rw [z]; rw [z,norm_zero,zero_mul] at b
      exact b.trans (mul_nonneg a0 (pow_nonneg (zero_le_one.trans d1) _))
    · have lt : 1 < c.length := by omega
      have p : ∏ j : Fin c.length, ‖ftaylorSeries ℝ f x (c.partSize j)‖ ≤ D^c.length := by
        calc
          _ ≤ ∏ _j : Fin c.length, D :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun j _ => inner _ (c.partSize_pos j) (partSize_lt_of_length c lt j))
          _ = _ := by simp
      have b := c.norm_compAlongOrderedFinpartition_le (ftaylorSeries ℝ R (f x) c.length)
        (fun j => ftaylorSeries ℝ f x (c.partSize j))
      exact b.trans (mul_le_mul (rhi _ (by omega) lcap)
        (p.trans (pow_le_pow_right₀ d1 lcap)) (by positivity) a0)
  calc
    _ ≤ ∑ _c : OrderedFinpartition n, A*D^n := Finset.sum_le_sum fun c _ => term c
    _ = _ := by simp [mul_assoc]


/-- An implicit derivative budget, independent even of the dimension of
the normal space (in the application it is the product of all RK stages). -/
def implicitBudget (D : ℝ) : ℕ → ℝ
  | 0 => D
  | n+1 => max (implicitBudget D n)
      (2*(D+(Fintype.card (OrderedFinpartition (n+1)) : ℝ)*D*(implicitBudget D n)^(n+1)))

theorem implicitBudget_one {D : ℝ} (d1 : 1 ≤ D) (n : ℕ) :
    1 ≤ implicitBudget D n := by
  induction n with
  | zero => exact d1
  | succ n ih => exact ih.trans (le_max_left ..)

theorem implicitBudget_mono {D : ℝ} : Monotone (implicitBudget D) :=
  monotone_nat_of_le_succ fun _ => le_max_left ..

/-- Quantitative local implicit-graph differentiation by induction. The
vertical derivative of the update is at most one half. Unlike iterating
a bound on the *whole* derivative, the principal term is absorbed with
exactly this factor at every order. No smooth dependence on method
labels or on the selected graph outside a germ is assumed. -/
theorem implicit_jet_bound {g : E × F → F} {s : E → F} {x : E} {D : ℝ}
    (d1 : 1 ≤ D) (n : ℕ)
    (regular : ContDiffAt ℝ ω s x) (value : ‖s x‖ ≤ D)
    (ambient : ReferenceJets.JetBound (𝕜 := ℝ) n D g (x,s x))
    (fixed : s =ᶠ[𝓝 x] fun t => g (t,s t))
    (normal : ∀ v : F, ‖fderiv ℝ g (x,s x) (0,v)‖ ≤ (1/2:ℝ)*‖v‖) :
    ReferenceJets.JetBound (𝕜 := ℝ) n (implicitBudget D n) s x := by
  induction n with
  | zero =>
    refine ⟨regular,fun k hk => ?_⟩
    have e : k=0 := by omega
    rw [e,norm_iteratedFDeriv_zero,implicitBudget]
    exact value
  | succ n ih =>
    let A := implicitBudget D n
    have a1 : 1 ≤ A := implicitBudget_one d1 _
    have old := ih (ambient.mono (by omega) le_rfl)
    refine ⟨regular,fun k hk => ?_⟩
    by_cases small : k ≤ n
    · exact (old.bound k small).trans (le_max_left ..)
    have kn : k=n+1 := by omega
    subst k
    let q := fun t : E => (t,s t)
    let L := fderiv ℝ g (x,s x)
    have qr : ContDiffAt ℝ ω q x := contDiffAt_id.prodMk regular
    have prod_der (m : ℕ) : iteratedFDeriv ℝ m q x =
        (iteratedFDeriv ℝ m (id : E → E) x).prod (iteratedFDeriv ℝ m s x) :=
      iteratedFDeriv_prodMk contDiffAt_id regular (by simp)
    have eq : iteratedFDeriv ℝ (n+1) s x = iteratedFDeriv ℝ (n+1) (g ∘ q) x :=
      (fixed.iteratedFDeriv ℝ (n+1)).eq_of_nhds
    have Lnorm : ‖L‖ ≤ D := by
      rw [← norm_iteratedFDeriv_one]
      exact ambient.bound 1 (by omega)
    have tder (m : ℕ) (hm : 1 < m) :
        iteratedFDeriv ℝ m q x = (iteratedFDeriv ℝ m (fun _ : E => (0:E)) x).prod (iteratedFDeriv ℝ m s x) := by
      rw [prod_der,
        iteratedFDeriv_const_of_ne (by omega : m ≠ 0),Pi.zero_apply]
      have e : (id : E → E) = (ContinuousLinearMap.id ℝ E : E → E) := rfl
      rw [e,linear_high_zero _ _ hm]
    have qlower (m : ℕ) (mp : 1 ≤ m) (ml : m < n+1) :
        ‖iteratedFDeriv ℝ m q x‖ ≤ A := by
      by_cases m1 : m=1
      · subst m
        rw [norm_iteratedFDeriv_one]
        have dh := (hasFDerivAt_id x).prodMk (regular.differentiableAt (by simp)).hasFDerivAt
        rw [show fderiv ℝ q x = _ from dh.fderiv]
        apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans a1)
        intro v
        apply norm_prod_le_iff.mpr
        refine ⟨?_,?_⟩
        · change ‖v‖ ≤ A*‖v‖
          exact le_mul_of_one_le_left (norm_nonneg _) a1
        · apply ContinuousLinearMap.le_of_opNorm_le _ _
          rw [← norm_iteratedFDeriv_one]
          exact old.bound 1 (by omega)
      · rw [tder m (by omega),ContinuousMultilinearMap.opNorm_prod,
          iteratedFDeriv_const_of_ne (by omega : m ≠ 0),Pi.zero_apply,norm_zero]
        exact max_le (zero_le_one.trans a1) (old.bound m (by omega))
    let M := ‖iteratedFDeriv ℝ (n+1) s x‖
    have M0 : 0 ≤ M := norm_nonneg _
    have principal : ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ (n+1) q x)‖ ≤
        D+M/2 := by
      apply ContinuousMultilinearMap.opNorm_le_bound (by linarith)
      intro v
      change ‖L (iteratedFDeriv ℝ (n+1) q x v)‖ ≤ _
      have fstb : ‖(iteratedFDeriv ℝ (n+1) q x v).1‖ ≤ ∏ i, ‖v i‖ := by
        rw [prod_der]
        change ‖iteratedFDeriv ℝ (n+1) (id : E → E) x v‖ ≤ _
        apply (ContinuousMultilinearMap.le_opNorm _ _).trans
        apply mul_le_of_le_one_left (by positivity)
        by_cases z : n=0
        · subst n
          rw [zero_add,norm_iteratedFDeriv_one,(hasFDerivAt_id x).fderiv]
          exact ContinuousLinearMap.norm_id_le
        · have e : (id : E → E) = (ContinuousLinearMap.id ℝ E : E → E) := rfl
          rw [e,linear_high_zero _ _ (by omega),norm_zero]
          norm_num
      have sndb : ‖(iteratedFDeriv ℝ (n+1) q x v).2‖ ≤ M*∏ i, ‖v i‖ := by
        rw [prod_der]
        exact ContinuousMultilinearMap.le_opNorm _ _
      let b := iteratedFDeriv ℝ (n+1) q x v
      have split : b = (b.1,0)+(0,b.2) := by ext <;> simp
      calc
        ‖L b‖ = ‖L ((b.1,0)+(0,b.2))‖ := congrArg (fun t => ‖L t‖) split
        _ ≤ ‖L (b.1,0)‖+‖L (0,b.2)‖ := by rw [map_add]; exact norm_add_le ..
        _ ≤ D*(∏ i, ‖v i‖)+(1/2)*(M*∏ i, ‖v i‖) :=
          add_le_add ((L.le_of_opNorm_le Lnorm _).trans (by
            simpa [Prod.norm_def] using mul_le_mul_of_nonneg_left fstb (zero_le_one.trans d1)))
            ((normal b.2).trans (mul_le_mul_of_nonneg_left sndb (by norm_num)))
        _ = _ := by ring
    have tail : ‖iteratedFDeriv ℝ (n+1) (g ∘ q) x -
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ (n+1) q x)‖ ≤
        (Fintype.card (OrderedFinpartition (n+1)) : ℝ)*D*A^(n+1) := by
      by_cases z : n=0
      · subst n
        have df := (ambient.regular.differentiableAt (by simp)).hasFDerivAt.comp x
          (qr.differentiableAt (by simp)).hasFDerivAt
        have e : iteratedFDeriv ℝ 1 (g ∘ q) x =
            L.compContinuousMultilinearMap (iteratedFDeriv ℝ 1 q x) := by
          ext v
          change iteratedFDeriv ℝ 1 (g ∘ q) x v = L (iteratedFDeriv ℝ 1 q x v)
          simp only [iteratedFDeriv_one_apply]
          exact congrArg (fun p : E →L[ℝ] F => p (v 0)) df.fderiv
        rw [zero_add,e,sub_self,norm_zero]
        positivity
      · exact composition_tail (by omega) (qr.of_le (by simp)) (ambient.regular.of_le (by simp))
          (zero_le_one.trans d1) a1 (fun i _ hi => ambient.bound i hi) qlower
    have bound : M ≤ D+M/2+(Fintype.card (OrderedFinpartition (n+1)) : ℝ)*D*A^(n+1) := by
      -- Use the exact equation only on the left, not on the absorbed term.
      have e := norm_le_norm_sub_add (iteratedFDeriv ℝ (n+1) (g ∘ q) x)
        (L.compContinuousMultilinearMap (iteratedFDeriv ℝ (n+1) q x))
      have mm : M = ‖iteratedFDeriv ℝ (n+1) (g ∘ q) x‖ := congrArg norm eq
      linarith only [e,principal,tail,mm]
    exact (show M ≤ 2*(D+(Fintype.card (OrderedFinpartition (n+1)) : ℝ)*D*A^(n+1)) by
      linarith only [bound]).trans (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

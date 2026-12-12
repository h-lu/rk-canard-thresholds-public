module
public import RKPilot.GeneralTableau.AdmissionGraphRegular

/-! The chain rule with both principal terms separated. For the
base reparametrization of a graph image, every remaining partition
contains a higher derivative of the base increment. This supplies
the factor h in the recursion of Lemma S2.2. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem partSize_sum {n : ℕ} (c : OrderedFinpartition n) : ∑ i, c.partSize i=n := by
  simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma

theorem partSize_one_of_length {n : ℕ} (c : OrderedFinpartition n) (h : c.length=n) :
    ∀ i, c.partSize i=1 := by
  classical
  intro i
  have e := partSize_sum c
  have b := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin c.length)).erase i)
    (f := fun _ => (1:ℕ)) (g := c.partSize) (fun j _ => c.partSize_pos j)
  have csum := Finset.sum_erase_add (s := Finset.univ) c.partSize (Finset.mem_univ i)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at b
  have su : (∑ j ∈ Finset.univ.erase i, c.partSize j)+c.partSize i=n := csum.trans e
  have l := c.length_pos (by have := i.isLt; omega : 0<n)
  have ip := c.partSize_pos i
  change c.length-1 ≤ (∑ j ∈ Finset.univ.erase i, c.partSize j) at b
  omega

theorem exists_higher_part {n : ℕ} (c : OrderedFinpartition n) (h : c.length<n) :
    ∃ i, 2≤c.partSize i := by
  by_contra! e
  have ones : ∀ i, c.partSize i=1 := fun i => by have hi := e i; have hp := c.partSize_pos i; omega
  have b := partSize_sum c
  simp [ones] at b
  omega

theorem affine_jet {g : F → Y} (L : E →L[ℝ] F) (a : F) (x : E) (k : ℕ)
    (reg : ContDiffAt ℝ (↑k) g (a+L x)) :
    iteratedFDeriv ℝ k (fun t => g (a+L t)) x =
      (iteratedFDeriv ℝ k g (a+L x)).compContinuousLinearMap (fun _ => L) := by
  let G := fun t : F => g (a+t)
  have gp : ContDiffAt ℝ (↑k) G (L x) := reg.comp _ (by fun_prop)
  let O := {t | ContDiffAt ℝ (↑k) G t}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun t ht => ht.eventually (by simp)
  have regO : ContDiffOn ℝ (↑k) G O := fun t ht => ht.contDiffWithinAt
  have pre := op.preimage L.continuous
  have eq := L.iteratedFDerivWithin_comp_right regO op.uniqueDiffOn pre.uniqueDiffOn gp
    (show (↑k : ℕ∞ω)≤↑k from le_rfl)
  rw [iteratedFDerivWithin_of_isOpen _ pre (show x∈L ⁻¹' O from gp),
    iteratedFDerivWithin_of_isOpen _ op (show L x∈O from gp)] at eq
  change iteratedFDeriv ℝ k (G ∘ L) x =
    (iteratedFDeriv ℝ k G (L x)).compContinuousLinearMap (fun _ => L) at eq
  unfold G at eq
  rw [iteratedFDeriv_comp_add_left] at eq
  exact eq

/-- Faà di Bruno's exact first/last principal terms, with the
remaining norm paying one factor from a derivative of f of order
at least two. The bound on that derivative is allowed to be small. -/
theorem composition_middle {f : E → F} {g : F → Y} {x : E} {n : ℕ} {A D C : ℝ}
    (hn : 1<n) (hf : ContDiffAt ℝ (↑n) f x) (hg : ContDiffAt ℝ (↑n) g (f x))
    (A0 : 0≤A) (D1 : 1≤D) (C0 : 0≤C)
    (outer : ∀ k, 2≤k → k<n → ‖iteratedFDeriv ℝ k g (f x)‖≤A)
    (inner : ∀ k, 1≤k → k<n → ‖iteratedFDeriv ℝ k f x‖≤D)
    (small : ∀ k, 2≤k → k<n → ‖iteratedFDeriv ℝ k f x‖≤C) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x -
      (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) -
      (iteratedFDeriv ℝ n g (f x)).compContinuousLinearMap (fun _ => fderiv ℝ f x)‖≤
        (Fintype.card (OrderedFinpartition n):ℝ)*A*C*D^n := by
  classical
  let L := fderiv ℝ g (f x)
  let U := g - (L : F → Y)
  let P := fderiv ℝ f x
  let a := f x-P x
  let af := fun t => a+P t
  have afx : af x=f x := by simp [af,a]
  have Ureg : ContDiffAt ℝ (↑n) U (f x) := hg.sub L.contDiff.contDiffAt
  have areg : ContDiff ℝ (↑n) af := contDiff_const.add P.contDiff
  have Uone : iteratedFDeriv ℝ 1 U (f x)=0 := by
    have d := (hg.differentiableAt (by exact_mod_cast (show n≠0 by omega))).hasFDerivAt.sub L.hasFDerivAt
    have eq : fderiv ℝ U (f x)=0 := by change fderiv ℝ (g-(L:F→Y)) (f x)=0; rw [d.fderiv]; exact sub_self _
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_one,eq,norm_zero]
  have Uhigher (k : ℕ) (k2 : 2≤k) (kn : k≤n) :
      iteratedFDeriv ℝ k U (f x)=iteratedFDeriv ℝ k g (f x) := by
    change iteratedFDeriv ℝ k (g-(L:F→Y)) (f x)=_
    rw [iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast kn)) L.contDiff.contDiffAt,
      linear_high_zero _ _ (by omega),sub_zero]
  have aone : iteratedFDeriv ℝ 1 af x=iteratedFDeriv ℝ 1 f x := by
    have hd : fderiv ℝ af x=P := (P.hasFDerivAt.const_add a).fderiv
    ext v; rw [iteratedFDeriv_one_apply,iteratedFDeriv_one_apply,hd]
  have ahigh (k : ℕ) (hk : 1<k) : iteratedFDeriv ℝ k af x=0 := by
    rw [fun_iteratedFDeriv_add_apply contDiffAt_const P.contDiff.contDiffAt,
      iteratedFDeriv_const_of_ne (by omega : k≠0),Pi.zero_apply,zero_add,linear_high_zero _ _ hk]
  have eq1 : iteratedFDeriv ℝ n (U ∘ f) x =
      iteratedFDeriv ℝ n (g ∘ f) x-L.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) := by
    change iteratedFDeriv ℝ n ((g ∘ f)-(L ∘ f)) x=_
    rw [iteratedFDeriv_sub_apply (hg.comp x hf) (L.contDiff.contDiffAt.comp x hf),
      L.iteratedFDeriv_comp_left hf le_rfl]
  have eq2 : iteratedFDeriv ℝ n (U ∘ af) x =
      (iteratedFDeriv ℝ n g (f x)).compContinuousLinearMap (fun _ => P) := by
    have ex : a+P x=f x := afx
    have e := affine_jet P a x n (ex.symm ▸ Ureg)
    change iteratedFDeriv ℝ n (U ∘ af) x=
      (iteratedFDeriv ℝ n U (a+P x)).compContinuousLinearMap (fun _ => P) at e
    rw [show a+P x=f x from afx,Uhigher n (by omega) le_rfl] at e
    exact e
  rw [← eq1,← eq2,iteratedFDeriv_comp Ureg hf le_rfl,
    iteratedFDeriv_comp (afx.symm ▸ Ureg) areg.contDiffAt le_rfl,afx,
    FormalMultilinearSeries.taylorComp,FormalMultilinearSeries.taylorComp,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have term (c : OrderedFinpartition n) :
      ‖(ftaylorSeries ℝ U (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c-
        (ftaylorSeries ℝ U (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ af x) c‖
        ≤A*C*D^n := by
    let q := ftaylorSeries ℝ U (f x)
    let p := ftaylorSeries ℝ f x
    let s := ftaylorSeries ℝ af x
    have cp := c.length_pos (by omega : 0<n)
    have cn := c.length_le
    by_cases c1 : c.length=1
    · have eq : q c.length=0 := by rw [c1]; exact Uone
      change ‖c.compAlongOrderedFinpartition (q c.length) (fun i => p (c.partSize i))-
        c.compAlongOrderedFinpartition (q c.length) (fun i => s (c.partSize i))‖≤_
      rw [eq]
      have zero {d : (i : Fin c.length) → E [×c.partSize i]→L[ℝ] F} :
          c.compAlongOrderedFinpartition (0:F [×c.length]→L[ℝ] Y) d=0 := by ext v; rfl
      rw [zero,zero,sub_self,norm_zero]
      positivity
    by_cases cl : c.length=n
    · have ones := partSize_one_of_length c cl
      have equal (i : Fin c.length) : p (c.partSize i)=s (c.partSize i) := by
        rw [ones i]; exact aone.symm
      have e := funext equal
      change ‖c.compAlongOrderedFinpartition (q c.length) (fun i => p (c.partSize i))-
        c.compAlongOrderedFinpartition (q c.length) (fun i => s (c.partSize i))‖≤_
      rw [e,sub_self,norm_zero]
      positivity
    · have c2 : 1<c.length := by omega
      have lt : c.length<n := by omega
      obtain ⟨i,hi⟩ := exists_higher_part c lt
      have hlt := partSize_lt_of_length c c2 i
      have zeros : s (c.partSize i)=0 := ahigh _ (by omega)
      have z : q.compAlongOrderedFinpartition s c=0 := by
        apply norm_eq_zero.mp
        have b := c.norm_compAlongOrderedFinpartition_le (q c.length) (fun i => s (c.partSize i))
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [zeros,norm_zero]),mul_zero] at b
        exact le_antisymm b (norm_nonneg _)
      change ‖q.compAlongOrderedFinpartition p c-q.compAlongOrderedFinpartition s c‖≤_
      rw [z,sub_zero]
      have product : ∏ j : Fin c.length, ‖p (c.partSize j)‖≤C*D^n := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have upper : ∏ j ∈ Finset.univ.erase i, ‖p (c.partSize j)‖ ≤ D^n := by
          calc
            _ ≤ ∏ _j ∈ Finset.univ.erase i, D :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
                inner _ (c.partSize_pos j) (partSize_lt_of_length c c2 j))
            _ = D^((Finset.univ : Finset (Fin c.length)).erase i).card := by simp only [Finset.prod_const]
            _ ≤ D^n := pow_le_pow_right₀ D1 (by simp; omega)
        exact mul_le_mul (small _ hi hlt) upper (by positivity) C0
      have b := c.norm_compAlongOrderedFinpartition_le (q c.length) (fun j => p (c.partSize j))
      have ou : ‖q c.length‖≤A := by
        change ‖iteratedFDeriv ℝ c.length U (f x)‖≤A
        rw [Uhigher _ (by omega) cn]
        exact outer _ (by omega) lt
      exact b.trans ((mul_le_mul ou product (by positivity) A0).trans_eq (by ring))
  calc
    _ ≤ ∑ _c : OrderedFinpartition n, A*C*D^n := Finset.sum_le_sum fun c _ => term c
    _ = _ := by simp [mul_assoc]

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

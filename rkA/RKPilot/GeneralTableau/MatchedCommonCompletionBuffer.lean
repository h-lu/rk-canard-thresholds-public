module
public import RKPilot.GeneralTableau.MatchedCommonCompletionMaps

/-! Fixed nested cutoffs for the field and the defect, both inside
the already accepted physical agreement buffer. The physical
collar and detuning interval do not shrink. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

structure CompletionBuffer (U : Uniform) (w : Wing) (m : ℝ) where
  χ₀ : Plane→ℝ
  χ₁ : Plane→ℝ
  core : Set Plane
  core_open : IsOpen core
  core_collar : collar U.δ w ×ˢ Icc U.Llo U.Lhi ⊆ core
  core_one : ∀ z∈core, χ₀ z=1
  smooth₀ : ContDiff ℝ ∞ χ₀
  smooth₁ : ContDiff ℝ ∞ χ₁
  range₀ : ∀ z, χ₀ z∈Icc 0 1
  range₁ : ∀ z, χ₁ z∈Icc 0 1
  support₀ : ∀ z, χ₀ z≠0 → |z.1|≤2*U.δ+2*m ∧ z.2∈Icc (U.Llo-1) (U.Lhi+1)
  support₁ : ∀ z, χ₁ z≠0 → z∈normalBase U w ∧ z∈chartRectangle U
  buffer : ∀ z, χ₀ z≠0 → ∀ z', ‖z'-z‖≤min m (1/32:ℝ) → χ₁ z'=1

/-- A literal choice of nested bumps satisfying the field/defect
support separation in def:common-completion. It uses the existing
R06 agreement neighbourhood, not a new physical entry section. -/
theorem exists_completion_buffer {U : Uniform} (valid : U.valid) (w : Wing)
    {m : ℝ} (mp : 0<m) (ms : m≤U.δ/512) :
    Nonempty (CompletionBuffer U w m) := by
  let x₀ := -w.sign*(5*U.δ/4)
  let L₀ := (U.Llo+U.Lhi)/2
  let a := (U.Lhi-U.Llo)/2
  have ap : 0<a := by dsimp [a]; linarith only [valid.2.1]
  have δp := valid.1
  let bx₀ : ContDiffBump x₀ := ⟨3*U.δ/4+m,3*U.δ/4+2*m,by positivity,by linarith⟩
  let bx₁ : ContDiffBump x₀ := ⟨3*U.δ/4+3*m,3*U.δ/4+4*m,by positivity,by linarith⟩
  let bL₀ : ContDiffBump L₀ := ⟨a+1/32,a+1/16,by positivity,by linarith⟩
  let bL₁ : ContDiffBump L₀ := ⟨a+1/8,a+3/16,by positivity,by linarith⟩
  let χ₀ := fun z : Plane => bx₀ z.1*bL₀ z.2
  let χ₁ := fun z : Plane => bx₁ z.1*bL₁ z.2
  let core := ball x₀ bx₀.rIn ×ˢ ball L₀ bL₀.rIn
  have range (bx : ContDiffBump x₀) (bL : ContDiffBump L₀) (z : Plane) :
      bx z.1*bL z.2∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg bx.nonneg bL.nonneg,(mul_le_mul bx.le_one bL.le_one bL.nonneg zero_le_one).trans_eq (one_mul 1)⟩
  have support (bx : ContDiffBump x₀) (bL : ContDiffBump L₀) (z : Plane)
      (nz : bx z.1*bL z.2≠0) :
      |z.1-x₀|<bx.rOut ∧ |z.2-L₀|<bL.rOut := by
    constructor
    · rw [← Real.dist_eq]
      exact lt_of_not_ge (fun h => (mul_ne_zero_iff.mp nz).1 (bx.zero_of_le_dist h))
    · rw [← Real.dist_eq]
      exact lt_of_not_ge (fun h => (mul_ne_zero_iff.mp nz).2 (bL.zero_of_le_dist h))
  have centerAbs : |x₀|=5*U.δ/4 := by
    unfold x₀
    rw [abs_mul,show |-w.sign|=1 by cases w <;> norm_num [Wing.sign],one_mul,abs_of_nonneg (by positivity)]
  refine ⟨⟨χ₀,χ₁,core,isOpen_ball.prod isOpen_ball,?_,?_,
    (bx₀.contDiff.comp contDiff_fst).mul (bL₀.contDiff.comp contDiff_snd),
    (bx₁.contDiff.comp contDiff_fst).mul (bL₁.contDiff.comp contDiff_snd),
    range bx₀ bL₀,range bx₁ bL₁,?_,?_,?_⟩⟩
  · rintro ⟨x,L⟩ ⟨hx,hL⟩
    obtain ⟨ll,lh⟩ := hL
    constructor <;> rw [mem_ball,Real.dist_eq]
    · cases w <;> obtain ⟨xl,xh⟩ := hx <;>
        dsimp [bx₀,x₀,collar,Wing.sign] at * <;>
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · dsimp [bL₀,L₀,a]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro z hz
    change bx₀ z.1*bL₀ z.2=1
    rw [bx₀.one_of_mem_closedBall (ball_subset_closedBall hz.1),
      bL₀.one_of_mem_closedBall (ball_subset_closedBall hz.2),one_mul]
  · intro z hz
    have b := support bx₀ bL₀ z hz
    have xb := (abs_add_le (z.1-x₀) x₀)
    rw [sub_add_cancel,centerAbs] at xb
    obtain ⟨Llo,Lhi⟩ := abs_lt.mp b.2
    dsimp [bx₀] at b
    refine ⟨by linarith only [b.1,xb],?_⟩
    dsimp [bL₀,L₀,a] at Llo Lhi
    exact ⟨by linarith,by linarith⟩
  · intro z hz
    have b := support bx₁ bL₁ z hz
    have xb := abs_add_le (z.1-x₀) x₀
    rw [sub_add_cancel,centerAbs] at xb
    obtain ⟨ll,lh⟩ := abs_lt.mp b.2
    dsimp [bL₁,L₀,a] at ll lh
    refine ⟨?_,?_⟩
    · change z.1∈ball x₀ (49*U.δ/64) ∧ z.2∈ball L₀ (a+1/4)
      constructor <;> rw [mem_ball,Real.dist_eq]
      · dsimp [bx₁] at b
        linarith only [b.1,ms,δp]
      · dsimp [L₀,a]
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · change z.1∈Icc (-(5*U.δ/2)) (5*U.δ/2) ∧ z.2∈Icc (U.Llo-1) (U.Lhi+1)
      refine ⟨abs_le.mp ?_,⟨by linarith,by linarith⟩⟩
      dsimp [bx₁] at b
      linarith only [xb,b.1,ms,δp]
  · intro z hz z' hd
    have b := support bx₀ bL₀ z hz
    have dx : |z'.1-z.1|≤m := (norm_fst_le (z'-z)).trans (hd.trans (min_le_left ..))
    have dl : |z'.2-z.2|≤1/32 := (norm_snd_le (z'-z)).trans (hd.trans (min_le_right ..))
    have xb := abs_add_le (z'.1-z.1) (z.1-x₀)
    have lb := abs_add_le (z'.2-z.2) (z.2-L₀)
    rw [show z'.1-z.1+(z.1-x₀)=z'.1-x₀ by ring] at xb
    rw [show z'.2-z.2+(z.2-L₀)=z'.2-L₀ by ring] at lb
    have xx : z'.1∈closedBall x₀ bx₁.rIn := by
      rw [mem_closedBall,Real.dist_eq]
      dsimp [bx₀,bx₁] at b ⊢
      linarith only [xb,dx,b.1]
    have LL : z'.2∈closedBall L₀ bL₁.rIn := by
      rw [mem_closedBall,Real.dist_eq]
      dsimp [bL₀,bL₁] at b ⊢
      linarith only [lb,dl,b.2]
    change bx₁ z'.1*bL₁ z'.2=1
    rw [bx₁.one_of_mem_closedBall xx,bL₁.one_of_mem_closedBall LL,one_mul]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

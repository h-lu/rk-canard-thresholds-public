module
public import RKPilot.GeneralTableau.BridgeTransportEstimates

/-! The physical Hessian on the selected launch graph and its evaluation on
a fixed target slice of the closed detuning interval. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

/-- The graph is evaluated at outward distance u and detuning L. Its two
mixed entrance terms each carry a factor r² from the horizontal argument. -/
theorem launch_hessian_rectangle {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {w : Wing} {d r h t L A K D E : ℝ} {S : Plane → ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (ap : 0 ≤ A)
    (reg : ContDiff ℝ 2 S) (hess : ∀ p, ‖iteratedFDeriv ℝ 2 S p‖ ≤ E)
    (curve : ContDiffAt ℝ 2 φ (outward w*t)) (curv : ‖iteratedFDeriv ℝ 2 φ (outward w*t)‖ ≤ D)
    (entry : EntranceJet J φ S (outward w*t) L (r^2) K)
    (g : TargetChart (phaseImage T J φ w d r h S 0) (t,L)) (v : Plane)
    (vx : |v.1| ≤ A*r^2) (vl : |v.2| ≤ 1) :
    |secondVariation g.height (target (phaseImage T J φ w d r h S 0) (t,L)) v v| ≤
      (D*A^2+E*(A^2+2*A)+K)*r^4 := by
  let q := phaseImage T J φ w d r h S 0
  let X := outward w • ContinuousLinearMap.fst ℝ ℝ ℝ
  let P := X.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let V := r^2 • ContinuousLinearMap.id ℝ ℝ
  let b := (t,L)
  have target_id (z : Plane) : target q z = z := Prod.ext (radius_base w z.2 z.1) rfl
  have agree : g.height =ᶠ[𝓝 b] fun z => φ (X z)+V (S (P z)) := by
    filter_upwards [g.on_image] with z hz
    change g.height (target q z) = _ at hz
    rwa [target_id] at hz
  have cr : ContDiffAt ℝ 2 (fun z => φ (X z)) b := curve.comp (f := X) b X.contDiff.contDiffAt
  have sr : ContDiffAt ℝ 2 (fun z => S (P z)) b := reg.contDiffAt.comp (f := P) b P.contDiff.contDiffAt
  let p := P b
  let e₁ : Plane := (1,0)
  let e₂ : Plane := (0,1)
  let x := X v
  let l := v.2
  have xabs : |x| = |v.1| := by change |outward w*v.1| = _; cases w <;> simp [outward]
  have hxx := SecondVariation.norm_bound (hess p) e₁ e₁
  have hxl := SecondVariation.norm_bound (hess p) e₁ e₂
  have hlx := SecondVariation.norm_bound (hess p) e₂ e₁
  have n₁ : ‖e₁‖ = 1 := by norm_num [e₁,Prod.norm_def]
  have n₂ : ‖e₂‖ = 1 := by norm_num [e₂,Prod.norm_def]
  simp only [n₁,n₂,mul_one,Real.norm_eq_abs] at hxx hxl hlx
  have hll : |secondVariation S p e₂ e₂| ≤ K*r^2 := by
    have seed := entry.2.2.2
    rwa [(fixed_x_derivatives (J := J) (φ := φ) reg (outward w*t) L).2.deriv] at seed
  have split : P v = x • e₁ + l • e₂ := by ext <;> simp [P,x,X,e₁,e₂,l]
  have hS : secondVariation S p (P v) (P v) =
      x*x*secondVariation S p e₁ e₁+x*l*secondVariation S p e₁ e₂+
      l*x*secondVariation S p e₂ e₁+l*l*secondVariation S p e₂ e₂ := by
    rw [split]
    simp only [SecondVariation.apply_eq,map_add,add_apply,map_smul,smul_apply,smul_eq_mul]; ring
  have dp := (norm_nonneg _).trans curv
  have small : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have xx : |x| *|x| ≤ (A*r^2)^2 := by
    rw [xabs,pow_two]; exact mul_le_mul vx vx (abs_nonneg _) (by positivity)
  have ab : |x| ≤ A*r^2 := xabs ▸ vx
  have both : |x| *|l| ≤ A*r^2 := (mul_le_of_le_one_right (abs_nonneg _) vl).trans ab
  have ll : |l| *|l| ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) vl).trans vl
  have cost : |secondVariation S p (P v) (P v)| ≤ (E*(A^2+2*A)+K)*r^2 := by
    rw [hS]
    have terms (a b c f : ℝ) : |a+b+c+f| ≤ |a|+|b|+|c|+|f| := by
      linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) f]
    apply (terms ..).trans
    simp only [abs_mul]
    have xx' : |x| *|x| ≤ A^2*r^2 := by
      have shrink := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg r) small) (sq_nonneg A)
      nlinarith only [xx,shrink]
    nlinarith only [mul_le_mul xx' hxx (abs_nonneg _) (by positivity),
      mul_le_mul both hxl (abs_nonneg _) (by positivity),
      mul_le_mul (mul_comm |x| |l| ▸ both) hlx (abs_nonneg _) (by positivity),
      mul_le_mul ll hll (abs_nonneg _) zero_le_one]
  have hφ := SecondVariation.norm_bound curv x x
  change |secondVariation φ (X b) x x| ≤ D*|x| *|x| at hφ
  rw [target_id,SecondVariation.congr agree,SecondVariation.add (g := fun z => V (S (P z))) cr (V.contDiff.contDiffAt.comp b sr),
    SecondVariation.linear_comp V sr,SecondVariation.comp (g := X) curve X.contDiff.contDiffAt,
    SecondVariation.comp (g := P) reg.contDiffAt P.contDiff.contDiffAt,
    SecondVariation.linear,SecondVariation.linear,map_zero,map_zero,zero_add,zero_add,X.fderiv,P.fderiv]
  change |secondVariation φ (X b) x x+r^2*secondVariation S p (P v) (P v)| ≤ _
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
  nlinarith only [hφ,mul_le_mul_of_nonneg_left xx dp,mul_le_mul_of_nonneg_left cost (sq_nonneg r)]

/-- Twice differentiating a fixed-abscissa slice of a chart on a closed
interval gives its ambient detuning Hessian at either endpoint as well. -/
theorem closed_slice_hessian {g : Plane → ℝ} {y : ℝ → ℝ} {u L lo hi : ℝ}
    (reg : ContDiffAt ℝ 2 g (u,L)) (width : lo < hi) (hl : L ∈ Icc lo hi)
    (agree : y =ᶠ[𝓝[Icc lo hi] L] fun l => g (u,l)) :
    derivWithin (derivWithin y (Icc lo hi)) (Icc lo hi) L = secondVariation g (u,L) (0,1) (0,1) := by
  let line := fun l : ℝ => (u,l)
  let dL : Plane := (0,1)
  have dl (l : ℝ) : HasDerivAt line dL l := (hasDerivAt_const l u).prodMk (hasDerivAt_id' l)
  have first : derivWithin y (Icc lo hi) =ᶠ[𝓝[Icc lo hi] L] fun l => fderiv ℝ g (line l) dL := by
    apply agree.derivWithin.trans
    filter_upwards [self_mem_nhdsWithin,((dl L).continuousAt.tendsto.eventually
      (reg.eventually (by decide))).filter_mono nhdsWithin_le_nhds] with l hI hgl
    exact ((hgl.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt l (dl l)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc width l hI)
  rw [first.derivWithin_eq_of_mem hl,SecondVariation.apply_eq]
  exact ((ContinuousLinearMap.apply ℝ ℝ dL).hasFDerivAt.comp_hasDerivAt L
    (((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt L (dl L))
    ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc width L hl)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

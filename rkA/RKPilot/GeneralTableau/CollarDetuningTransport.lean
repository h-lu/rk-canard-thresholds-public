module
public import RKPilot.GeneralTableau.ActualCollar
public import RKPilot.GeneralTableau.GraphSecondEquation
public import RKPilot.GeneralTableau.StripHessian

/-! The pure detuning Hessian of the selected numerical collar, evaluated
at fixed physical abscissa at both ends of the inward step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CollarDetuning
open Set Filter Physical
open scoped Topology ContDiff
noncomputable section

/-- The base coordinates are (physical x, normalized detuning L). -/
def detuning : Plane := (0,1)

private theorem unit_detuning : ‖detuning‖ = 1 := by norm_num [detuning,Prod.norm_def]

/-- Evaluate the target Hessian on the fixed detuning direction. The
invariance equation supplies it on the moving image direction. -/
private theorem change_direction {S : Plane → ℝ} {z v b : Plane} {M k : ℝ}
    (bound : ‖iteratedFDeriv ℝ 2 S z‖ ≤ M) (unit : ‖v‖ = 1)
    (move : ‖b-v‖ ≤ k) (small : k ≤ 1) :
    |secondVariation S z v v - secondVariation S z b b| ≤ 3*M*k := by
  have mp := (norm_nonneg _).trans bound
  have kp := (norm_nonneg _).trans move
  have bn : ‖b‖ ≤ 2 := by linarith only [norm_le_norm_sub_add b v,move,small,unit]
  have diff : secondVariation S z v v - secondVariation S z b b =
      secondVariation S z (v-b) v + secondVariation S z b (v-b) := by
    simp only [SecondVariation.apply_eq,map_sub,sub_apply]
    abel
  have vb : ‖v-b‖ ≤ k := (norm_sub_rev ..).trans_le move
  rw [diff]
  apply (abs_add_le ..).trans
  have a := SecondVariation.norm_bound bound (v-b) v
  have c := SecondVariation.norm_bound bound b (v-b)
  rw [unit,mul_one] at a
  exact (add_le_add (a.trans (mul_le_mul_of_nonneg_left vb mp))
    (c.trans (mul_le_mul (mul_le_mul_of_nonneg_left bn mp) vb (norm_nonneg _) (by positivity)))).trans_eq
      (by ring)

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d ν h A κ C ℓ M B B₂ : ℝ} {a1 : 1 ≤ A} {χ Q : Plane → ℝ}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

/-- Uniform cost of one pure detuning second variation on the physical plateau. -/
def forcingCost (C₂ ℓ B₂ C : ℝ) := C₂*(1+ℓ)^3 + 3*B₂*C*(1+ℓ)

/-- The step Hessians here are those of the actual chart at (z,S z).
The full joint bound on S controls the change from De(z)(0,1) to (0,1).
The forcing is of order hν before dividing by the normal gap. -/
theorem fixed_target_second
    (c : actualNumericalCollar T J φ U w d ν h A κ C ℓ M B B₂ a1 χ Q E P D S e)
    {z : Plane} {C₂ : ℝ}
    (jet : transverseSecondJet (fun s : Plane × ℝ => (E s.2 s.1).1) (fun s => P s.1 s.2)
      (z,S z) ν h C₂)
    (νb : ν ∈ Icc 0 1) (hp : 0 < h) (cp : 0 ≤ C) (c₂p : 0 ≤ C₂)
    (normal : κ*h ≤ 1) (small : C*h*ν*(1+ℓ) ≤ 1) :
    |secondVariation S (e z) detuning detuning| ≤
      (1-κ*h/2)*|secondVariation S z detuning detuning| + forcingCost C₂ ℓ B₂ C*h*ν := by
  let T₀ := fun s : Plane × ℝ => E s.2 s.1
  let V := fun s : Plane × ℝ => P s.1 s.2
  let k := C*h*ν
  let s := (z,S z)
  let q := secondVariation S z detuning detuning
  let b := fderiv ℝ (e : Plane → Plane) z detuning
  have lp := (norm_nonneg _).trans (c.first z)
  have kp : 0 ≤ k := mul_nonneg (mul_nonneg cp hp.le) νb.1
  have loss : 0 ≤ k*(1+ℓ) := mul_nonneg kp (by linarith)
  have ambient := c.location.chart.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  rw [show (D : _ → _) = fun t => (T₀ t,V t) from funext fun t => c.location.chart.forward t.1 t.2] at ambient
  have fw (t) : e t = T₀ (t,S t) := c.location.step.inverse.forward t
  have fixed (t) : S (e t) = V (t,S t) := by rw [fw]; exact c.location.invariant.2.1 t
  have er : DifferentiableAt ℝ (e : Plane → Plane) z := by
    rw [show (e : Plane → Plane) = fun t => T₀ (t,S t) from funext fw]
    exact (ambient.fst.comp (contDiff_id.prodMk c.smooth)).differentiable (by decide) z
  have diff := norm_fderiv_le_of_lip' ℝ loss (f := fun t : Plane => e t-t) (x₀ := z)
    (Eventually.of_forall fun t => c.location.step.inverse.increment t z)
  have de : HasFDerivAt (fun t : Plane => e t-t)
      (fderiv ℝ (e : Plane → Plane) z - ContinuousLinearMap.id ℝ Plane) z :=
    er.hasFDerivAt.sub (hasFDerivAt_id z)
  rw [de.fderiv] at diff
  have move : ‖b-detuning‖ ≤ k*(1+ℓ) := by
    simpa only [b,sub_apply,ContinuousLinearMap.id_apply,unit_detuning,mul_one] using
      (fderiv ℝ (e : Plane → Plane) z - ContinuousLinearMap.id ℝ Plane).le_of_opNorm_le diff detuning
  have change := change_direction (c.second (e z)) unit_detuning move small
  have law := invariantSecondJet_of_invariance ambient.fst ambient.snd c.smooth fw fixed z detuning detuning
  have force := jet.graph_forcing (T := T₀) (fun t => by change (E t.2 t.1).2 = _; rw [c.location.chart.fixed.cutoff])
    ambient.fst.contDiffAt (c.first z) (c.first (e z)) νb hp.le c₂p
    unit_detuning.le unit_detuning.le (rfl : detuning.1 = 0)
  simp only [detuning,abs_zero,zero_add] at force
  have vertical {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane × ℝ → Y} {K : ℝ}
      (reg : ContDiff ℝ 2 f) (pos : 0 ≤ K) (sec : ∀ t u, ‖f (z,t)-f (z,u)‖ ≤ K*|t-u|) :
      ‖fderiv ℝ f s (0,q)‖ ≤ K*|q| := by
    let I := ContinuousLinearMap.inr ℝ Plane ℝ
    have col := (reg.differentiable (by decide) s).hasFDerivAt.comp (S z)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (S z))
    have bd := norm_fderiv_le_of_lip' ℝ (f := fun t => f (z,t)) pos (x₀ := S z)
      (Eventually.of_forall fun t => sec t (S z))
    rw [show fderiv ℝ (fun t => f (z,t)) (S z) = _ from col.fderiv] at bd
    exact ((fderiv ℝ f s).comp I).le_of_opNorm_le bd q
  have v := vertical ambient.snd (sub_nonneg.mpr normal) (c.location.chart.graphBlocks.normalHeight z)
  have t := vertical ambient.fst kp (c.location.chart.graphBlocks.height z)
  have proj := ((fderiv ℝ S (e z)).le_of_opNorm_le (c.first _) _).trans (mul_le_mul_of_nonneg_left t lp)
  have coef := (abs_sub (fderiv ℝ V s (0,q)) (fderiv ℝ S (e z) (fderiv ℝ T₀ s (0,q)))).trans
    (add_le_add v proj)
  have gap := c.location.gap
  have main : |secondVariation S (e z) b b| ≤
      (1-κ*h/2)*|q| + C₂*(1+ℓ)^3*h*ν := by
    rw [law]
    apply (abs_add_le ..).trans (add_le_add (coef.trans ?_) force)
    nlinarith only [mul_le_mul_of_nonneg_right gap (abs_nonneg q)]
  have tri := norm_le_norm_sub_add (secondVariation S (e z) detuning detuning)
    (secondVariation S (e z) b b)
  change |secondVariation S (e z) detuning detuning| ≤ _ + |secondVariation S (e z) b b| at tri
  exact tri.trans ((add_le_add change main).trans_eq (by dsimp only [k,q,forcingCost]; ring))

end
end RKPilot.SmallStep.CompactFold.CollarDetuning

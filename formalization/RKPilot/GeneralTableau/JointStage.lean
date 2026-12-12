module
public import RKPilot.GeneralTableau.BaseColumn

/-! The joint base-height germ of the physical RK endpoint, at positive radius. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ : Radii} {n : ℕ}

/-- Local state regularity and the horizontal output's height column. -/
structure jointCell (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (d ν τ : ℝ) (z : Plane) (v k : ℝ) : Prop where
  endpoint : ContDiffAt ℝ ω (fun s : Plane × ℝ => chartOutput T J φ d ν τ s.2 s.1) (z,v)
  height : ContDiffAt ℝ ω (fun s : Plane × ℝ =>
    dividedHeight φ ν (chartOutput T J φ d ν τ s.2 s.1)) (z,v)
  vertical : |deriv (fun t => (chartOutput T J φ d ν τ t z).1) v| ≤ k

/-- Vary both the divided input height and the detuning in the same box solve.
The two genuine stage rows in the vertical secant use identical field parameters. -/
theorem joint_chart_cell {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {d ν τ v B K : ℝ} {z : Plane}
    (gx : ContDiffAt ℝ ω φ z.1)
    (gxout : ContDiffAt ℝ ω φ (chartOutput T J φ d ν τ v z).1)
    (inside : ‖chartStages T J φ d ν τ v z‖ < d)
    (rows : Stages T.1 (vector J ν (ν*z.2)) τ (chartInput φ ν v z) (chartStages T J φ d ν τ v z))
    (regV : ∀ j, ContDiffAt ℝ ω (fun b : Plane × Plane => vector J ν (ν*b.1.2) b.2)
      (z,chartStages T J φ d ν τ v z j))
    (kp : 0 ≤ K) (νp : 0 ≤ ν) (row : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (small : |τ| *B*K ≤ 1/2) (lip : ∀ᶠ a : Plane in 𝓝 z, ∀ y u, ‖y‖ ≤ d → ‖u‖ ≤ d →
      ‖vector J ν (ν*a.2) y-vector J ν (ν*a.2) u‖ ≤ K*‖y-u‖) :
    jointCell T J φ d ν τ z v (2*|τ| *B*K*ν) := by
  let q := fun a : Plane × ℝ => chartInput φ ν a.2 a.1
  let S := fun a : Plane × ℝ => chartStages T J φ d ν τ a.2 a.1
  let field := fun a : (Plane × ℝ) × Plane => vector J ν (ν*a.1.1.2) a.2
  have qr : ContDiffAt ℝ ω q (z,v) := by
    have x : ContDiffAt ℝ ω (fun a : Plane × ℝ => a.1.1) (z,v) := by fun_prop
    exact x.prodMk ((gx.comp (z,v) x).add (contDiffAt_const.mul contDiffAt_snd))
  have vr (j) : ContDiffAt ℝ ω field ((z,v),S (z,v) j) :=
    (regV j).comp ((z,v),S (z,v) j) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  obtain ⟨sr,nearRows⟩ := parameter_stage_germ (V := field) (q := q) inside rows qr vr kp row small
    ((continuous_fst.tendsto (z,v)).eventually lip)
  have sreg : ContDiffAt ℝ ω S (z,v) := sr
  have out : ContDiffAt ℝ ω (fun a : Plane × ℝ => chartOutput T J φ d ν τ a.2 a.1) (z,v) := by
    apply qr.add
    exact (ContDiffAt.sum fun j _ => ((vr j).comp (z,v) (contDiffAt_id.prodMk
      (contDiffAt_pi.mp sreg j))).const_smul (T.2.1 j)).const_smul τ
  refine ⟨out,(out.snd.sub (gxout.comp (z,v) out.fst)).div_const ν,?_⟩
  have bp : 0 ≤ B := (show 0 ≤ ∑ j, |T.2.1 j| by positivity).trans wt
  have near : Tendsto (fun t : ℝ => (z,t)) (𝓝 v) (𝓝 (z,v)) := (show Continuous (fun t : ℝ => (z,t)) by fun_prop).tendsto v
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by positivity : 0 ≤ 2*|τ| *B*K*ν)
  filter_upwards [near.eventually nearRows,near.eventually
    (sreg.continuousAt.norm.eventually_lt continuousAt_const inside)] with u ru su
  have b := increment_secant su.le inside.le ru rows kp row wt lip.self_of_nhds small
  have fst := (norm_fst_le _).trans b
  have dist : ‖q (z,u)-q (z,v)‖ = ν*|u-v| := by
    rw [Prod.norm_def]
    simp [q,chartInput,liftHeight,← mul_sub,Real.norm_eq_abs,abs_of_nonneg νp, mul_nonneg νp (abs_nonneg (u-v))]
  change |((chartOutput T J φ d ν τ u z).1-z.1)-((chartOutput T J φ d ν τ v z).1-z.1)| ≤
    2*|τ| *B*K*‖q (z,u)-q (z,v)‖ at fst
  simpa only [sub_sub_sub_cancel_right,dist,← mul_assoc,Real.norm_eq_abs] using fst

end
end RKPilot.SmallStep.CompactFold

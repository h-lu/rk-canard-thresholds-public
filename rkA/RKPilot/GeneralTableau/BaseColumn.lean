module
public import RKPilot.GeneralTableau.BaseCritical
public import RKPilot.GeneralTableau.BaseStage

/-! Derivatives of the coupled physical rows in the fixed-height directions (x,L). -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ : Radii} {n : ℕ}

def chartInput (φ : ℝ → ℝ) (ν v : ℝ) (z : Plane) := liftHeight φ ν z.1 v
def chartParams (ν : ℝ) (z : Plane) : Plane := (ν,ν*z.2)
def chartStages (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (d ν τ v : ℝ) (z : Plane) :=
  boxStages T (vector J ν (ν*z.2)) d τ (chartInput φ ν v z)
def chartOutput (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (d ν τ v : ℝ) (z : Plane) :=
  stepOutput T.2.1 (vector J ν (ν*z.2)) τ (chartInput φ ν v z) (chartStages T J φ d ν τ v z)

/-- The physical field derivative acts on the state tangent and on (0,ν dL). -/
def chartRateDeriv (J : Data ρ) (ν : ℝ) (p z : Plane) : Plane × Plane →L[ℝ] Plane :=
  (slowScale ν).comp (fderiv ℝ (physicalRates J) (p,chartParams ν z))

def baseTangentRows (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (d ν τ v : ℝ) (z : Plane) : Prop :=
  let S := chartStages T J φ d ν τ v
  let p := chartOutput T J φ d ν τ v
  ∀ a : Plane,
    let e := a.1 • criticalTangent φ z.1
    let l := fderiv ℝ S z a
    let k := fun j => chartRateDeriv J ν (S z j) z (l j,(0,ν*a.2))
    (∀ i, l i = e+τ • ∑ j, T.1 i j • k j) ∧ fderiv ℝ p z a = e+τ • ∑ j, T.2.1 j • k j

set_option maxHeartbeats 1000000 in
theorem base_row_derivatives {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {d ν τ v : ℝ} {z : Plane}
    (graph : ContDiffAt ℝ ω φ z.1)
    (stages : ContDiffAt ℝ ω (chartStages T J φ d ν τ v) z)
    (rates : ∀ j, ContDiffAt ℝ ω (physicalRates J) (chartStages T J φ d ν τ v z j,chartParams ν z))
    (rows : ∀ᶠ u in 𝓝 z, Stages T.1 (vector J ν (ν*u.2)) τ
      (chartInput φ ν v u) (chartStages T J φ d ν τ v u)) :
    ContDiffAt ℝ ω (chartOutput T J φ d ν τ v) z ∧ baseTangentRows T J φ d ν τ v z := by
  let S := chartStages T J φ d ν τ v
  let q := chartInput φ ν v
  let p := chartOutput T J φ d ν τ v
  let ratesAt := fun (j : Fin n) (u : Plane) => vector J ν (ν*u.2) (S u j)
  have rj (j : Fin n) : ContDiffAt ℝ ω (ratesAt j) z := by
    exact (slowScale ν).contDiff.contDiffAt.comp z ((rates j).comp z
      ((contDiffAt_pi.mp stages j).prodMk (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd))))
  have qr : ContDiffAt ℝ ω q z :=
    contDiffAt_fst.prodMk ((graph.comp z contDiffAt_fst).add contDiffAt_const)
  have pr : ContDiffAt ℝ ω p z :=
    qr.add ((ContDiffAt.sum fun j _ => (rj j).const_smul (T.2.1 j)).const_smul τ)
  refine ⟨pr,?_⟩
  intro a
  let line := fun t : ℝ => z+t • a
  have dl : HasDerivAt line a 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add z
  have z0 : line 0 = z := by simp [line]
  have along {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane → Y}
      (df : DifferentiableAt ℝ f z) : HasDerivAt (fun t => f (line t)) (fderiv ℝ f z a) 0 := by
    simpa only [z0,Function.comp_def] using (show DifferentiableAt ℝ f (line 0) from z0 ▸ df).hasFDerivAt.comp_hasDerivAt 0 dl
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dl
  have dL := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dl
  let e := a.1 • criticalTangent φ z.1
  have dq : HasDerivAt (fun t => q (line t)) e 0 := by
    have g : DifferentiableAt ℝ φ (line 0).1 := z0 ▸ graph.differentiableAt (by decide)
    have der := dx.prodMk ((g.hasDerivAt.comp 0 dx).add_const (ν*v))
    simpa [q,chartInput,liftHeight,e,criticalTangent,z0,mul_comm,Function.comp_def] using der
  let par : Plane := (0,ν*a.2)
  have dpar : HasDerivAt (fun t => chartParams ν (line t)) par 0 :=
    (hasDerivAt_const 0 ν).prodMk (dL.const_mul ν)
  let l := fderiv ℝ S z a
  let k := fun j => chartRateDeriv J ν (S z j) z (l j,par)
  have ds : ∀ i, HasDerivAt (fun t => S (line t) i) (l i) 0 :=
    hasDerivAt_pi.mp (along (f := S) (stages.differentiableAt (by decide)))
  have dk (j : Fin n) : HasDerivAt (fun t => ratesAt j (line t)) (k j) 0 := by
    have df := (rates j).differentiableAt (by decide)
    have hj : HasDerivAt (fun t => (S (line t) j,chartParams ν (line t))) (l j,par) 0 :=
      (ds j).prodMk dpar
    have df' : HasFDerivAt (physicalRates J) (fderiv ℝ (physicalRates J) (S z j,chartParams ν z))
        (S (line 0) j,chartParams ν (line 0)) := z0 ▸ df.hasFDerivAt
    exact (slowScale ν).hasFDerivAt.comp_hasDerivAt 0 (df'.comp_hasDerivAt 0 hj)
  have weight (b : Fin n → ℝ) : HasDerivAt (fun t => stepOutput b (vector J ν (ν*(line t).2)) τ
      (q (line t)) (S (line t))) (e+τ • ∑ j, b j • k j) 0 :=
    dq.fun_add ((HasDerivAt.fun_sum fun j _ => (dk j).const_smul (b j)).const_smul τ)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), Stages T.1 (vector J ν (ν*(line t).2)) τ (q (line t)) (S (line t)) :=
    dl.continuousAt.tendsto.eventually (z0 ▸ rows)
  exact ⟨fun i => (ds i).unique ((weight (T.1 i)).congr_of_eventuallyEq
    (near.mono fun _ h => h i)),(along (pr.differentiableAt (by decide))).unique (weight T.2.1)⟩

/-- Dividing the physical horizontal tangent is possible because the reference
fast tangent vanishes at ε=λ=0. The slow component carries ν in the field itself. -/
theorem base_forcing {F : Plane × Plane → Plane} {ν D K Q : ℝ} {z c : Plane × Plane}
    {e a : Plane} (hν : ν ∈ Icc 0 1) (Dp : 0 ≤ D) (kp : 0 ≤ K) (Qp : 0 ≤ Q)
    (en : ‖e‖ ≤ 1) (an : ‖a‖ ≤ 1) (db : ‖fderiv ℝ F z‖ ≤ K)
    (lip : ‖fderiv ℝ F z-fderiv ℝ F c‖ ≤ D*‖z-c‖)
    (close : ‖z-c‖ ≤ 2*Q*ν) (cancel : (fderiv ℝ F c (e,0)).1 = 0) :
    ‖slowScale ν (fderiv ℝ F z (e,(0,ν*a.2)))‖ ≤ (2*D*Q+K)*ν := by
  let p : Plane := (0,ν*a.2)
  have pn : ‖p‖ ≤ ν := norm_prod_le_iff.mpr ⟨by simpa [p] using hν.1,
    by change |ν*a.2| ≤ ν; rw [abs_mul,abs_of_nonneg hν.1]
       exact mul_le_of_le_one_right hν.1 ((norm_snd_le a).trans an)⟩
  have ν0 := hν.1
  have ref : ‖(e,(0:Plane))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨en,by simp⟩
  have par : ‖((0:Plane),p)‖ ≤ ν := norm_prod_le_iff.mpr ⟨by simpa using hν.1,pn⟩
  have all := (fderiv ℝ F z).le_opNorm (e,p)
  have b := all.trans (mul_le_mul db (norm_prod_le_iff.mpr ⟨en,pn.trans hν.2⟩) (norm_nonneg _) kp)
  have b₁ := (norm_fst_le _).trans ((fderiv ℝ F z-fderiv ℝ F c).le_opNorm (e,0))
  have b₂ := (norm_fst_le _).trans ((fderiv ℝ F z).le_opNorm ((0:Plane),p))
  have e₁ := b₁.trans (mul_le_mul (lip.trans (mul_le_mul_of_nonneg_left close Dp)) ref (norm_nonneg _)
    (by positivity))
  have e₂ := b₂.trans (mul_le_mul db par (norm_nonneg _) kp)
  rw [Real.norm_eq_abs] at e₂
  change |(fderiv ℝ F z (e,0)).1-(fderiv ℝ F c (e,0)).1| ≤ _ at e₁
  rw [cancel,sub_zero] at e₁
  apply norm_prod_le_iff.mpr
  constructor
  · change |(fderiv ℝ F z (e,p)).1| ≤ _
    rw [show (e,p) = (e,(0:Plane))+((0:Plane),p) by simp,map_add,Prod.fst_add]
    exact (abs_add_le ..).trans (by linarith only [e₁,e₂])
  · change |ν*(fderiv ℝ F z (e,p)).2| ≤ _
    rw [abs_mul,abs_of_nonneg hν.1]
    have s := mul_le_mul_of_nonneg_left ((norm_snd_le _).trans b) hν.1
    rw [Real.norm_eq_abs] at s
    linarith only [s,mul_nonneg (mul_nonneg Dp Qp) hν.1]

end
end RKPilot.SmallStep.CompactFold

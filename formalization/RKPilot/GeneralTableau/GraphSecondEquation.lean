module
public import RKPilot.GeneralTableau.SecondJetChart
public import RKPilot.GeneralTableau.InvariantGraphC1

/-! The order-two invariance equation, with its inhomogeneous term evaluated
on the source tangent plane and its normal projection taken at the target. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Physical
open scoped ContDiff
noncomputable section

/-- The part of the second-jet equation containing only the step Hessians
and the already determined tangent planes of the invariant graph. -/
def secondJetForcing (T : Plane × ℝ → Plane) (V : Plane × ℝ → ℝ)
    (s : Plane × ℝ) (source target : Plane →L[ℝ] ℝ) (a b : Plane) : ℝ :=
  let A := graphPlane source a
  let B := graphPlane source b
  secondVariation V s A B - target (secondVariation T s A B)

/-- The two arguments at the target are the true images under the derivative
of the regraphing map. -/
def invariantSecondJet (T : Plane × ℝ → Plane) (V : Plane × ℝ → ℝ) (S : Plane → ℝ)
    (e : Plane ≃ₜ Plane) : Prop :=
  ∀ z a b : Plane,
    let s := (z,S z)
    let H := fderiv ℝ S
    let v := ((0 : Plane),secondVariation S z a b)
    secondVariation S (e z) (fderiv ℝ (e : Plane → Plane) z a) (fderiv ℝ (e : Plane → Plane) z b) =
      (fderiv ℝ V s v - H (e z) (fderiv ℝ T s v)) + secondJetForcing T V s (H z) (H (e z)) a b

theorem invariantSecondJet_of_invariance {T : Plane × ℝ → Plane} {V : Plane × ℝ → ℝ}
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} (tr : ContDiff ℝ 2 T) (vr : ContDiff ℝ 2 V)
    (reg : ContDiff ℝ 2 S) (fw : ∀ z, e z = T (z,S z))
    (inv : ∀ z, S (e z) = V (z,S z)) : invariantSecondJet T V S e := by
  let g := fun z : Plane => (z,S z)
  have gr : ContDiff ℝ 2 g := contDiff_id.prodMk reg
  have base : (e : Plane → Plane) = fun t => T (g t) := funext fw
  have height : (fun t => S (e t)) = fun t => V (g t) := funext inv
  have er : ContDiff ℝ 2 (e : Plane → Plane) := base ▸ tr.comp gr
  intro z a b
  have dg : fderiv ℝ g z = graphPlane (fderiv ℝ S z) :=
    ((hasFDerivAt_id z).prodMk ((reg.differentiable (by decide) z).hasFDerivAt)).fderiv
  have gg : secondVariation g z a b = (0,secondVariation S z a b) := by
    change secondVariation (fun t => ((ContinuousLinearMap.id ℝ Plane) t,S t)) z a b = _
    rw [SecondVariation.prod (ContinuousLinearMap.id ℝ Plane).contDiff.contDiffAt reg.contDiffAt,
      SecondVariation.linear]
  have eq₂ := congrArg (fun f : Plane → ℝ => secondVariation f z a b) height
  change secondVariation (fun t => S (e t)) z a b = secondVariation (fun t => V (g t)) z a b at eq₂
  rw [SecondVariation.comp (g := (e : Plane → Plane)) reg.contDiffAt er.contDiffAt,
    SecondVariation.comp (g := g) vr.contDiffAt gr.contDiffAt] at eq₂
  have base₂ := congrArg (fun f : Plane → Plane => secondVariation f z a b) base
  change secondVariation (e : Plane → Plane) z a b = secondVariation (fun t => T (g t)) z a b at base₂
  rw [SecondVariation.comp (g := g) tr.contDiffAt gr.contDiffAt] at base₂
  rw [base₂,map_add,gg,dg] at eq₂
  dsimp only [secondJetForcing]
  linarith only [eq₂]

/-- Lift unit base directions to the source plane. A detuning direction
keeps zero x-component after this lift. The target projection introduces
only the bounded first derivative of the very same graph. -/
theorem transverseSecondJet.graph_forcing {T : Plane × ℝ → Plane} {V : Plane × ℝ → ℝ}
    {s : Plane × ℝ} {ν h C ℓ : ℝ} (jet : transverseSecondJet (fun t => (T t).1) V s ν h C)
    (preserve : ∀ t, (T t).2 = t.1.2) (tr : ContDiffAt ℝ 2 T s)
    {source target : Plane →L[ℝ] ℝ} (src : ‖source‖ ≤ ℓ) (dst : ‖target‖ ≤ ℓ)
    (νb : ν ∈ Icc 0 1) (hp : 0 ≤ h) (cp : 0 ≤ C) {a b : Plane}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (bx : b.1 = 0) :
    |secondJetForcing T V s source target a b| ≤
      C*(1+ℓ)^3*h*(|a.1|+ν) := by
  let M := 1+ℓ
  have lp := (norm_nonneg _).trans src
  have m1 : 1 ≤ M := by dsimp [M]; linarith
  have mp : 0 < M := zero_lt_one.trans_le m1
  let u (v : Plane) := M⁻¹ • graphPlane source v
  have un {v : Plane} (hv : ‖v‖ ≤ 1) : ‖u v‖ ≤ 1 := by
    rw [show ‖u v‖ = |M⁻¹| *‖graphPlane source v‖ from norm_smul ..,abs_of_pos (inv_pos.mpr mp),
      ← div_eq_inv_mul,div_le_one mp]
    apply norm_prod_le_iff.mpr
    exact ⟨hv.trans m1,((source.le_of_opNorm_le src v).trans (mul_le_of_le_one_right lp hv)).trans
      (by dsimp [M]; linarith)⟩
  have ax : |(u a).1.1| ≤ |a.1| := by
    change |M⁻¹*a.1| ≤ _
    rw [abs_mul,abs_of_pos (inv_pos.mpr mp)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((inv_le_one₀ mp).mpr m1)
  have ub : (u b).1.1 = 0 := by change M⁻¹*b.1 = 0; rw [bx,mul_zero]
  have raw := jet.bounds (u a) (u b) (un ha) (un hb) ub
  let X := fun t => (T t).1
  let W := |a.1|+ν
  have wp : 0 ≤ W := add_nonneg (abs_nonneg _) νb.1
  have small : |(u a).1.1|+ν ≤ W := add_le_add ax (le_refl ν)
  have vr := raw.2.trans (mul_le_mul_of_nonneg_left small (mul_nonneg cp hp))
  have xr := raw.1.trans (mul_le_mul_of_nonneg_left small (mul_nonneg (mul_nonneg cp hp) νb.1))
  have xcap : |secondVariation X s (u a) (u b)| ≤ C*h*W := xr.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg cp hp) νb.2) wp)
  let L := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  have T₂ : secondVariation T s (u a) (u b) = (secondVariation X s (u a) (u b),0) := by
    apply Prod.ext
    · exact (SecondVariation.linear_comp (.fst ℝ ℝ ℝ) tr _ _).symm
    · have eq : (fun t => (T t).2) = L := funext preserve
      change (ContinuousLinearMap.snd ℝ ℝ ℝ) (secondVariation T s (u a) (u b)) = 0
      rw [← SecondVariation.linear_comp (.snd ℝ ℝ ℝ) tr]
      change secondVariation (fun t => (T t).2) s (u a) (u b) = 0
      rw [eq,SecondVariation.linear]
  have tcap : ‖secondVariation T s (u a) (u b)‖ ≤ C*h*W := by
    rw [T₂]
    exact norm_prod_le_iff.mpr ⟨xcap,by simpa using mul_nonneg (mul_nonneg cp hp) wp⟩
  have proj := (target.le_of_opNorm_le dst (secondVariation T s (u a) (u b))).trans
    (mul_le_mul_of_nonneg_left tcap lp)
  have smallForce := (abs_sub (secondVariation V s (u a) (u b))
    (target (secondVariation T s (u a) (u b)))).trans (add_le_add vr proj)
  have lift (v : Plane) : graphPlane source v = M • u v := by simp [u,smul_smul,mp.ne']
  unfold secondJetForcing
  rw [lift a,lift b]
  simp only [SecondVariation.apply_eq,map_smul,smul_apply,smul_eq_mul] at smallForce ⊢
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos mp]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left smallForce mp.le) mp.le).trans_eq
    (by dsimp [M,W]; ring)

end
end RKPilot.SmallStep.CompactFold

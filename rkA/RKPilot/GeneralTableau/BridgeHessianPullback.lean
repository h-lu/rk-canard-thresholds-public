module
public import RKPilot.GeneralTableau.BridgeHorizontalDetuning

/-! Pulling both Hessian arguments back through the triangular horizontal map.
In physical coordinates detuning has unit size and the horizontal direction
has size proportional to the physical parameter scale r². -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

def hessianStretch (H : ℝ) := 1+H/1024

private theorem pull_direction {D Q H A : ℝ} (Ap : 0 < A) (hp : 0 ≤ H)
    (lower : 1/2 ≤ D) (near : |D-1| ≤ H/4096) (shear : |Q| ≤ A*(H/4096))
    {v : Plane} (vx : |v.1| ≤ A) (vl : |v.2| ≤ 1) :
    |(v.1-Q*v.2)/D| ≤ hessianStretch H*A := by
  have dp : 0 < D := by linarith only [lower]
  have inv : 1/D ≤ 1+2*(H/4096) := by
    apply (div_le_iff₀ dp).mpr
    nlinarith only [neg_abs_le (D-1),near,mul_le_mul_of_nonneg_right lower (by positivity : 0 ≤ H/4096)]
  have cap : |(Q*v.2)/D| ≤ 2*(A*(H/4096)) := by
    rw [abs_div,abs_mul,abs_of_pos dp,div_le_iff₀ dp]
    nlinarith only [mul_le_of_le_one_right (abs_nonneg Q) vl,shear,
      mul_le_mul_of_nonneg_right lower (by positivity : 0 ≤ A*(H/4096))]
  rw [sub_div]
  apply (abs_sub ..).trans
  rw [abs_div,abs_of_pos dp]
  have first : |v.1|/D ≤ A*(1+2*(H/4096)) := by
    rw [show |v.1|/D = |v.1| *(1/D) by ring]
    exact mul_le_mul vx inv (by positivity) Ap.le
  unfold hessianStretch
  linarith only [first,cap]

theorem hessian_damping {m H z : ℝ} (hp : 0 ≤ H) (h1 : H ≤ 1) (zp : 0 ≤ z)
    (bound : |m| ≤ 1-H*z/4+H/4096) :
    |m*(hessianStretch H)^2| ≤ 1-H*z/4+H/64 := by
  have cap : |m| ≤ 2 := by nlinarith only [bound,mul_nonneg hp zp,h1]
  have inc : (hessianStretch H)^2-1 ≤ 3*H/1024 := by
    unfold hessianStretch
    nlinarith only [mul_le_mul_of_nonneg_right h1 hp,hp]
  rw [abs_mul,abs_of_nonneg (sq_nonneg (hessianStretch H))]
  nlinarith only [bound,mul_le_mul_of_nonneg_left inc (abs_nonneg m),
    mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 3*H/1024),hp]

/-- The second derivative bound at a target for an entire rectangle of
directions. The forcing uses the Hessian of the actual physical step on
tangents of the incoming graph. -/
theorem hessian_pullback_step {q q' : Plane → Plane} {b : Plane} {F : Plane × ℝ → Plane}
    {A H ν h E C B M : ℝ} (g : TargetChart q b) (k : TargetChart q' b)
    (law : CellTransport F g k) (Ap : 0 < A) (hp : 0 ≤ H) (h1 : H ≤ 1)
    (νp : 0 ≤ ν) (ep : 0 ≤ E*h)
    (lower : 1/2 ≤ horizontalColumn F g (1,0)) (near : |horizontalColumn F g (1,0)-1| ≤ H/4096)
    (shear : |horizontalColumn F g (0,1)| ≤ A*(H/4096))
    (slope : |fderiv ℝ g.height (target q b) (1,0)| ≤ C)
    (det : |fderiv ℝ g.height (target q b) (0,1)| ≤ B*ν)
    (slope' : |fderiv ℝ k.height (target q' b) (1,0)| ≤ C)
    (stage : ∀ v : Plane × ℝ, ‖secondVariation F (q b,b.2) v v‖ ≤ E*h*(max ‖v.1‖ |ν*v.2|)^2)
    (source : ∀ u : Plane, |u.1| ≤ A → |u.2| ≤ 1 → |secondVariation g.height (target q b) u u| ≤ M)
    (v : Plane) (vx : |v.1| ≤ A) (vl : |v.2| ≤ 1) :
    |secondVariation k.height (target q' b) v v| ≤ |normalMultiplier F q k*(hessianStretch H)^2| *M+
      (1+C)*(E*h)*(2*(1+C)*A+(1+B)*ν)^2 := by
  let D := horizontalColumn F g (1,0)
  let Q := horizontalColumn F g (0,1)
  let s := hessianStretch H
  let u : Plane := ((v.1-Q*v.2)/D,v.2)
  let G := fderiv ℝ g.height (target q b)
  let K := fderiv ℝ k.height (target q' b)
  let μ := normalMultiplier F q k
  let t : Plane × ℝ := ((u.1,G u),u.2)
  let Z := secondVariation F (q b,b.2) t t
  have cp := (abs_nonneg _).trans slope
  have sp : 0 < s := by dsimp [s,hessianStretch]; positivity
  have s1 : 1 ≤ s := by dsimp [s,hessianStretch]; linarith
  have x := pull_direction Ap hp lower near shear vx vl
  have ux : |u.1| ≤ 2*A := x.trans (mul_le_mul_of_nonneg_right
    (by dsimp [hessianStretch]; linarith only [h1] : hessianStretch H ≤ 2) Ap.le)
  have dp : 0 < D := by linarith only [lower]
  have hit : (horizontalColumn F g u,u.2) = v := by
    refine Prod.ext ?_ rfl
    rw [horizontal_split]
    change (v.1-Q*v.2)/D*D+v.2*Q = v.1
    rw [div_mul_cancel₀ _ dp.ne']; ring
  have eq := law.2 u u
  change secondVariation k.height (target q' b) (horizontalColumn F g u,u.2) (horizontalColumn F g u,u.2) =
    μ*secondVariation g.height (target q b) u u+Z.2-K (1,0)*Z.1 at eq
  rw [hit] at eq
  let u₀ := s⁻¹ • u
  have applySeed : |secondVariation g.height (target q b) u₀ u₀| ≤ M := by
    apply source <;> change |s⁻¹*_| ≤ _ <;> rw [abs_mul,abs_inv,abs_of_pos sp,← div_eq_inv_mul,div_le_iff₀ sp]
    · linarith only [x]
    · simpa only [one_mul] using (vl.trans s1)
  have normal : |μ*secondVariation g.height (target q b) u u| ≤ |μ*s^2| *M := by
    conv_lhs => rw [show u = s • u₀ by simp [u₀,smul_smul,sp.ne']]
    simp only [SecondVariation.apply_eq,map_smul,smul_apply,smul_eq_mul] at applySeed ⊢
    let val := fderiv ℝ (fderiv ℝ g.height) (target q b) u₀ u₀
    rw [show μ*(s*(s*val)) = (μ*s^2)*val by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left applySeed (abs_nonneg _)
  have decomp : G u = u.1*G (1,0)+u.2*G (0,1) := by
    conv_lhs => rw [show u = u.1 • ((1,0):Plane)+u.2 • ((0,1):Plane) by ext <;> simp,map_add,map_smul,map_smul]
    rfl
  have bv := (abs_nonneg _).trans det
  let size := 2*(1+C)*A+(1+B)*ν
  have y : |G u| ≤ size := by
    rw [decomp]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    dsimp only [size]
    nlinarith only [mul_le_mul ux slope (abs_nonneg _) (by positivity),
      mul_le_mul vl det (abs_nonneg _) zero_le_one,Ap.le,νp]
  have size_t : max ‖t.1‖ |ν*t.2| ≤ size := by
    apply max_le
    · apply norm_prod_le_iff.mpr
      exact ⟨ux.trans (by dsimp only [size]; nlinarith only [mul_nonneg cp Ap.le,bv,νp]),y⟩
    · rw [abs_mul,abs_of_nonneg νp]
      apply (mul_le_of_le_one_right νp vl).trans
      dsimp only [size]; nlinarith only [mul_nonneg cp Ap.le,bv,Ap.le]
  have nonneg : 0 ≤ max ‖t.1‖ |ν*t.2| := (norm_nonneg _).trans (le_max_left ..)
  have Zb := (stage t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg size_t 2) ep)
  have fin : |Z.2-K (1,0)*Z.1| ≤ (1+C)*(E*h)*size^2 := by
    apply (abs_sub ..).trans
    rw [abs_mul]
    exact (add_le_add ((norm_snd_le Z).trans Zb)
      (mul_le_mul slope' ((norm_fst_le Z).trans Zb) (abs_nonneg _) cp)).trans_eq (by ring)
  rw [eq,add_sub_assoc]
  exact (abs_add_le ..).trans (add_le_add normal fin)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

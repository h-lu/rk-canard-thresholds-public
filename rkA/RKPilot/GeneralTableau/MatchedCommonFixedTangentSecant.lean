module
public import RKPilot.GeneralTableau.MatchedCommonJointMapDerivative
public import RKPilot.GeneralTableau.MatchedCommonC1FixedPoint

/-! A secant of the actual invariant tangent. Subtract the two
invariance identities at their actual inverse sources, use the
normal multiplier of the first target and the inverse base
derivative of the second. The derivative-Lipschitz estimate sees
two factors of the sharp inverse distortion, not just one. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 4000000 in
theorem numerical_fixed_tangent_secant {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {β q ℓ C h : ℝ} (βp : 0<β) (q0 : 0≤q) (ℓ1 : 1≤ℓ) (C0 : 0≤C) (h0 : 0≤h)
    (sr : ContDiff ℝ 1 S) (ir : ContDiff ℝ 1 σ)
    (slope : ∀ z u, |S z-S u|≤ℓ*‖z-u‖)
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (tang : numericalInvariantTangent P S (fderiv ℝ S))
    (reg : ∀ z, DifferentiableAt ℝ P (z,S z))
    (lower : ∀ z u, β*‖σ z-σ u‖≤‖z-u‖)
    (mult : ∀ z, |numericalFixedTargetMultiplier P S σ z|≤q)
    (md : ∀ z u, ‖fderiv ℝ P (z,S z)-fderiv ℝ P (u,S u)‖≤C*h*‖((z,S z):State)-(u,S u)‖) :
    ∀ z u, β*‖fderiv ℝ S z-fderiv ℝ S u‖≤
      q*‖fderiv ℝ S (σ z)-fderiv ℝ S (σ u)‖+(1+ℓ)*C*ℓ^2*h*‖σ z-σ u‖ := by
  let H := fderiv ℝ S
  let T := numericalGraphBase P S
  let J := fun z=>graphPlane (H (σ z))
  let G := fun z=>fderiv ℝ P (σ z,S (σ z))
  let X := ContinuousLinearMap.fst ℝ Plane ℝ
  let Y := ContinuousLinearMap.snd ℝ Plane ℝ
  let N := fun z=>Y-(H z).comp X
  let A := fun z=>X.comp ((G z).comp (J z))
  have ℓ0 := zero_le_one.trans ℓ1
  have slip : LipschitzWith ⟨ℓ,ℓ0⟩ S := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
    exact slope z u
  have hb (z : Plane) : ‖H z‖≤ℓ := norm_fderiv_le_of_lipschitz ℝ slip
  have jb (z : Plane) : ‖J z‖≤ℓ := by
    apply ContinuousLinearMap.opNorm_le_bound _ ℓ0
    intro v
    change ‖(v,H (σ z) v)‖≤_
    rw [norm_prod_le_iff]
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) ℓ1,(H (σ z)).le_of_opNorm_le (hb (σ z)) v⟩
  have nb (z : Plane) : ‖N z‖≤1+ℓ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖v.2-H z v.1‖≤_
    calc _≤‖v.2‖+‖H z v.1‖ := norm_sub_le ..
      _≤‖v‖+ℓ*‖v‖ := add_le_add (norm_snd_le _) (((H z).le_of_opNorm_le (hb z) _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le v) ℓ0))
      _=_ := by ring
  have kill (z : Plane) : (N z).comp ((G z).comp (J z))=0 := by
    have a := tang (σ z)
    rw [show numericalGraphBase P S (σ z)=z from right z] at a
    rw [(reg (σ z)).hasFDerivAt.fst.fderiv,(reg (σ z)).hasFDerivAt.snd.fderiv] at a
    apply ContinuousLinearMap.ext
    intro v
    have e := congrArg (fun M : Plane→L[ℝ] ℝ=>M v) a
    change Y (G z (J z v))=H z (X (G z (J z v))) at e
    change Y (G z (J z v))-H z (X (G z (J z v)))=0
    linarith only [e]
  have read : numericalGraphHeight P S σ=S := by
    funext z
    rw [numericalGraphHeight,fixed (σ z)]
    exact congrArg S (right z)
  have nm (z : Plane) : |N z (G z verticalUnit)|≤q := by
    have a := mult z
    rw [numericalFixedTargetMultiplier,read] at a
    exact a
  have ar (z : Plane) : HasFDerivAt T (A z) (σ z) := by
    have j : HasFDerivAt (fun u : Plane=>(u,S u)) (J z) (σ z) :=
      (hasFDerivAt_id (σ z)).prodMk ((sr.differentiable (by decide) (σ z)).hasFDerivAt)
    exact ((reg (σ z)).hasFDerivAt.comp (σ z) j).fst
  have inv (z : Plane) : (A z).comp (fderiv ℝ σ z)=ContinuousLinearMap.id ℝ Plane := by
    have d := (ar z).comp z ((ir.differentiable (by decide) z).hasFDerivAt)
    exact d.unique ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall right))
  have ilip : LipschitzWith ⟨1/β,by positivity⟩ σ :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [dist_eq_norm,dist_eq_norm]
      have a := lower z u
      change ‖σ z-σ u‖≤(1/β)*‖z-u‖
      rw [show 1/β*‖z-u‖=‖z-u‖/β by ring,le_div_iff₀ βp]
      simpa only [mul_comm] using a
  have ib (z : Plane) : ‖fderiv ℝ σ z‖≤1/β := norm_fderiv_le_of_lipschitz ℝ ilip
  intro z u
  let M := (N z).comp ((G z).comp (J z-J u))
  let V := (N z).comp ((G z-G u).comp (J u))
  have diff : (H z-H u).comp (A u)=M+V := by
    apply ContinuousLinearMap.ext
    intro v
    have a := congrArg (fun L : Plane→L[ℝ] ℝ=>L v) (kill z)
    have b := congrArg (fun L : Plane→L[ℝ] ℝ=>L v) (kill u)
    change N z (G z (J z v))=0 at a
    change N u (G u (J u v))=0 at b
    change (H z-H u) (X (G u (J u v)))=
      N z (G z ((J z-J u) v))+N z ((G z-G u) (J u v))
    simp only [sub_apply,map_sub,a,zero_sub]
    change Y (G u (J u v))-H u (X (G u (J u v)))=0 at b
    have e : N z (G u (J u v))=Y (G u (J u v))-H z (X (G u (J u v))) := rfl
    linarith only [b,e]
  have mb : ‖M‖≤q*‖H (σ z)-H (σ u)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have e : (J z-J u) v=((H (σ z)-H (σ u)) v) • verticalUnit := by
      apply Prod.ext
      · change v-v=((H (σ z)-H (σ u)) v) • (0:Plane)
        rw [sub_self,smul_zero]
      · change H (σ z) v-H (σ u) v=((H (σ z)-H (σ u)) v)*1
        rw [mul_one]; rfl
    change ‖N z (G z ((J z-J u) v))‖≤_
    rw [e,map_smul,map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _≤(‖H (σ z)-H (σ u)‖*‖v‖)*q :=
        mul_le_mul (by simpa only [Real.norm_eq_abs] using (H (σ z)-H (σ u)).le_opNorm v)
          (nm z) (abs_nonneg _) (by positivity)
      _=_ := by ring
  have vb : ‖V‖≤(1+ℓ)*C*ℓ^2*h*‖σ z-σ u‖ := by
    have gd : ‖G z-G u‖≤C*h*(ℓ*‖σ z-σ u‖) :=
      (md (σ z) (σ u)).trans (mul_le_mul_of_nonneg_left
        (numerical_graph_lift_lip ℓ1 slope (σ z) (σ u)) (by positivity))
    calc _≤‖N z‖*‖(G z-G u).comp (J u)‖ := ContinuousLinearMap.opNorm_comp_le ..
      _≤(1+ℓ)*(‖G z-G u‖*‖J u‖) :=
        mul_le_mul (nb z) (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _) (by positivity)
      _≤(1+ℓ)*((C*h*(ℓ*‖σ z-σ u‖))*ℓ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul gd (jb u) (norm_nonneg _) (by positivity)) (by positivity)
      _=_ := by ring
  have eq : H z-H u=(M+V).comp (fderiv ℝ σ u) := by
    rw [←diff,ContinuousLinearMap.comp_assoc,inv u,ContinuousLinearMap.comp_id]
  have b : ‖H z-H u‖≤
      (q*‖H (σ z)-H (σ u)‖+(1+ℓ)*C*ℓ^2*h*‖σ z-σ u‖)*(1/β) := by
    rw [eq]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul ((norm_add_le ..).trans (add_le_add mb vb)) (ib u) (norm_nonneg _) (by positivity))
  rw [mul_comm β]
  apply (le_div_iff₀ βp).mp
  exact b.trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- Two inverse factors in the tangent secant consume only
O(hν) of the normal O(h) deficit. Absorb the real O(h)
coefficient variation; the bounded initial tangent is enough,
with no assumption of a Lipschitz derivative. -/
theorem numerical_tangent_secant_absorb {S : Plane→ℝ} {σ : Plane→Plane}
    {β q ℓ F h lam : ℝ} (hp : 0<h) (lamp : 0<lam)
    (βp : 0<β) (β1 : β≤1) (q0 : 0≤q) (F0 : 0≤F) (ℓ0 : 0≤ℓ)
    (gap : lam*h≤β^2-q)
    (bound : ∀ z, ‖fderiv ℝ S z‖≤ℓ)
    (lower : ∀ z u, β*‖σ z-σ u‖≤‖z-u‖)
    (step : ∀ z u, β*‖fderiv ℝ S z-fderiv ℝ S u‖≤
      q*‖fderiv ℝ S (σ z)-fderiv ℝ S (σ u)‖+F*h*‖σ z-σ u‖) :
    ∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤(F/lam)*‖z-u‖ := by
  let H := fderiv ℝ S
  let M := F/lam
  let c := q/β
  have M0 : 0≤M := by unfold M; positivity
  have c0 : 0≤c := by unfold c; positivity
  have c1 : c<1 := by
    have g := mul_pos lamp hp
    have b := mul_le_mul_of_nonneg_left β1 βp.le
    exact (div_lt_one βp).mpr (by nlinarith only [gap,g,b])
  have budget : q*M+F*h≤M*β^2 := by
    have e := mul_le_mul_of_nonneg_left gap M0
    have a : M*lam=F := div_mul_cancel₀ F lamp.ne'
    nlinarith only [e, congrArg (fun t : ℝ => t*h) a]
  have iter (n : ℕ) : ∀ z u, ‖H z-H u‖≤M*‖z-u‖+c^n*(2*ℓ) := by
    induction n with
    | zero =>
      intro z u
      have a := (norm_sub_le (H z) (H u)).trans (add_le_add (bound z) (bound u))
      rw [pow_zero,one_mul]
      linarith only [a,mul_nonneg M0 (norm_nonneg (z-u))]
    | succ n ih =>
      intro z u
      have a := step z u
      have b := mul_le_mul_of_nonneg_left (ih (σ z) (σ u)) q0
      have l := mul_le_mul_of_nonneg_left (lower z u) (mul_nonneg M0 βp.le)
      have e := mul_le_mul_of_nonneg_right budget (norm_nonneg (σ z-σ u))
      have eq : β*(c^(n+1)*(2*ℓ))=q*(c^n*(2*ℓ)) := by
        rw [pow_succ]
        have v : β*c=q := by unfold c; field_simp
        linear_combination (c^n*(2*ℓ))*v
      have fin : β*‖H z-H u‖≤β*(M*‖z-u‖+c^(n+1)*(2*ℓ)) := by
        nlinarith only [a,b,l,e,eq]
      exact le_of_mul_le_mul_left fin βp
  intro z u
  by_contra! bad
  let ε := ‖H z-H u‖-M*‖z-u‖
  have ep : 0<ε := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos ep (show 0<1+2*ℓ by linarith)) c1
  have e := (lt_div_iff₀ (show 0<1+2*ℓ by linarith)).mp hn
  have b := iter n z u
  linarith only [b,e,pow_nonneg c0 n,show ε=‖H z-H u‖-M*‖z-u‖ by rfl]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

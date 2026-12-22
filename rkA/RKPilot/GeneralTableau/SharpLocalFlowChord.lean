module
public import RKPilot.GeneralTableau.SharpLocalPrefix

/-! Spatial differentiation on the actual continuous comparison graph.
In the cross term the difference of the two slopes must cost H,
including the first-radius correction. A value-only slope estimate
does not give this extra H. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical FlowLimit CoupledTransport.SelectedWing
noncomputable section

theorem canonical_field_derivative (q : Plane) :
    HasFDerivAt canonicalField (canonicalJacobian q.1) q := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)
  have d := ((x.pow 2).sub y).prodMk x
  convert d using 1
  · funext u
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    rw [canonicalJacobian_apply]
    ext <;> simp

theorem first_field_derivative {ρ : Radii} (J : Data ρ) (L : ℝ) (q : Plane) :
    HasFDerivAt (firstRadiusField J L) (foldJacobian J L q.1 q.2) q := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)
  have a := (((x.pow 3).const_mul (J.1 0)).add ((x.mul y).const_mul (J.1 1))).add
    (x.const_mul (J.1 2)) |>.add ((x.const_mul (J.1 3)).mul_const L)
  have b := (((hasFDerivAt_const (-L) q).add ((x.pow 2).const_mul (J.1 4))).add (y.const_mul (J.1 5))).add
    (hasFDerivAt_const (J.1 6) q)
  convert a.prodMk b using 1
  · funext u
    ext <;> simp [firstRadiusField]; ring
  · apply ContinuousLinearMap.ext
    intro v
    rw [foldJacobian,linearMatrix_apply]
    ext <;> simp <;> ring

/-- Identify the Jacobian used in the stage Taylor expansion with a
true derivative of the original field on the core. -/
theorem actual_stage_jacobian_derivative {ρ : Radii} {J : Data ρ} {w : Wing}
    {r L P C : ℝ} (jet : LocalRemainderJet (scaledFoldRemainder J w r L) P C)
    {q : Plane} (hq : ‖q‖≤P) :
    HasFDerivAt (scaledRates J w r L) (actualStageJacobian J w r L q) q := by
  obtain ⟨D,D₂,bd⟩ := jet.data
  have d := (bd q hq).2.1
  have eq : scaledRates J w r L =
      fun v => canonicalField v+(outward w*r) • firstRadiusField J L v+scaledFoldRemainder J w r L v := by
    funext v
    unfold scaledFoldRemainder
    abel
  rw [eq,actualStageJacobian,d.fderiv]
  exact ((canonical_field_derivative q).add ((first_field_derivative J L q).const_smul (outward w*r))).add d

def flowCurvature (F : Plane → Plane) (D : Plane → Plane →L[ℝ] Plane)
    (u p : ℝ → ℝ) (z : ℝ) : ℝ :=
  let q := (z,u z)
  let g := D q (1,p z)
  (g.2-p z*g.1)/(F q).1

/-- The actual slope has the spatial derivative given by
differentiating the tangency equation once. No extension across zero
is required: all derivatives here are within the same cell. -/
theorem actual_slope_derivative {I : Set ℝ} {u p : ℝ → ℝ}
    {F : Plane → Plane} {D : Plane → Plane →L[ℝ] Plane}
    {z : ℝ} (hz : z ∈ I)
    (der : ∀ x ∈ I, HasDerivWithinAt u (p x) I x)
    (field : ∀ x ∈ I, HasFDerivAt F (D (x,u x)) (x,u x))
    (tangent : ∀ x ∈ I, (F (x,u x)).2=p x*(F (x,u x)).1)
    (fast : ∀ x ∈ I, 0<(F (x,u x)).1) :
    HasDerivWithinAt p (flowCurvature F D u p z) I z := by
  let q := fun x : ℝ => ((x,u x):Plane)
  have d : HasDerivWithinAt q (1,p z) I z :=
    ((hasDerivAt_id' z).hasDerivWithinAt).prodMk (der z hz)
  have rate : HasDerivWithinAt (fun x => F (q x)) (D (q z) (1,p z)) I z :=
    (field z hz).comp_hasDerivWithinAt z d
  have f : HasDerivWithinAt (fun x => (F (q x)).1) (D (q z) (1,p z)).1 I z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z rate
  have g : HasDerivWithinAt (fun x => (F (q x)).2) (D (q z) (1,p z)).2 I z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z rate
  have e := g.div f (fast z hz).ne' 
  have pval (x : ℝ) (hx : x ∈ I) : (F (q x)).2/(F (q x)).1=p x := by
    rw [show (F (q x)).2=p x*(F (q x)).1 from tangent x hx]
    exact mul_div_cancel_right₀ _ (fast x hx).ne'
  have Fz := tangent z hz
  have g : ((D (q z) (1,p z)).2*(F (q z)).1-(F (q z)).2*(D (q z) (1,p z)).1)/(F (q z)).1^2 =
      flowCurvature F D u p z := by
    unfold flowCurvature
    change _=((D (q z) (1,p z)).2-p z*(D (q z) (1,p z)).1)/(F (q z)).1
    rw [show (F (q z)).2=p z*(F (q z)).1 from Fz]
    field_simp [(fast z hz).ne']
  rw [g] at e
  exact e.congr (fun x hx => (pval x hx).symm) (pval z hz).symm

/-- Quantitative leading curvature on the actual slope equation.
The exact canonical column applied to (1,2z) equals (0,1). -/
theorem flow_curvature_model {F : Plane → Plane} {D : Plane → Plane →L[ℝ] Plane}
    {u p : ℝ → ℝ} {z r S : ℝ} (rp : 0<r) (S1 : 1≤S)
    (pb : |p z|≤S) (pjet : |p z-2*z|≤S*r)
    (Alo : (1/8:ℝ)≤(F (z,u z)).1) (Ajet : |(F (z,u z)).1-1/2|≤S*r)
    (D0b : ‖canonicalJacobian z‖≤S) (Dj : ‖D (z,u z)-canonicalJacobian z‖≤S*r) :
    |flowCurvature F D u p z-2|≤8*(2*S^2+2*S^3+2*S)*r := by
  let v : Plane := (1,p z)
  let v₀ : Plane := (1,2*z)
  let g := D (z,u z) v
  let A := (F (z,u z)).1
  have ap : 0<A := (by norm_num : 0<(1/8:ℝ)).trans_le Alo
  have S0 := zero_le_one.trans S1
  have vb : ‖v‖≤S := by unfold v; rw [norm_prod_le_iff]; exact ⟨by simpa using S1,pb⟩
  have dv : ‖v-v₀‖≤S*r := by
    change max |(1:ℝ)-1| |p z-2*z|≤_
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    exact pjet
  have g0 : canonicalJacobian z v₀=(0,1) := by unfold v₀; rw [canonicalJacobian_apply]; ext <;> norm_num
  have g1 : ‖g-((0,1):Plane)‖≤2*S^2*r := by
    rw [← g0]
    exact (linear_apply_difference v v₀).trans (by
      have a := mul_le_mul Dj vb (norm_nonneg _) (by positivity)
      have b := mul_le_mul D0b dv (norm_nonneg _) S0
      nlinarith only [a,b])
  have x : |g.1|≤2*S^2*r := (by
    have e := (norm_fst_le _).trans g1
    change |g.1-0|≤_ at e
    simpa only [sub_zero] using e)
  have y : |g.2-1|≤2*S^2*r := (norm_snd_le _).trans g1
  have e : flowCurvature F D u p z-2=(g.2-1-p z*g.1-2*(A-1/2))/A := by
    unfold flowCurvature
    change (g.2-p z*g.1)/A-2=_
    field_simp [ap.ne']; ring
  rw [e,abs_div,abs_of_pos ap]
  apply (div_le_iff₀ ap).mpr
  have a := abs_sub (g.2-1-p z*g.1) (2*(A-1/2))
  rw [abs_mul,show |(2:ℝ)|=2 by norm_num] at a
  have b := abs_sub (g.2-1) (p z*g.1)
  rw [abs_mul] at b
  have c := mul_le_mul pb x (abs_nonneg _) S0
  have d := mul_le_mul_of_nonneg_right Alo (show 0≤8*(2*S^2+2*S^3+2*S)*r by positivity)
  change _ ≤ _ at Ajet
  nlinarith only [a,b,c,d,y,Ajet]

/-- On a closed actual cell, curvature control gives the slope
increment error at order H r. This is the factor needed for the
cross term; a slope-value error alone would lose an H. -/
theorem flow_slope_increment {t s r H S C : ℝ} {p g : ℝ → ℝ}
    (rp : 0<r) (_Hp : 0<H) (C0 : 0≤C) (_S0 : 0≤S) (ts : t≤s)
    (mesh : s-t≤3*H) (meshJet : |s-t-H/2|≤S*H*r)
    (der : ∀ z∈Icc t s, HasDerivWithinAt p (g z) (Icc t s) z)
    (est : ∀ z∈Icc t s, |g z-2|≤C*r) :
    |p s-p t-H|≤(3*C+2*S)*H*r := by
  let f := fun z => p z-2*z
  have d (z : ℝ) (hz : z∈Icc t s) : HasDerivWithinAt f (g z-2) (Icc t s) z := by
    simpa only [f,mul_one] using (der z hz).fun_sub ((hasDerivAt_id' z).const_mul (2:ℝ)).hasDerivWithinAt
  have a := (convex_Icc t s).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (d z hz).hasFDerivWithinAt)
    (fun z hz => by simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using est z hz)
    (x := t) (y := s) ⟨le_rfl,ts⟩ ⟨ts,le_rfl⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ts)] at a
  have b : |p s-p t-2*(s-t)|≤C*r*(s-t) := by
    have eq : p s-p t-2*(s-t)=f s-f t := by unfold f; ring
    rw [eq]
    exact a
  rw [show p s-p t-H=(p s-p t-2*(s-t))+2*(s-t-H/2) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
  nlinarith only [b,mul_le_mul_of_nonneg_left mesh (mul_nonneg C0 rp.le),
    mul_le_mul_of_nonneg_left meshJet (by norm_num : (0:ℝ)≤2)]

/-- The actual flow-chord polynomial coefficient. This lemma
identifies the exact term to be proved small for the actual tangent
graph, rather than assigning a value remainder to a polynomial wing. -/
theorem first_profile_chord {ρ : Radii} (J : Data ρ) (w : Wing) (r t s : ℝ) :
    let u := fun z => foldParabola z+r*radiusGraphJet J w z
    let p := fun z => 2*z+r*radiusGraphJetSlope J w z
    u s-u t-(s-t)/2*(p t+p s) =
      -outward w*r*(J.1 0+J.1 1)*(s-t)^3/2 := by
  dsimp [foldParabola,radiusGraphJet,radiusGraphJetSlope]
  ring

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp

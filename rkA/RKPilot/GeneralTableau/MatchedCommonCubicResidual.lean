module
public import RKPilot.GeneralTableau.MatchedCommonPhysicalCubic
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! Cubic value residual of the actual R08 common step. Projection
into normal coordinates and reading at the output point keep the
common h³ν factor. No existence of a numerical inverse-base map is
assumed or concluded in this value estimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def sourceRemainderBudget (E B X K F C : ℝ) : ℝ :=
  (1+2*X+B)*E+C*(F+K)+B*(K+C)*C

private theorem jet_first_order_normal {Sf : Plane→ℝ} {B : ℝ} (B0 : 0≤B)
    (jet : boundedJointJet 6 B Sf) (z u d : Plane) :
    |Sf (u+d)-Sf u-fderiv ℝ Sf z d|≤B*(‖u-z‖+‖d‖)*‖d‖ := by
  have reg := jet.1.differentiable (by decide)
  have lip (x y : Plane) : ‖fderiv ℝ Sf y-fderiv ℝ Sf x‖≤B*‖y-x‖ :=
    (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => (jet.1.fderiv_right (m:=5) (by decide)).differentiable (by decide) p)
      (fun p _ => by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact jet.2 p 2 (by decide))
      (mem_univ x) (mem_univ y)
  have e := NumericRoot.vector_quadratic_remainder (V:=Sf) (convex_univ : Convex ℝ univ) B0
    (fun p _=>(reg p).hasFDerivAt.hasFDerivWithinAt)
    (fun x _ y _=>lip x y) (mem_univ u) (mem_univ (u+d))
  rw [add_sub_cancel_left,Real.norm_eq_abs] at e
  have e' := (ContinuousLinearMap.le_opNorm (fderiv ℝ Sf u-fderiv ℝ Sf z) d).trans
    (mul_le_mul_of_nonneg_right (lip z u) (norm_nonneg d))
  rw [sub_apply,Real.norm_eq_abs] at e'
  have eq : Sf (u+d)-Sf u-fderiv ℝ Sf z d =
      (Sf (u+d)-Sf u-fderiv ℝ Sf u d)+(fderiv ℝ Sf u d-fderiv ℝ Sf z d) := by ring
  rw [eq]
  exact (abs_add_le ..).trans ((add_le_add e e').trans_eq (by ring))

/-- Algebra of the actual physical height division. The term involving
the displaced graph argument uses a joint second derivative bound,
not a value-only replacement of S at the input. -/
theorem masked_divided_residual_expansion {Sf : Plane→ℝ} {ν h a b χ E B X K F C : ℝ}
    {z u out : Plane} (νp : 0<ν) (ν1 : ν≤1) (hp : 0<h) (h1 : h≤1)
    (_E0 : 0≤E) (B0 : 0≤B) (X0 : 0≤X) (K0 : 0≤K) (_F0 : 0≤F) (C0 : 0≤C)
    (jet : boundedJointJet 6 B Sf) (mask : χ∈Icc 0 1)
    (zx : |z.1|≤X) (uz : ‖u-z‖≤K*h) (oz : |out.1-z.1|≤F*h)
    (base : |χ*(out.1-u.1)|≤C*h^3*ν^2)
    (phy : ‖out-((u.1,u.1^2+ν*Sf u):Plane)-(h^3*ν^2) • ((a,b):Plane)‖≤E*h^4*ν^2) :
    let d : Plane := (χ*(out.1-u.1),0)
    let P : State := (u+d,Sf u+χ*((out.2-out.1^2)/ν-Sf u))
    |P.2-Sf P.1-h^3*ν*(χ*(b-(2*z.1+ν*axisPartial (1,0) Sf z)*a))|≤
      sourceRemainderBudget E B X K F C*h^4*ν := by
  let p : Plane := (u.1,u.1^2+ν*Sf u)
  let dx := out.1-u.1
  let dy := out.2-p.2
  let d : Plane := (χ*dx,0)
  let v := u+d
  let sx := axisPartial (1,0) Sf z
  let T := Sf v-Sf u-fderiv ℝ Sf z d
  let Q := 2*z.1+ν*sx
  let e₁ := dx-h^3*ν^2*a
  let e₂ := dy-h^3*ν^2*b
  let C' := C*h^3*ν^2
  have C'0 : 0≤C' := by positivity
  have sbd : |sx|≤B := by
    have a := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) jet
    simpa [sx,norm_iteratedFDeriv_zero] using a.2 z 0 (by decide)
  have e1 : |e₁|≤E*h^4*ν^2 := (norm_fst_le (out-p-(h^3*ν^2) • ((a,b):Plane))).trans phy
  have e2 : |e₂|≤E*h^4*ν^2 := (norm_snd_le (out-p-(h^3*ν^2) • ((a,b):Plane))).trans phy
  have dnorm : ‖d‖=|χ*dx| := by
    change max |χ*dx| |(0:ℝ)|=_
    rw [abs_zero,max_eq_left (abs_nonneg _)]
  have dsmall : ‖d‖≤C' := by rw [dnorm]; exact base
  have νsq : ν^2≤ν := by nlinarith only [mul_le_mul_of_nonneg_left ν1 νp.le]
  have hs : h^3≤h := by
    calc h^3=h*h^2 := by ring
      _≤h*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp.le h1) hp.le
      _=_ := mul_one _
  have dlin : ‖d‖≤C*h := dsmall.trans (by
    dsimp [C']
    calc C*h^3*ν^2≤C*h*ν^2 := by gcongr
      _≤C*h*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ νp.le ν1) (by positivity)
      _=_ := mul_one _)
  have terr : |T|≤B*(K+C)*C*h^4*ν := by
    have t := jet_first_order_normal B0 jet z u d
    change |T|≤_ at t
    calc _≤B*(‖u-z‖+‖d‖)*‖d‖ := t
      _≤B*(K*h+C*h)*C' := by gcongr
      _=B*(K+C)*C*h^4*ν^2 := by dsimp [C']; ring
      _≤B*(K+C)*C*h^4*ν := mul_le_mul_of_nonneg_left νsq (by positivity)
  have Qbd : |Q|≤2*X+B := by
    dsimp [Q]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left zx (by norm_num)
    · rw [abs_mul,abs_of_pos νp]
      exact (mul_le_mul ν1 sbd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have xbd : |out.1+u.1-2*z.1|≤(F+K)*h := by
    rw [show out.1+u.1-2*z.1=(out.1-z.1)+(u.1-z.1) by ring]
    exact (abs_add_le ..).trans ((add_le_add oz ((norm_fst_le (u-z)).trans uz)).trans_eq (by ring))
  have term1 : |χ*(e₂-Q*e₁)/ν|≤(1+2*X+B)*E*h^4*ν := by
    rw [abs_div,abs_mul,abs_of_nonneg mask.1,abs_of_pos νp]
    apply (div_le_iff₀ νp).mpr
    have t : |e₂-Q*e₁|≤E*h^4*ν^2+(2*X+B)*(E*h^4*ν^2) :=
      (abs_sub ..).trans (add_le_add e2 (by rw [abs_mul]; exact mul_le_mul Qbd e1 (abs_nonneg _) (by positivity)))
    calc χ*|e₂-Q*e₁|≤1*(E*h^4*ν^2+(2*X+B)*(E*h^4*ν^2)) :=
          mul_le_mul mask.2 t (abs_nonneg _) zero_le_one
      _=_ := by ring
  have term2 : |χ*dx*(out.1+u.1-2*z.1)/ν|≤C*(F+K)*h^4*ν := by
    rw [abs_div,abs_mul,abs_of_pos νp]
    apply (div_le_iff₀ νp).mpr
    exact (mul_le_mul base xbd (abs_nonneg _) C'0).trans_eq (by ring)
  have eval : fderiv ℝ Sf z d=χ*dx*sx := by
    rw [show d=(χ*dx) • ((1,0):Plane) by ext <;> simp [d],map_smul,smul_eq_mul]
    rfl
  have eq : Sf u+χ*((out.2-out.1^2)/ν-Sf u)-Sf v-
      h^3*ν*(χ*(b-Q*a)) =
      χ*(e₂-Q*e₁)/ν-χ*dx*(out.1+u.1-2*z.1)/ν-T := by
    dsimp only [e₁,e₂,T,Q,dy,dx,p]
    rw [eval]
    dsimp only [dx,Q]
    field_simp [νp.ne']
    ring
  change |Sf u+χ*((out.2-out.1^2)/ν-Sf u)-Sf v-h^3*ν*(χ*(b-Q*a))|≤_
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add term1 term2)) terr).trans_eq (by
    unfold sourceRemainderBudget; ring))

/-- Value expansion of the actual common step. It uses the physical
cubic remainder on its continued RK branch and the original R08
bound for the *actual* masked base displacement. -/
theorem common_reference_residual_expansion {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {w : Wing} {φ : ℝ→ℝ} {m d r H K B C E F : ℝ}
    {buf : CompletionBuffer U w m} {κ : ℝ} {Sf : Plane→ℝ} {g : Plane→ℝ→Plane}
    (valid : U.valid) (ms : m≤U.δ/512) (rp : 0<r) (r1 : r≤1)
    (K0 : 0≤K) (B0 : 0≤B) (C0 : 0≤C) (E0 : 0≤E) (F0 : 0≤F)
    (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (jet : boundedJointJet 6 B Sf)
    (paths : ReferenceTimePaths w (r^2) κ H K buf.χ₁ Sf g)
    {h : ℝ} (hh : h∈Ioc 0 H) (h1 : h≤1)
    (base : ∀ z, ‖(referenceIncrement T (canonicalDatum ρ) φ w d (r^2) h buf.χ₀ Sf g z).1‖≤C*h^3*r^4)
    (phy : ∀ z, buf.χ₀ z≠0 →
      let out := chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) (Sf z) z
      let u := g z h
      let p : Plane := (u.1,u.1^2+r^2*Sf u)
      let a := Cubic.alpha (oriented T w)
      let b := Cubic.beta (oriented T w)
      ‖out-p-(h^3*r^4) • ((w.sign^3*commonCubicX a b Sf z,w.sign^3*commonCubicY (r^2) b Sf z):Plane)‖≤E*h^4*r^4 ∧
      |out.1-z.1|≤h*F ∧ |out.1|≤3*U.δ ∧ |u.1|≤3*U.δ) :
    ∀ z, let P := referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h buf.χ₀ Sf g z
      let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) buf.χ₀ Sf
      |P.2-Sf P.1-h^3*r^2*R3 z|≤sourceRemainderBudget E B (3*U.δ) K F C*h^4*r^2 := by
  let ν := r^2
  have νp : 0<ν := sq_pos_of_pos rp
  have ν1 : ν≤1 := pow_le_one₀ rp.le r1
  have Hp : 0<H := hh.1.trans_le hh.2
  have ht : h∈Icc (-2*H) (2*H) := ⟨by linarith only [hh.1,Hp],by linarith only [hh.2,Hp]⟩
  have δp := valid.1
  dsimp only
  intro z
  by_cases hz : buf.χ₀ z=0
  · simp [referenceCommonStep,referenceIncrement,referenceTimeMap,commonCubicSource,hz]
    unfold sourceRemainderBudget
    positivity
  let u := g z h
  let out := chartOutput (oriented T w) (canonicalDatum ρ) φ d ν (w.sign*h) (Sf z) z
  let a := Cubic.alpha (oriented T w)
  let b := Cubic.beta (oriented T w)
  let χ := buf.χ₀ z
  have sameL : u.2=z.2 := paths.frozen z h ht
  have Δ := phy z hz
  have pf : φ out.1=out.1^2 := curve _ Δ.2.2.1
  have eqD : referenceIncrement T (canonicalDatum ρ) φ w d ν h buf.χ₀ Sf g z =
    ((χ*(out.1-u.1),0),χ*((out.2-out.1^2)/ν-Sf u)) := by
    unfold referenceIncrement originalMap dividedEndpoint dividedHeight referenceTimeMap
    change χ • (((out.1,z.2),(out.2-φ out.1)/ν)-(u,Sf u))=_
    rw [pf,←sameL]
    apply Prod.ext
    · apply Prod.ext <;> simp [smul_eq_mul]
    · rfl
  have eqP : referenceCommonStep T (canonicalDatum ρ) φ w d ν h buf.χ₀ Sf g z =
      (u+(χ*(out.1-u.1),0),Sf u+χ*((out.2-out.1^2)/ν-Sf u)) := by
    unfold referenceCommonStep
    rw [eqD]
    rfl
  have bd := base z
  rw [eqD] at bd
  have bas : |χ*(out.1-u.1)|≤C*h^3*ν^2 := by
    have e := norm_fst_le ((χ*(out.1-u.1),0):Plane)
    exact (e.trans bd).trans_eq (by dsimp [ν]; ring)
  have xb : |z.1|≤3*U.δ := by linarith only [(buf.support₀ z hz).1,ms,δp]
  have tr : ‖u-z‖≤K*h := by simpa [abs_of_pos hh.1] using paths.travel z h ht
  have vq : ‖out-((u.1,u.1^2+ν*Sf u):Plane)-
      (h^3*ν^2) • ((w.sign^3*commonCubicX a b Sf z,w.sign^3*commonCubicY ν b Sf z):Plane)‖≤E*h^4*ν^2 := by
    simpa [ν,show (r^2)^2=r^4 by ring] using Δ.1
  have v := masked_divided_residual_expansion (a:=w.sign^3*commonCubicX a b Sf z)
    (b:=w.sign^3*commonCubicY ν b Sf z) νp ν1 hh.1 h1 E0 B0 (by positivity : 0≤3*U.δ) K0 F0 C0
    jet (buf.range₀ z) xb tr (Δ.2.1.trans_eq (by ring)) bas vq
  rw [eqP]
  have ce : commonCubicSource w ν a b buf.χ₀ Sf z=
      χ*(w.sign^3*commonCubicY ν b Sf z-
        (2*z.1+ν*axisPartial (1,0) Sf z)*(w.sign^3*commonCubicX a b Sf z)) := by
    unfold commonCubicSource
    change χ*w.sign^3*_ = _
    ring
  change |Sf u+χ*((out.2-out.1^2)/ν-Sf u)-Sf (u+(χ*(out.1-u.1),0))-
    h^3*ν*commonCubicSource w ν a b buf.χ₀ Sf z|≤_
  rw [ce]
  exact v

/-- Reading the coefficient at the actual numerical output incurs
only one more power of h. This statement is at every actual image
of the reference step; it does not postulate a numerical inverse. -/
theorem reference_output_cubic_readback {Sf R3 : Plane→ℝ} {P : State} {u z : Plane}
    {ν h A MR C K : ℝ} (ν0 : 0≤ν) (ν1 : ν≤1) (hp : 0<h) (h1 : h≤1)
    (C0 : 0≤C) (MR0 : 0≤MR)
    (travel : ‖u-z‖≤K*h) (base : ‖P.1-u‖≤C*h^3*ν^2)
    (src : |P.2-Sf P.1-h^3*ν*R3 z|≤A*h^4*ν)
    (lip : ∀ x y, |R3 x-R3 y|≤MR*‖x-y‖) :
    |P.2-Sf P.1-h^3*ν*R3 P.1|≤(A+MR*(K+C))*h^4*ν := by
  have bd : ‖P.1-u‖≤C*h := base.trans (by
    calc C*h^3*ν^2≤C*h*ν^2 := by
            have e : h^3≤h := by
              calc h^3=h*h^2 := by ring
                _≤h*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp.le h1) hp.le
                _=_ := mul_one _
            gcongr
      _≤C*h*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ν0 ν1) (by positivity)
      _=_ := mul_one _)
  have tr : ‖P.1-z‖≤(K+C)*h := by
    rw [show P.1-z=P.1-u+(u-z) by abel]
    exact (norm_add_le ..).trans ((add_le_add bd travel).trans_eq (by ring))
  have e : |h^3*ν*(R3 z-R3 P.1)|≤MR*(K+C)*h^4*ν := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤h^3*ν),abs_sub_comm]
    calc _≤h^3*ν*(MR*((K+C)*h)) := mul_le_mul_of_nonneg_left
          ((lip P.1 z).trans (mul_le_mul_of_nonneg_left tr MR0)) (by positivity)
      _=_ := by ring
  rw [show P.2-Sf P.1-h^3*ν*R3 P.1=
      (P.2-Sf P.1-h^3*ν*R3 z)+h^3*ν*(R3 z-R3 P.1) by ring]
  exact (abs_add_le ..).trans ((add_le_add src e).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.MatchedCollarTransitionReference

/-! A genuine obstruction in the normalized fold class, using the
canonical polynomial member of that class and the actual selected
cutoff transition. Positivity is on the zero-step graph, not off the
invariant strip graph in the exterior. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The canonical fold is an actual element of the normalized analytic
data class (all seven coefficients and both remainders are zero). -/
def canonicalDatum (ρ : Radii) : Data ρ := (0,0,0)

private theorem extend_zero_remainder {ρ : Radii} :
    extend (0 : BoundedContinuousFunction (disc ρ) ℂ) = fun _ => 0 := by
  classical
  funext z
  unfold extend
  split_ifs <;> simp

private theorem zero_remainder_order (ρ : Radii) (n : ℕ) :
    remainder (0 : BoundedContinuousFunction (disc ρ) ℂ) n := by
  unfold remainder
  rw [extend_zero_remainder]
  refine ⟨analyticOnNhd_const,by simp,?_⟩
  intro v j _
  simp

theorem canonicalDatum_normalized (ρ : Radii) :
    normalized ({canonicalDatum ρ} : Set (Data ρ)) := by
  refine ⟨Set.singleton_nonempty _,isCompact_singleton,⟨1,by norm_num,?_⟩,?_⟩
  · intro J hJ
    have eq : J=canonicalDatum ρ := Set.mem_singleton_iff.mp hJ
    rw [eq]; norm_num [canonicalDatum]
  · intro J hJ
    have eq : J=canonicalDatum ρ := Set.mem_singleton_iff.mp hJ
    rw [eq]
    exact ⟨zero_remainder_order ρ 4,zero_remainder_order ρ 3⟩

theorem canonical_parts {ρ : Radii} (ν lam : ℝ) (p : Plane) :
    parts (canonicalDatum ρ) ν lam p=(p.1^2-p.2,p.1-lam) := by
  simp [parts,canonicalDatum,extend_zero_remainder]

theorem canonical_vector {ρ : Radii} (ν lam : ℝ) (p : Plane) :
    vector (canonicalDatum ρ) ν lam p=(p.1^2-p.2,ν*(p.1-lam)) := by
  rw [vector,canonical_parts]

private theorem fderiv_from_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {p u : E} {v : F}
    (reg : DifferentiableAt ℝ f p)
    (line : HasDerivAt (fun t : ℝ => f (p+t • u)) v 0) :
    fderiv ℝ f p u=v := by
  have hd : HasDerivAt (fun t : ℝ => p+t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add p
  have d : HasFDerivAt f (fderiv ℝ f p) ((fun t : ℝ => p+t • u) 0) := by
    simpa using reg.hasFDerivAt
  exact (d.comp_hasDerivAt 0 hd).unique line

theorem canonical_vector_derivative {ρ : Radii} (ν lam : ℝ) (p u : Plane) :
    fderiv ℝ (vector (canonicalDatum ρ) ν lam) p u =
      (2*p.1*u.1-u.2,ν*u.1) := by
  have reg : DifferentiableAt ℝ (vector (canonicalDatum ρ) ν lam) p := by
    simp_rw [funext (canonical_vector (ρ:=ρ) ν lam)]
    fun_prop
  apply fderiv_from_line reg
  have dx := ((hasDerivAt_id (0:ℝ)).mul_const u.1).const_add p.1
  have dy := ((hasDerivAt_id (0:ℝ)).mul_const u.2).const_add p.2
  have hd := ((dx.fun_pow 2).fun_sub dy).prodMk ((dx.sub_const lam).const_mul ν)
  convert hd using 1
  · funext t
    rw [canonical_vector]
    rfl
  · simp

theorem canonical_critical_fast {ρ : Radii} (φ : ℝ→ℝ) (z : Plane) (v : ℝ) :
    criticalFast (canonicalDatum ρ) φ z v=-v := by
  let f := physicalRates (canonicalDatum ρ)
  let p := criticalPoint φ z.1
  let dir : Plane × Plane := ((0,v),(1,z.2))
  have pol (p : Plane × Plane) : f p=(p.1.1^2-p.1.2,p.1.1-p.2.2) :=
    canonical_parts _ _ _
  have reg : DifferentiableAt ℝ f p := by rw [funext pol]; fun_prop
  have dx := ((hasDerivAt_id (0:ℝ)).mul_const dir.1.1).const_add p.1.1
  have dy := ((hasDerivAt_id (0:ℝ)).mul_const dir.1.2).const_add p.1.2
  have dl := ((hasDerivAt_id (0:ℝ)).mul_const dir.2.2).const_add p.2.2
  have d := ((dx.fun_pow 2).fun_sub dy).prodMk (dx.fun_sub dl)
  have line : HasDerivAt (fun t : ℝ => f (p+t • dir))
      (-v,-z.2) 0 := by
    convert d using 1
    · funext t
      rw [pol]
      rfl
    · simp [dir]
  exact congrArg Prod.fst (fderiv_from_line reg line)

/-- On the open critical buffer the selected critical graph for this datum
must be the actual parabola, including its first two derivatives. -/
theorem canonical_critical_buffer_jet {ρ : Radii} {φ : ℝ→ℝ} {δ x : ℝ}
    (crit : ∀ x, |x|≤3*δ → (parts (canonicalDatum ρ) 0 0 (x,φ x)).1=0)
    (hx : |x|<3*δ) :
    φ x=x^2 ∧ deriv φ x=2*x ∧ iteratedDeriv 2 φ x=2 := by
  have eq : φ =ᶠ[𝓝 x] (fun t : ℝ => t^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with t ht
    have e := crit t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
    rw [canonical_parts] at e
    linarith
  have dd : ∀ t : ℝ, deriv (fun u : ℝ => u^2) t=2*t := by
    intro t
    rw [deriv_fun_pow differentiableAt_id 2]
    norm_num
  refine ⟨eq.eq_of_nhds,eq.deriv_eq.trans (dd x),?_⟩
  rw [eq.iteratedDeriv_eq 2,iteratedDeriv_succ,iteratedDeriv_one,funext dd]
  exact ((hasDerivAt_id x).const_mul 2).deriv.trans (by norm_num)

/-- Every allowed cutoff has a genuine fixed outer transition before
the physical first-entry boundary, on both orientations. -/
theorem outer_cutoff_half {U : Uniform} (valid : U.valid) (w : Wing)
    {χ : Plane→ℝ} {K L : ℝ} (cut : ChartCutoff U w χ K)
    (hl : L∈Icc U.Llo U.Lhi) :
    ∃ x : ℝ, 2*U.δ < |x| ∧ |x|≤5*U.δ/2 ∧ w.sign*x<0 ∧ χ (x,L)=1/2 := by
  let f := fun t : ℝ => χ (-w.sign*t,L)
  have cont : Continuous f := cut.smooth.continuous.comp (by fun_prop)
  have c0 : (-w.sign*(2*U.δ))∈collar U.δ w := by
    cases w <;> simp only [Wing.sign,collar,mem_Icc] <;> constructor <;> linarith only [valid.1]
  have left : f (2*U.δ)=1 := cut.plateau _ (cut.collar_base ⟨c0,hl⟩)
  have signabs : |-w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have right : f (3*U.δ)=0 := by
    by_contra h
    have near := (cut.support _ h).1.1
    rw [abs_mul,signabs,one_mul,abs_of_pos (by linarith only [valid.1])] at near
    linarith only [near,valid.1]
  have hit : (1/2:ℝ)∈Icc (f (3*U.δ)) (f (2*U.δ)) := by rw [left,right]; norm_num
  obtain ⟨t,ht,htval⟩ := intermediate_value_Icc' (by linarith only [valid.1] : 2*U.δ≤3*U.δ)
    cont.continuousOn hit
  have tpos : 0<t := (by linarith only [valid.1] : 0<2*U.δ).trans_le ht.1
  have tstrict : 2*U.δ<t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro eq
    rw [← eq,left] at htval
    norm_num at htval
  let x := -w.sign*t
  have xabs : |x|=t := by rw [show x=-w.sign*t from rfl,abs_mul,signabs,one_mul,abs_of_pos tpos]
  have val : χ (x,L)=1/2 := htval
  refine ⟨x,by rw [xabs]; exact tstrict,(cut.support _ (by rw [val]; norm_num)).1.1,?_,val⟩
  cases w <;> dsimp [x,Wing.sign] <;> linarith

/-- The reduced normal root at a half-cutoff point. -/
def canonicalTransitionRoot (w : Wing) (κ x : ℝ) : ℝ :=
  w.sign*x/(κ-2*w.sign*x)

/-- The limiting quadratic residual at small positive radius on the
actual zero-step graph. It is strictly positive when the base is on
the outer transition of either wing. -/
def canonicalTransitionCoeff (w : Wing) (κ x : ℝ) : ℝ :=
  x^2*κ/(2*(κ-2*w.sign*x))

theorem canonicalTransitionCoeff_pos {w : Wing} {κ x : ℝ}
    (kp : 0<κ) (side : w.sign*x<0) : 0<canonicalTransitionCoeff w κ x := by
  have xn : x≠0 := by intro eq; rw [eq,mul_zero] at side; exact lt_irrefl _ side
  unfold canonicalTransitionCoeff
  have : 0<κ-2*w.sign*x := by linarith only [kp,side]
  exact div_pos (mul_pos (sq_pos_of_ne_zero xn) kp) (by positivity)

theorem canonical_half_cut_root {ρ : Radii} {φ : ℝ→ℝ} {w : Wing}
    {κ x L q : ℝ} {χ : Plane→ℝ}
    (slope : deriv φ x=2*x) (kp : 0<κ) (side : w.sign*x<0)
    (cut : χ (x,L)=1/2)
    (eq : cutoffCriticalRate (canonicalDatum ρ) φ w κ χ (x,L) q=0) :
    q=canonicalTransitionRoot w κ x := by
  unfold cutoffCriticalRate criticalNormal at eq
  rw [cut,canonical_parts,canonical_critical_fast] at eq
  dsimp only at eq
  rw [slope] at eq
  have den : 0<κ-2*w.sign*x := by linarith only [kp,side]
  unfold canonicalTransitionRoot
  apply (eq_div_iff den.ne').mpr
  nlinarith only [eq]

theorem canonical_half_cut_quadratic {ρ : Radii} {φ : ℝ→ℝ} {w : Wing}
    {ν x : ℝ} {χ Sf : Plane→ℝ} (νp : 0<ν)
    (φ0 : φ x=x^2) (φ1 : deriv φ x=2*x) (φ2 : iteratedDeriv 2 φ x=2)
    (cut : χ (x,0)=1/2) :
    let v := Sf (x,0)
    let s := deriv (fun t => Sf (t,0)) x
    let t₂ := iteratedDeriv 2 (fun t => Sf (t,0)) x
    transitionQuadratic (canonicalDatum ρ) φ w ν χ Sf (x,0) =
      x^2*(1+2*v)/2+ν*(-v*(1+2*v)+x*(1+2*v)*s)/4-ν^2*v^2*t₂/8 := by
  dsimp only [transitionQuadratic,dividedPhysicalRate,dividedPhysicalAcceleration]
  rw [canonical_vector_derivative]
  simp only [canonical_vector,chartInput,liftHeight,φ0,φ1,φ2,cut,mul_zero,sub_zero]
  cases w <;> simp only [Wing.sign,one_mul,neg_one_mul] <;> field_simp [νp.ne'] <;> ring

/-- The error budget for the half-cutoff quadratic coefficient as the
radius tends to zero. All factors are frozen before the positive radius. -/
def canonicalTransitionBudget (x A B C : ℝ) : ℝ :=
  1+x^2*C+(A*(1+2*A)+|x| *(1+2*A)*B)/4+B*A^2/8

theorem canonicalTransitionBudget_pos {x A B C : ℝ}
    (A0 : 0≤A) (B0 : 0≤B) (C0 : 0≤C) :
    0<canonicalTransitionBudget x A B C := by unfold canonicalTransitionBudget; positivity

/-- The on-graph quadratic defect of the selected completion at its
half-cutoff transition is sharply separated from zero for small r.
This estimate uses the actual zero-step graph's reduced-root bound
and its admitted high jets, without a ν=0 divided output. -/
theorem canonical_transition_coefficient_estimate {ρ : Radii} {F : Family}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {d r B x : ℝ} {c : TransitionCompletion U}
    {Sf : Plane→ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (_B0 : 0≤B)
    (crit : ∀ u, |u|≤3*U.δ → (parts (canonicalDatum ρ) 0 0 (u,φ u)).1=0)
    (side : w.sign*x<0) (cut : c.χ w (x,0)=1/2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf) :
    |transitionQuadratic (canonicalDatum ρ) φ w (r^2) (c.χ w) Sf (x,0)-
      canonicalTransitionCoeff w c.κ x|≤
      canonicalTransitionBudget x c.strip B c.comparison*r^2 := by
  have near := (c.cut w).support (x,0) (by rw [cut]; norm_num)
  have hx : |x|<3*U.δ := near.1.1.trans_lt (by linarith only [valid.1])
  obtain ⟨φ0,φ1,φ2⟩ := canonical_critical_buffer_jet crit hx
  obtain ⟨Q,root,close⟩ := ref.reduced
  let ν := r^2
  let v := Sf (x,0)
  let s := deriv (fun t => Sf (t,0)) x
  let t₂ := iteratedDeriv 2 (fun t => Sf (t,0)) x
  let q := canonicalTransitionRoot w c.κ x
  have qeq : Q (x,0)=q := canonical_half_cut_root φ1 c.κ_pos side cut (root (x,0))
  have cl : |v-q|≤c.comparison*ν := by rw [← qeq]; exact close (x,0)
  have vb : |v|≤c.strip := ref.strip _
  obtain ⟨sb,tb⟩ := slice_two_jet_bound ref.joint (x,0)
  have A0 : 0≤c.strip := zero_le_one.trans c.strip_one
  have ν0 : 0≤ν := sq_nonneg r
  have ν1 : ν≤1 := pow_le_one₀ rp.le r1
  have den : 0<c.κ-2*w.sign*x := by linarith only [c.κ_pos,side]
  have qden : q*(c.κ-2*w.sign*x)=w.sign*x := div_mul_cancel₀ _ den.ne'
  have qrel : (1+2*q)*(c.κ-2*w.sign*x)=c.κ := by
    calc _ = c.κ-2*w.sign*x+2*(q*(c.κ-2*w.sign*x)) := by ring
      _ = _ := by rw [qden]; ring
  have leading : canonicalTransitionCoeff w c.κ x=x^2*(1+2*q)/2 := by
    unfold canonicalTransitionCoeff
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2:ℝ)≠0) den.ne')).mpr
    rw [show x^2*(1+2*q)/2*(2*(c.κ-2*w.sign*x))=x^2*((1+2*q)*(c.κ-2*w.sign*x)) by ring,qrel]
  have eq := canonical_half_cut_quadratic (ρ := ρ) (w := w) (Sf := Sf) (sq_pos_of_pos rp) φ0 φ1 φ2 cut
  change transitionQuadratic (canonicalDatum ρ) φ w ν (c.χ w) Sf (x,0)=
    x^2*(1+2*v)/2+ν*(-v*(1+2*v)+x*(1+2*v)*s)/4-ν^2*v^2*t₂/8 at eq
  rw [eq,leading]
  have diff : x^2*(1+2*v)/2+ν*(-v*(1+2*v)+x*(1+2*v)*s)/4-ν^2*v^2*t₂/8-
      x^2*(1+2*q)/2 = x^2*(v-q)+ν*((-v)*(1+2*v)+x*(1+2*v)*s)/4-ν^2*v^2*t₂/8 := by ring
  rw [diff]
  have lin : |1+2*v|≤1+2*c.strip := by
    calc _ ≤ |(1:ℝ)|+|2*v| := abs_add_le ..
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_one]; linarith only [vb]
  have e1 : |x^2*(v-q)|≤x^2*(c.comparison*ν) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left cl (sq_nonneg x)
  have e2 : |ν*((-v)*(1+2*v)+x*(1+2*v)*s)/4|≤
      ν*(c.strip*(1+2*c.strip)+|x| *(1+2*c.strip)*B)/4 := by
    rw [abs_div,abs_mul,abs_of_nonneg ν0,abs_of_nonneg (by norm_num:0≤(4:ℝ))]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ ν0
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_neg,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul vb lin (abs_nonneg _) A0)
      (mul_le_mul (mul_le_mul_of_nonneg_left lin (abs_nonneg x)) sb (abs_nonneg _) (by positivity))
  have e3 : |ν^2*v^2*t₂/8|≤ν*c.strip^2*B/8 := by
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num:0≤(8:ℝ)),abs_mul,
      abs_of_nonneg (sq_nonneg ν),abs_of_nonneg (sq_nonneg v),← sq_abs v]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have nν : ν^2≤ν := by nlinarith only [mul_le_mul_of_nonneg_right ν1 ν0]
    exact mul_le_mul (mul_le_mul nν (pow_le_pow_left₀ (abs_nonneg _) vb 2) (sq_nonneg _) ν0) tb
      (abs_nonneg _) (by positivity)
  calc _ ≤ |x^2*(v-q)|+|ν*((-v)*(1+2*v)+x*(1+2*v)*s)/4|+|ν^2*v^2*t₂/8| :=
      (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ x^2*(c.comparison*ν)+ν*(c.strip*(1+2*c.strip)+|x| *(1+2*c.strip)*B)/4+
        ν*c.strip^2*B/8 := add_le_add (add_le_add e1 e2) e3
    _ ≤ _ := by unfold canonicalTransitionBudget; change _≤_ * ν; nlinarith only [ν0]

end
end RKPilot.SmallStep.CompactFold.MatchedCollar


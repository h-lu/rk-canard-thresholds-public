module
public import RKPilot.GeneralTableau.SharpLocalResidual

/-! A polynomial majorant for the new local estimates. The budget
has no dependence on the selected graph, tableau parameter, radius
or step; the only argument of the polynomial is the outer node s. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set FlowLimit
noncomputable section

structure SignedLocalBudget where
  U : Uniform
  table : ℝ
  field : ℝ
  coeff : ℝ
  state : ℝ
  slope : ℝ
  detuning : ℝ
  analytic : ℝ
  normal : ℝ
  projection : ℝ
  mesh : ℝ
  coarse : ℝ
  cutoff : ℝ
  exponent : ℕ

def SignedLocalBudget.Valid (b : SignedLocalBudget) : Prop :=
  1≤b.table ∧ 0≤b.field ∧ 0≤b.coeff ∧ 0≤b.state ∧ 0≤b.slope ∧
  0≤b.detuning ∧ 0≤b.analytic ∧ 0≤b.normal ∧ 0≤b.projection ∧ 0≤b.mesh ∧
  0≤b.coarse ∧ 0<b.cutoff

def SignedLocalBudget.core (b : SignedLocalBudget) (s : ℝ) :=
  localCoreWidth b.U b.table b.field b.coeff b.state b.exponent s

def SignedLocalBudget.sample (b : SignedLocalBudget) (s : ℝ) :=
  localCoreSize b.U b.table b.field b.coeff b.state b.detuning b.analytic b.exponent s+
    8*b.field*pointSizeBudget b.U b.field*(1+s)+b.slope*(1+s)^(b.exponent+1)

def SignedLocalBudget.normalTarget (b : SignedLocalBudget) (s : ℝ) :=
  b.projection*b.normal*(1+s)^14+6*b.projection*b.coeff*s

def SignedLocalBudget.leading (b : SignedLocalBudget) (s : ℝ) :=
  b.projection*(1+s)^2+b.projection*(5*b.coeff+1)*(1+s)+3*b.coeff

def SignedLocalBudget.terms (b : SignedLocalBudget) (s : ℝ) : List ℝ :=
  let S := b.sample s
  let m := b.mesh*(1+s)^7
  [1,S,actualStageErrorBudget S,actualFastIncrementBudget S,actualChordBudget S m,
    actualSlopeIncrementBudget S m,S+profileLinearSlopeBudget S+3,
    normalUpper b.U b.field*(1+s),b.normalTarget s,b.leading s]

def SignedLocalBudget.common (b : SignedLocalBudget) (s : ℝ) :=
  (b.terms s).sum

def SignedLocalBudget.outer (b : SignedLocalBudget) (s : ℝ) :=
  (b.coarse+2*b.projection*normalUpper b.U b.field+b.projection)*(1+s)^5

def SignedLocalBudget.error (b : SignedLocalBudget) (s : ℝ) :=
  10*(b.common s+(b.common s)^2)+b.outer s*(b.core s+2)^2/b.cutoff^2

theorem SignedLocalBudget.sample_nonneg {b : SignedLocalBudget} (v : b.Valid) {s : ℝ} (s0 : 0≤s) :
    0≤b.sample s := by
  obtain ⟨B,K,C,D,E,CW,M,N,P,J,R,a⟩ := v
  have B0 := zero_le_one.trans B
  have := detuningWidth_nonneg b.U
  unfold SignedLocalBudget.sample localCoreSize localCoreWidth selectedTravelBudget physicalTravelBudget
    pointSizeBudget pointTubeBudget detuningWidth
  positivity

theorem actualSlopeRemainderBudget_nonneg {S : ℝ} (S0 : 0≤S) :
    0≤actualSlopeRemainderBudget S := by
  simp only [actualSlopeRemainderBudget,slopeBootstrapBudget,slopeSecondRemainderBudget,
    normalizedSlopeBudget,normalizedNumeratorBudget,normalizedSpeedBudget,normalizedFastBudget,normalizedSlowBudget,
    profileSlopeBudget,profileLinearBudget,profileLinearSlopeBudget,IntervalJet.invBudget]
  positivity

theorem slopeBootstrapBudget_nonneg {S : ℝ} (S0 : 0≤S) : 0≤slopeBootstrapBudget S := by
  simp only [slopeBootstrapBudget,normalizedSlopeBudget,normalizedNumeratorBudget,normalizedSpeedBudget,
    normalizedFastBudget,normalizedSlowBudget,profileSlopeBudget,profileLinearBudget,profileLinearSlopeBudget,
    IntervalJet.invBudget]
  positivity

theorem SignedLocalBudget.term_nonneg {b : SignedLocalBudget} (v : b.Valid) {s x : ℝ}
    (s0 : 0≤s) (hx : x∈b.terms s) : 0≤x := by
  have S := SignedLocalBudget.sample_nonneg v s0
  obtain ⟨B,K,C,D,E,CW,M,N,P,J,R,a⟩ := v
  have B0 := zero_le_one.trans B
  have := detuningWidth_nonneg b.U
  have sB := slopeBootstrapBudget_nonneg S
  have s2B := actualSlopeRemainderBudget_nonneg S
  simp only [SignedLocalBudget.terms,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h <;> rw [h]
  all_goals
    try simp only [actualStageErrorBudget,actualFastIncrementBudget,actualSampleBudget,dividedTrapBudget,
      dividedSecondBudget,dividedQuadraticBudget,dividedCanonicalBudget,dividedFirstBudget,dividedMoveBudget,
      dividedRateBudget,sourceRateErrorBudget,sourceJacErrorBudget,sourceGapBudget,firstRateBudget,firstJacBudget,
      actualChordBudget,actualSlopeIncrementBudget,profileLinearSlopeBudget,normalUpper,pointSizeBudget,pointTubeBudget,
      SignedLocalBudget.normalTarget,SignedLocalBudget.leading,detuningWidth]
    positivity

theorem list_le_sum_of_mem_nonneg {xs : List ℝ} {x : ℝ}
    (hx : x∈xs) (nonneg : ∀ y∈xs, 0≤y) : x≤xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with eq|mem
    · subst a
      have b : 0≤l.sum := List.sum_nonneg (fun y hy => nonneg y (List.mem_cons_of_mem _ hy))
      linarith only [b]
    · have b := ih mem (fun y hy => nonneg y (List.mem_cons_of_mem _ hy))
      linarith only [b,nonneg a (List.mem_cons_self ..)]

theorem SignedLocalBudget.term_le_common {b : SignedLocalBudget} (v : b.Valid) {s x : ℝ}
    (s0 : 0≤s) (hx : x∈b.terms s) : x≤b.common s :=
  list_le_sum_of_mem_nonneg hx (fun _y hy => SignedLocalBudget.term_nonneg v s0 hy)

theorem SignedLocalBudget.common_one {b : SignedLocalBudget} (v : b.Valid) {s : ℝ} (s0 : 0≤s) :
    1≤b.common s := SignedLocalBudget.term_le_common v s0 (by simp [SignedLocalBudget.terms])

theorem SignedLocalBudget.outer_nonneg {b : SignedLocalBudget} (v : b.Valid) {s : ℝ} (s0 : 0≤s) :
    0≤b.outer s := by
  obtain ⟨B,K,C,D,E,CW,M,N,P,J,R,a⟩ := v
  unfold SignedLocalBudget.outer normalUpper pointSizeBudget pointTubeBudget detuningWidth
  positivity

theorem SignedLocalBudget.error_core {b : SignedLocalBudget} (v : b.Valid) {s : ℝ} (s0 : 0≤s) :
    10*(b.common s+(b.common s)^2)≤b.error s := by
  unfold SignedLocalBudget.error
  have e : 0≤b.outer s*(b.core s+2)^2/b.cutoff^2 := by have := SignedLocalBudget.outer_nonneg v s0; positivity
  linarith only [e]

/-- Outside the weighted box, the parent's cubic absolute defect
already pays the requested extra r² with a larger polynomial.
The cutoff involves only r and the state weight. -/
theorem SignedLocalBudget.error_outer {b : SignedLocalBudget} (v : b.Valid) {s r H η : ℝ}
    (s0 : 0≤s) (_rp : 0<r) (Hp : 0<H)
    (outside : b.cutoff≤r*(b.core s+2))
    (coarse : |η|≤b.outer s*H^3) : |η|≤b.error s*H^3*r^2 := by
  have bo := SignedLocalBudget.outer_nonneg v s0
  have ac := v.2.2.2.2.2.2.2.2.2.2.2
  have sq := pow_le_pow_left₀ ac.le outside 2
  have a : 1≤r^2*(b.core s+2)^2/b.cutoff^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ac)).mpr
    rw [one_mul,← mul_pow]
    exact sq
  have c0 := zero_le_one.trans (SignedLocalBudget.common_one v s0)
  have c := mul_le_mul_of_nonneg_left a (show 0≤b.outer s*H^3 by positivity)
  unfold SignedLocalBudget.error
  have e : 0≤10*(b.common s+(b.common s)^2)*H^3*r^2 := by positivity
  calc
    |η| ≤ b.outer s*H^3 := coarse
    _ ≤ b.outer s*H^3*(r^2*(b.core s+2)^2/b.cutoff^2) := by simpa only [mul_one] using c
    _ = (b.outer s*(b.core s+2)^2/b.cutoff^2)*H^3*r^2 := by ring
    _ ≤ _ := by linarith only [e,show (10*(b.common s+(b.common s)^2)+b.outer s*(b.core s+2)^2/b.cutoff^2)*H^3*r^2=
      10*(b.common s+(b.common s)^2)*H^3*r^2+(b.outer s*(b.core s+2)^2/b.cutoff^2)*H^3*r^2 by ring]

/-- A local budget is literally a real polynomial in its argument;
the degree can be chosen after all the uniform constants, but
before any radius, step, or actual datum is selected. -/
def PolynomialBudget (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℝ, ∀ s, f s=P.eval s

namespace PolynomialBudget
theorem const (a : ℝ) : PolynomialBudget (fun _ => a) :=
  ⟨Polynomial.C a,fun s => (Polynomial.eval_C (x := s) ..).symm⟩
theorem ident : PolynomialBudget (fun s => s) :=
  ⟨Polynomial.X,fun s => (Polynomial.eval_X (x := s)).symm⟩
theorem add {f g : ℝ → ℝ} (a : PolynomialBudget f) (b : PolynomialBudget g) :
    PolynomialBudget (fun s => f s+g s) := by
  obtain ⟨P,hP⟩ := a
  obtain ⟨Q,hQ⟩ := b
  exact ⟨P+Q,fun s => by dsimp; rw [hP,hQ,Polynomial.eval_add]⟩
theorem mul {f g : ℝ → ℝ} (a : PolynomialBudget f) (b : PolynomialBudget g) :
    PolynomialBudget (fun s => f s*g s) := by
  obtain ⟨P,hP⟩ := a
  obtain ⟨Q,hQ⟩ := b
  exact ⟨P*Q,fun s => by dsimp; rw [hP,hQ,Polynomial.eval_mul]⟩
theorem pow {f : ℝ → ℝ} (a : PolynomialBudget f) (n : ℕ) :
    PolynomialBudget (fun s => f s^n) := by
  obtain ⟨P,hP⟩ := a
  exact ⟨P^n,fun s => by dsimp; rw [hP,Polynomial.eval_pow]⟩
theorem div_const {f : ℝ → ℝ} (a : PolynomialBudget f) (b : ℝ) :
    PolynomialBudget (fun s => f s/b) := by
  simpa only [div_eq_mul_inv] using a.mul (const b⁻¹)
theorem majorant {f : ℝ → ℝ} (a : PolynomialBudget f) :
    ∃ C≥(0:ℝ),∃ p : ℕ,∀ s≥0, f s≤C*(1+s)^p := by
  obtain ⟨P,hP⟩ := a
  obtain ⟨C,C0,p,h⟩ := polynomial_power_majorant (P.comp (Polynomial.X-1))
  refine ⟨C,C0,p,fun s hs => ?_⟩
  have e := h (1+s) (by linarith only [hs])
  rw [Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one,
    show 1+s-1=s by ring,← hP] at e
  exact (le_abs_self _).trans e
end PolynomialBudget


-- Decompose the polynomial proof so that a large budget is not
-- expanded many times into identical subexpressions.
private theorem PolynomialBudget.comp {f g : ℝ → ℝ} (a : PolynomialBudget f) (b : PolynomialBudget g) :
    PolynomialBudget (fun s => f (g s)) := by
  obtain ⟨P,hP⟩ := a
  obtain ⟨Q,hQ⟩ := b
  exact ⟨P.comp Q,fun s => by dsimp; rw [hP,hQ,Polynomial.eval_comp]⟩

macro "poly_budget" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact PolynomialBudget.const _
    | exact PolynomialBudget.ident
    | apply PolynomialBudget.add
    | apply PolynomialBudget.mul
    | apply PolynomialBudget.pow
    | apply PolynomialBudget.div_const)

private theorem pb_sample : PolynomialBudget actualSampleBudget := by
  unfold actualSampleBudget sourceRateErrorBudget sourceJacErrorBudget sourceGapBudget firstRateBudget firstJacBudget
  poly_budget

private theorem pb_trap : PolynomialBudget dividedTrapBudget := by
  unfold dividedTrapBudget dividedSecondBudget dividedQuadraticBudget dividedCanonicalBudget
    dividedFirstBudget dividedMoveBudget dividedRateBudget
  poly_budget

private theorem pb_second : PolynomialBudget dividedSecondBudget := by
  unfold dividedSecondBudget dividedCanonicalBudget dividedFirstBudget dividedRateBudget dividedMoveBudget
  poly_budget

private theorem pb_stage : PolynomialBudget actualStageErrorBudget := by
  have e := pb_trap.comp pb_sample
  unfold actualStageErrorBudget
  poly_budget

private theorem pb_fast : PolynomialBudget actualFastIncrementBudget := by
  have e := pb_second.comp pb_sample
  unfold actualFastIncrementBudget
  poly_budget

private theorem pb_inv {f : ℝ → ℝ} (h : PolynomialBudget f) (n : ℕ) :
    PolynomialBudget (fun s => IntervalJet.invBudget n (f s)) := by
  induction n with
  | zero => exact PolynomialBudget.const 8
  | succ n ih =>
    simp only [IntervalJet.invBudget]
    poly_budget

private theorem pb_normSlope {f g h : ℝ → ℝ} (hf : PolynomialBudget f) (hg : PolynomialBudget g)
    (hh : PolynomialBudget h) (n : ℕ) :
    PolynomialBudget (fun s => normalizedSlopeBudget n (f s) (g s) (h s)) := by
  have a : PolynomialBudget (fun s => normalizedSpeedBudget (f s) (g s) (h s)) := by
    unfold normalizedSpeedBudget normalizedFastBudget profileLinearBudget
    poly_budget
  have b := pb_inv a n
  unfold normalizedSlopeBudget normalizedNumeratorBudget normalizedSlowBudget normalizedFastBudget profileSlopeBudget
    profileLinearBudget profileLinearSlopeBudget
  poly_budget

private theorem pb_bootstrap : PolynomialBudget slopeBootstrapBudget :=
  pb_normSlope PolynomialBudget.ident PolynomialBudget.ident (PolynomialBudget.ident.pow 2) 1

private theorem pb_flowSlope : PolynomialBudget actualSlopeRemainderBudget := by
  have e : PolynomialBudget slopeSecondRemainderBudget := by
    unfold slopeSecondRemainderBudget profileSlopeBudget profileLinearSlopeBudget
    have b := pb_bootstrap
    poly_budget
  exact pb_normSlope PolynomialBudget.ident (PolynomialBudget.ident.add pb_bootstrap) e 2

set_option maxHeartbeats 2000000 in
theorem SignedLocalBudget.polynomial (b : SignedLocalBudget) : PolynomialBudget b.error := by
  have core : PolynomialBudget b.core := by unfold SignedLocalBudget.core localCoreWidth; poly_budget
  have sample : PolynomialBudget b.sample := by
    unfold SignedLocalBudget.sample localCoreSize
    change PolynomialBudget (fun s =>
      1+b.core s+b.table+b.coeff+b.detuning+b.coeff*(3+detuningWidth b.U)+b.table^3+1+
        b.state*(1+s)^b.exponent+b.analytic*(b.core s+2)^4+
          8*b.field*pointSizeBudget b.U b.field*(1+s)+b.slope*(1+s)^(b.exponent+1))
    poly_budget
  have stage := pb_stage.comp sample
  have fast := pb_fast.comp sample
  have bs := pb_bootstrap.comp sample
  have fs := pb_flowSlope.comp sample
  have cf : PolynomialBudget (fun s => actualChordBudget (b.sample s) (b.mesh*(1+s)^7)) := by
    unfold actualChordBudget
    poly_budget
  have si : PolynomialBudget (fun s => actualSlopeIncrementBudget (b.sample s) (b.mesh*(1+s)^7)) := by
    unfold actualSlopeIncrementBudget profileLinearSlopeBudget
    poly_budget
  have common : PolynomialBudget b.common := by
    unfold SignedLocalBudget.common SignedLocalBudget.terms SignedLocalBudget.normalTarget SignedLocalBudget.leading
    simp only [List.sum_cons,List.sum_nil,profileLinearSlopeBudget]
    poly_budget
  have outer : PolynomialBudget b.outer := by unfold SignedLocalBudget.outer; poly_budget
  unfold SignedLocalBudget.error
  poly_budget

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp

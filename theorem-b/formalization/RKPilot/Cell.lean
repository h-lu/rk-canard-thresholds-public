module
public import RKPilot.Enclosure
public import RKPilot.Physical
public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! One actual product cell of entrance.active_switch, using the repelling inverse. -/
@[expose] public section
namespace RKPilot.Physical
open LeanCert.Core RKPilot.Enclosure
open scoped Matrix
noncomputable section
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Zero-based endpoints of cells(a,b,n) in entrance.py. -/
def endpoints (a b : ℚ) (n i : ℕ) : ℚ × ℚ :=
  (a+(b-a)*i/n, a+(b-a)*(i+1)/n)

theorem cell_indices :
    endpoints (-546/1000) (-86/1000) 46 32 = (-226/1000,-216/1000) ∧
    endpoints (4/100) (40/100) 6 2 = (16/100,22/100) ∧
    endpoints 0 (5/2) 8 1 = (5/16,5/8) := by decide +kernel

structure Cell (ξ v k η p q d t : ℝ) : Prop where
  phase : ξ ∈ box (-226/1000) (-216/1000)
  height : v ∈ box (16/100) (22/100)
  step : k ∈ box (5/16) (5/8)
  slow : η ∈ box (1/2^20) ((101/100)^2/2^19)
  scaledAttack : p ∈ box (2835/10000) (2861/10000)
  gain : q ∈ box (3/4) (1+1/75000)
  chain : d ∈ box (1/2) (3/2)
  moment : t ∈ box (3/4) (11/8)

def frozenArgument (ξ k : ℝ) : ℝ :=
  let U := sourceU .repelling ξ
  (-k) * response U * (2*(u-U))

/-- In stages.inverse this is I − (σ P(U) f'(U)) T, T = 1 wᵀ − A. -/
def frozenMatrix (ξ k q d t : ℝ) : Mat3 := fun i j =>
  (if i = j then 1 else 0) - frozenArgument ξ k * inwardTable .repelling q d t i j

def frozenBeta (M : Mat3) : ℝ := weights ⬝ᵥ (M⁻¹ *ᵥ fun _ => (1 : ℝ))
def normalRate (ξ k q d t : ℝ) : ℝ :=
  let U := sourceU .repelling ξ
  (2*(u-U))*response U*frozenBeta (frozenMatrix ξ k q d t)

variable {ξ v k η p q d t : ℝ}

theorem Cell.source_range (H : Cell ξ v k η p q d t) :
    sourceU .repelling ξ ∈ box (314/1000) (319/1000) := by
  have hξ := H.phase
  change 2/5 - (-1)*(19/50)*ξ ∈ _
  apply contains
  · rk_enclose
  · decide +kernel

private theorem argument_range (H : Cell ξ v k η p q d t) :
    frozenArgument ξ k ∈ box (-7/100) (-29/1000) := by
  have hU := H.source_range
  have hk := H.step
  change (-k)*(sourceU .repelling ξ/(1/5+sourceU .repelling ξ))*(2*(2/5-sourceU .repelling ξ)) ∈ _
  apply contains
  · rk_enclose
  · decide +kernel

theorem Cell.inverse_entry_range (H : Cell ξ v k η p q d t) (i j : Fin 3) :
    inwardTable .repelling q d t i j ∈ box (-3/5) (3/5) := by
  have hq := H.gain
  have hd := H.chain
  have ht := H.moment
  fin_cases i <;> fin_cases j <;>
    conv_rhs => norm_num [inwardTable, weights, tableau, skew, raw, second, middle, δ₀, t₀, Matrix.cons_val]
  all_goals
    apply contains
    · rk_enclose
    · decide +kernel

private def matrixBox (i j : Fin 3) : IntervalRat :=
  if i=j then box (95/100) (105/100) else box (-5/100) (5/100)

private theorem matrix_range (H : Cell ξ v k η p q d t) (i j : Fin 3) :
    frozenMatrix ξ k q d t i j ∈ matrixBox i j := by
  have hy := argument_range H
  have ht := H.inverse_entry_range i j
  unfold frozenMatrix matrixBox
  split <;> apply contains
  all_goals first | rk_enclose | decide +kernel

/-- The determinant and three Cramer numerators are checked as intervals on
the same input matrix. The independence overestimate suffices on this cell. -/
private theorem determinants {M : Mat3} (h : ∀ i j, M i j ∈ matrixBox i j) :
    M.det ∈ box (84/100) (117/100) ∧
      ∀ i, (M.updateCol i (fun _ => (1:ℝ))).det ∈ box (78/100) (124/100) := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h10 := h 1 0
  have h11 := h 1 1
  have h12 := h 1 2
  have h20 := h 2 0
  have h21 := h 2 1
  have h22 := h 2 2
  constructor
  · rw [Matrix.det_fin_three]
    apply contains
    · rk_enclose
    · decide +kernel
  · intro i
    fin_cases i <;> rw [Matrix.det_fin_three] <;>
      conv_rhs => norm_num [Matrix.updateCol_apply]
    all_goals
      apply contains
      · rk_enclose
      · decide +kernel

private theorem column_sum_eq {M : Mat3} (hd : 0 < M.det) (i : Fin 3) :
    (M⁻¹ *ᵥ (fun _ => (1:ℝ))) i = (M.updateCol i (fun _ => (1:ℝ))).det/M.det := by
  have h := congrFun (M.det_smul_inv_mulVec_eq_cramer (fun _ => (1:ℝ)) hd.ne'.isUnit) i
  rw [eq_div_iff hd.ne', mul_comm]
  simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using h

/-- Real inverse resolvent and the signed normal coefficient used in the
original code's strict j*D < -.025 test. All eight inputs range over intervals. -/
theorem cell_resolvent (H : Cell ξ v k η p q d t) :
    let M := frozenMatrix ξ k q d t
    0 < M.det ∧ 0.65 < frozenBeta M ∧ frozenBeta M < 1.5 ∧
      Wing.repelling.sign * normalRate ξ k q d t < -(25/1000) := by
  let M := frozenMatrix ξ k q d t
  obtain ⟨hdet,hnum⟩ := determinants (M := M) (matrix_range H)
  have hd : 0 < M.det := lt_of_lt_of_le (by norm_num : (0:ℝ) < ((84/100 : ℚ):ℝ)) hdet.1
  have col (i : Fin 3) : (M⁻¹ *ᵥ (fun _ => (1:ℝ))) i ∈ box (66/100) (149/100) := by
    rw [column_sum_eq hd]
    have hn := hnum i
    apply contains
    · rk_enclose
    · decide +kernel
  have h0 := col 0
  have h1 := col 1
  have h2 := col 2
  have hb : frozenBeta M ∈ box (66/100) (149/100) := by
    unfold frozenBeta dotProduct
    rw [Fin.sum_univ_three]
    conv_rhs => norm_num [weights, Matrix.cons_val]
    apply contains
    · rk_enclose
    · decide +kernel
  have hU := H.source_range
  change 0 < M.det ∧ 0.65 < frozenBeta M ∧ frozenBeta M < 1.5 ∧ _
  refine ⟨hd, lt_of_lt_of_le (by norm_num [box]) hb.1, lt_of_le_of_lt hb.2 (by norm_num [box]), ?_⟩
  change -1 * (2*(u-sourceU .repelling ξ)*response (sourceU .repelling ξ)*frozenBeta M) < _
  unfold u response b
  have bound := strictly (l := -1) (h := -25/1000)
    (x := -1*(2*(2/5-sourceU .repelling ξ)*(sourceU .repelling ξ/(1/5+sourceU .repelling ξ))*frozenBeta M))
    (by rk_enclose) (by decide +kernel)
  convert bound.2 using 1
  norm_num

private theorem on_plateau (H : Cell ξ v k η p q d t) :
    phase ξ = ξ ∧ χ ξ = 1 ∧ ψ ξ = 1 := by
  have hξ := H.phase
  change ((-226/1000:ℚ):ℝ) ≤ ξ ∧ ξ ≤ ((-216/1000:ℚ):ℝ) at hξ
  norm_num at hξ
  have floor0 : ⌊(ξ+1)/2⌋ = (0:ℤ) := Int.floor_eq_zero_iff.mpr (by constructor <;> linarith)
  have base : phase ξ = ξ := by simp [phase, floor0]
  have one {s : ℝ} (h : 1 ≤ s) : opening s = 1 := by
    simp [opening, h, show ¬s ≤ 0 by linarith]
  refine ⟨base, ?_, ?_⟩ <;> simp only [χ, ψ, switched, base] <;>
    rw [one (by apply (le_div_iff₀ (by norm_num)).2; linarith [hξ.1,hξ.2]), one (by apply (le_div_iff₀ (by norm_num)).2; linarith [hξ.1,hξ.2]), mul_one]

def chartAttack (η p : ℝ) := 27/20+η*p

/-- The interval used by the stage certificate covers each physical attack
in the paper's matching window, including both endpoints. -/
theorem capture_in_attack_box {y L : ℝ} (hy : y ∈ yRange) (hL : capture y L) :
    cp*L ∈ box (2835/10000) (2861/10000) ∧ chartAttack (eta y) (cp*L) = attack (eta y) L := by
  have hy' : y ≤ 10201/10000 := hy.2
  have hs : Real.sqrt y ≤ 101/100 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  have h := abs_le.mp hL
  unfold radius at h
  constructor
  · norm_num [IntervalRat.mem_def, box, cp, u]
    constructor <;> linarith [h.1,h.2]
  · unfold chartAttack attack
    ring

theorem Cell.of_capture {y L : ℝ}
    (hξ : ξ ∈ box (-226/1000) (-216/1000)) (hv : v ∈ box (16/100) (22/100))
    (hk : k ∈ box (5/16) (5/8)) (hy : y ∈ yRange) (hL : capture y L)
    (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange) :
    Cell ξ v k (eta y) (cp*L) q d t := by
  refine ⟨hξ,hv,hk,?_,(capture_in_attack_box hy hL).1,?_,?_,?_⟩
  · change yMin ≤ y ∧ y ≤ yMax at hy
    norm_num [yMin,yMax] at hy
    norm_num [eta,IntervalRat.mem_def,box]
    constructor <;> linarith [hy.1,hy.2]
  · simpa [IntervalRat.mem_def,box,qRange] using hq
  · simpa [IntervalRat.mem_def,box,dRange] using hd
  · simpa [IntervalRat.mem_def,box,tRange] using ht

/-- Measured with respect to the input height of the physical circle chart.
This sign is the cfz test in entrance.active_switch. -/
def verticalSlope (ξ η p : ℝ) :=
  let a := chartAttack η p
  let P := response (sourceU .repelling ξ)
  2*width*ξ*P-η*(a*P-m)

theorem cell_flow (H : Cell ξ v k η p q d t) :
    let a := chartAttack η p
    χ ξ = 1 ∧ ψ ξ = 1 ∧
    0 < (completedField .repelling η a (ξ,v)).1/η ∧
    (completedField .repelling η a (ξ,v)).1/η < 2 ∧
    HasDerivAt (fun s => (completedField .repelling η a (ξ,s)).2) (verticalSlope ξ η p) v ∧
    -(35/100) < verticalSlope ξ η p ∧ verticalSlope ξ η p < -(39/1000) := by
  obtain ⟨phase_eq, hχ, hψ⟩ := on_plateau H
  have hU := H.source_range
  have hη := H.slow
  have hp := H.scaledAttack
  have hv := H.height
  have hξ := H.phase
  let a := chartAttack η p
  have ha : a ∈ box (135/100) (1351/1000) := by
    change 27/20+η*p ∈ _
    apply contains
    · rk_enclose
    · decide +kernel
  have posη : η ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [box]) hη.1)
  let U := sourceU .repelling ξ
  have hP : response U ∈ box (60/100) (63/100) := by
    change sourceU .repelling ξ/(1/5+sourceU .repelling ξ) ∈ _
    apply contains
    · rk_enclose
    · decide +kernel
  have hspeed := strictly (l := 0) (h := 2) (x := a*response U*v/(19/50))
    (by rk_enclose) (by decide +kernel)
  have hc := strictly (l := -35/100) (h := -39/1000)
    (x := 2*(19/50)*ξ*response U - η*(a*response U-9/10))
    (by rk_enclose) (by decide +kernel)
  have speed : (completedField .repelling η a (ξ,v)).1/η = a*response U*v/(19/50) := by
    simp [completedField, inwardField, phase_eq, hχ, width, U]
    field_simp
  have vertical (s : ℝ) : (completedField .repelling η a (ξ,s)).2 =
      -(a*response U-m)*(prey U/a) + s*verticalSlope ξ η p := by
    simp only [completedField, hχ, one_smul, sub_self, zero_smul, add_zero, inwardField,
      phase_eq, Wing.sign]
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [box]) ha.1)
    dsimp [U, verticalSlope, sourceU, Wing.sign]
    change _ = _ + s*(2*width*ξ*response (u-(-1)*width*ξ)-η*(a*response (u-(-1)*width*ξ)-m))
    field_simp
    ring
  change χ ξ = 1 ∧ ψ ξ = 1 ∧ 0 < (completedField .repelling η a (ξ,v)).1/η ∧ _
  refine ⟨hχ, hψ, speed ▸ ?_, speed ▸ ?_, ?_, ?_, ?_⟩
  · simpa using hspeed.1
  · simpa using hspeed.2
  · change HasDerivAt (fun s => (completedField .repelling η a (ξ,s)).2) _ v
    rw [funext vertical]
    simpa using (((hasDerivAt_id v).mul_const (verticalSlope ξ η p)).const_add
      (-(a*response U-m)*(prey U/a)))
  · change -(35/100) < 2*(19/50)*ξ*response U-η*(a*response U-9/10)
    convert hc.1 using 1
    norm_num
  · change 2*(19/50)*ξ*response U-η*(a*response U-9/10) < -(39/1000)
    convert hc.2 using 1
    norm_num

end
end RKPilot.Physical

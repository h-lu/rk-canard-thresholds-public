module
public import RKPilot.GeneralTableau.MatchedCommonCompletionReference
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! The normal coordinate of the actual R08 completed field. In this
field the normal equation is exactly linear in the displacement even
away from the reference; its coefficient depends on the base point.
The theorem uses the *new* nested field cutoff, not the old map. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def completedBaseSpeed (w : Wing) (ν : ℝ) (χ Sf : Plane→ℝ) (z : Plane) : ℝ :=
  (completedGraphBase w ν χ Sf z).1

def completedNormalDamping (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ) (z : Plane) : ℝ :=
  κ*(1-χ z)-2*w.sign*χ z*z.1-ν*w.sign*χ z*axisPartial (1,0) Sf z

theorem completed_base_normal_form (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ)
    (z : Plane) (v : ℝ) :
    (canonicalCompletedField w ν κ χ Sf z v).1 =
      completedBaseSpeed w ν χ Sf z-ν*w.sign*χ z*(v-Sf z) := by
  simp only [canonicalCompletedField,completedBaseSpeed,completedGraphBase]
  ring

/-- The exact normal equation, with the actual tangent field subtracted
in normal coordinates. No expansion or division by the base speed. -/
theorem completed_normal_rate {w : Wing} {ν κ : ℝ} {χ Sf : Plane→ℝ}
    (tang : ∀ z, χ z≠0 →
      z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (z : Plane) (v : ℝ) :
    (canonicalCompletedField w ν κ χ Sf z v).2-
      fderiv ℝ Sf z ((canonicalCompletedField w ν κ χ Sf z v).1,0) =
      -completedNormalDamping w ν κ χ Sf z*(v-Sf z) := by
  have linear (a : ℝ) : fderiv ℝ Sf z (a,0)=a*axisPartial (1,0) Sf z := by
    unfold axisPartial
    rw [show ((a,0):Plane)=a • ((1,0):Plane) by simp,map_smul,smul_eq_mul]
  rw [linear]
  by_cases hz : χ z=0
  · simp only [completedNormalDamping,canonicalCompletedField,hz,zero_mul,sub_zero,one_mul,zero_add]
    ring
  · simp only [completedNormalDamping,canonicalCompletedField]
    linear_combination (χ z*w.sign)*(tang z hz)

/-- Exact normal dynamics along any trajectory of the completed field.
This identity does not assert existence of an ambient time map. -/
theorem completed_normal_path {w : Wing} {ν κ t : ℝ} {χ Sf : Plane→ℝ}
    {z : ℝ→Plane} {v : ℝ→ℝ}
    (tang : ∀ p, χ p≠0 →
      p.1-ν*p.2+2*p.1*Sf p+ν*Sf p*axisPartial (1,0) Sf p=0)
    (reg : DifferentiableAt ℝ Sf (z t))
    (base : HasDerivAt z ((canonicalCompletedField w ν κ χ Sf (z t) (v t)).1,0) t)
    (height : HasDerivAt v (canonicalCompletedField w ν κ χ Sf (z t) (v t)).2 t) :
    HasDerivAt (fun s=>v s-Sf (z s))
      (-completedNormalDamping w ν κ χ Sf (z t)*(v t-Sf (z t))) t := by
  have e := height.sub (reg.hasFDerivAt.comp_hasDerivAt t base)
  rw [completed_normal_rate tang] at e
  exact e

/-- The new cutoff support lies wholly in the old physical buffer.
Here we use only the old cutoff's plateau and support, not its map. -/
theorem completed_normal_damping_lower {U : Uniform} {w : Wing} {m B ν : ℝ}
    (valid : U.valid) (old : TransitionCompletion U) (buf : CompletionBuffer U w m)
    {Sf : Plane→ℝ} (ν0 : 0≤ν) (jet : boundedJointJet 6 B Sf)
    (small : ν*B≤min old.κ (7*U.δ/8)/2) :
    ∀ z, min old.κ (7*U.δ/8)/2≤completedNormalDamping w ν old.κ buf.χ₁ Sf z := by
  intro z
  have b : |axisPartial (1,0) Sf z|≤B := by
    have n := (fderiv ℝ Sf z).le_opNorm ((1,0):Plane)
    rw [show ‖((1,0):Plane)‖=1 by norm_num [Prod.norm_def],mul_one,← norm_iteratedFDeriv_one] at n
    exact n.trans (jet.2 z 1 (by decide))
  have mpos : 0<min old.κ (7*U.δ/8) := lt_min old.κ_pos (by linarith only [valid.1])
  by_cases hz : buf.χ₁ z=0
  · simp [completedNormalDamping,hz]
    linarith only [min_le_left old.κ (7*U.δ/8),mpos]
  have c0 := (buf.range₁ z).1
  have c1 := (buf.range₁ z).2
  have one := (old.cut w).plateau z (buf.support₁ z hz).1
  have ne : old.χ w z≠0 := by rw [one]; norm_num
  have side := ((old.cut w).support z ne).1.2
  have lo : min old.κ (7*U.δ/8)≤ -2*(w.sign*z.1) := by
    linarith only [side,min_le_right old.κ (7*U.δ/8)]
  have upper : w.sign*axisPartial (1,0) Sf z≤B := by
    calc _ ≤ |w.sign*axisPartial (1,0) Sf z| := le_abs_self _
         _ = |axisPartial (1,0) Sf z| := by rw [abs_mul,(show |w.sign|=1 by cases w <;> norm_num [Wing.sign]),one_mul]
         _ ≤ B := b
  unfold completedNormalDamping
  nlinarith only [mul_le_mul_of_nonneg_right (min_le_left old.κ (7*U.δ/8)) (sub_nonneg.mpr c1),
    mul_le_mul_of_nonneg_right lo c0,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper ν0) c0,
    mul_le_mul_of_nonneg_left c1 (show 0≤ν*B from mul_nonneg ν0 ((abs_nonneg _).trans b)),
    small]

/-- Compact support produces global joint bounds, also for a masked
coordinate polynomial. Uniformity is over all reference graphs with
the same joint budget; the cutoff is fixed before the radius. -/
theorem masked_joint_jet {χ f : Plane→ℝ} {A : Set Plane} {n : ℕ}
    (compact : IsCompact A) (support : ∀ z, χ z≠0 → z∈A)
    (reg : ContDiff ℝ ∞ (fun z=>χ z*f z)) :
    ∃ M≥(1:ℝ), boundedJointJet n M (fun z=>χ z*f z) := by
  obtain ⟨M,M1,localJet⟩ := compact_finite_jet_bound compact (fun _ _ => reg.contDiffAt) n
  refine ⟨M,M1,jet_from_points fun z => ?_⟩
  by_cases hz : z∈A
  · exact localJet z hz
  · have zero : (fun p=>χ p*f p)=ᶠ[𝓝 z] (fun _=>(0:ℝ)) := by
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hz] with p hp
      have eq : χ p=0 := by by_contra ne; exact hp (support p ne)
      simp [eq]
    exact (FiniteJetBound.const (0:ℝ) (by simpa using zero_le_one.trans M1) n z).congr_eventuallyEq zero.symm

/-- Fixed uniform radius face for the actual continuous normal
operator. The base jet bound is of order ν, and its smallness is
sufficient for the accepted global order-five transport resolvent. -/
theorem uniform_completed_normal_coefficients {U : Uniform} {w : Wing} {m B : ℝ}
    (valid : U.valid) (old : TransitionCompletion U) (buf : CompletionBuffer U w m)
    (B0 : 0≤B) :
    ∃ η>0, ∃ M≥1, ∃ Mc≥1,
      let c₀ := min old.κ (7*U.δ/8)/2
      0<c₀ ∧ 5*(η*M)≤c₀/4 ∧
      ∀ ν∈Icc 0 η, ∀ Sf : Plane→ℝ, boundedJointJet 6 B Sf →
        boundedJointJet 5 (ν*M) (completedBaseSpeed w ν buf.χ₁ Sf) ∧
        boundedJointJet 5 Mc (completedNormalDamping w ν old.κ buf.χ₁ Sf) ∧
        ∀ z, c₀≤completedNormalDamping w ν old.κ buf.χ₁ Sf z := by
  have compact : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  have supp z (ne : buf.χ₁ z≠0) : z∈chartRectangle U := (buf.support₁ z ne).2
  obtain ⟨A,A1,jχ⟩ := masked_joint_jet (n:=5) compact supp (f:=fun _=>1)
    (by simpa using buf.smooth₁)
  simp only [mul_one] at jχ
  obtain ⟨X,X1,jx⟩ := masked_joint_jet (n:=5) compact supp (f:=Prod.fst)
    (buf.smooth₁.mul contDiff_fst)
  let M := 1+A+32*A*B
  let Mc := 1+old.κ*(1+A)+2*X+32*A*B
  let c₀ := min old.κ (7*U.δ/8)/2
  have A0 := zero_le_one.trans A1
  have M1 : 1≤M := by dsimp [M]; linarith only [A0,mul_nonneg (show 0≤32*A by positivity) B0]
  have Mc1 : 1≤Mc := by
    dsimp [Mc]
    linarith only [mul_nonneg old.κ_pos.le (by positivity : 0≤1+A),
      X1,mul_nonneg (show 0≤32*A from by positivity) B0]
  have cpos : 0<c₀ := half_pos (lt_min old.κ_pos (by linarith only [valid.1]))
  have Mp := zero_lt_one.trans_le M1
  let η := min 1 (min (c₀/(B+1)) (c₀/(20*M)))
  refine ⟨η,lt_min zero_lt_one (lt_min (div_pos cpos (by positivity)) (div_pos cpos (by positivity))),
    M,M1,Mc,Mc1,cpos,?_,?_⟩
  have face : η* (20*M)≤c₀ := (le_div_iff₀ (by positivity : 0<20*M)).mp
    ((min_le_right ..).trans (min_le_right ..) : η≤c₀/(20*M))
  · change 5*(η*M)≤c₀/4; nlinarith only [face]
  intro ν hn Sf jet
  have ν1 : ν≤1 := hn.2.trans (min_le_left ..)
  have small := (le_div_iff₀ (by positivity : 0<B+1)).mp
    (hn.2.trans ((min_le_right ..).trans (min_le_left ..)) : ν≤c₀/(B+1))
  have jSf := jet_mono' jet (show (5:ℕ)≤6 by decide) le_rfl
  have jSx := axis_partial_jet (d:=(1,0)) (by norm_num [Prod.norm_def]) jet
  refine ⟨?_,?_,completed_normal_damping_lower valid old buf hn.1 jet (by
    change ν*B≤c₀; linarith only [small,hn.1])⟩
  · refine jet_from_points fun z=> ?_
    have j := ((FiniteJetBound.const (C:=1) (1:ℝ) (by norm_num) 5 z).sub (jet_point jχ z)).sub
      ((jet_point jχ z).mul (jet_point jSf z))
    have scaled := j.smul (ν*w.sign)
    rw [abs_mul,abs_of_nonneg hn.1,(show |w.sign|=1 by cases w <;> norm_num [Wing.sign]),mul_one,max_eq_right A0,max_eq_right B0] at scaled
    have eq : completedBaseSpeed w ν buf.χ₁ Sf =
        (fun p => (ν*w.sign) • (1-buf.χ₁ p-buf.χ₁ p*Sf p)) := by
      funext p; rfl
    rw [eq]
    have e : (2:ℝ)^5=32 := by norm_num
    rw [e] at scaled
    exact scaled
  · refine jet_from_points fun z=> ?_
    have j1 := ((FiniteJetBound.const (C:=1) (1:ℝ) (by norm_num) 5 z).sub (jet_point jχ z)).smul old.κ
    have j2 := (jet_point jx z).smul (2*w.sign)
    have j3 := ((jet_point jχ z).mul (jet_point jSx z)).smul (ν*w.sign)
    rw [abs_of_pos old.κ_pos] at j1
    rw [abs_mul,(show |w.sign|=1 by cases w <;> norm_num [Wing.sign]),mul_one,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at j2
    rw [abs_mul,abs_of_nonneg hn.1,(show |w.sign|=1 by cases w <;> norm_num [Wing.sign]),mul_one,max_eq_right A0,max_eq_right B0] at j3
    have eq : completedNormalDamping w ν old.κ buf.χ₁ Sf =
        (fun p => old.κ • (1-buf.χ₁ p)-(2*w.sign) • (buf.χ₁ p*p.1)-
          (ν*w.sign) • (buf.χ₁ p*axisPartial (1,0) Sf p)) := by
      funext p; simp only [completedNormalDamping,smul_eq_mul]; ring
    rw [eq]
    refine ((j1.sub j2).sub j3).mono le_rfl ?_
    dsimp [Mc]
    nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤(2:ℝ)^5*A*B by positivity)]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.SharpSignedDefect
public import RKPilot.GeneralTableau.SharpRootTransfer
public import RKPilot.FoldProjection
public import RKPilot.FoldResidualStages

/-! Signed projection onto the frozen coefficient. The actual weights
are used in both the fold-dependent cubic and canonical quartic terms.
The remaining analytic error is kept as an explicit transport sum. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

def q10Constant {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) : ℝ :=
  -3*Cubic.beta T*(J.1 0+J.1 1)/8+
    (Cubic.alpha T/2+Cubic.beta T/4)*(J.1 4+J.1 5)

def q10Quadratic {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) : ℝ :=
  2*(Cubic.beta T-Cubic.alpha T)*(J.1 4+J.1 5)

theorem q10_even_test {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (z : ℝ) :
    Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) z =
      evenTest (q10Constant J T) (q10Quadratic J T) z := rfl

theorem q10_mass_coefficient {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) :
    (q10Constant J T+q10Quadratic J T/4)*Real.sqrt (Real.pi/2) =
      sectionResponseCoefficient J T/2 := by
  unfold q10Constant q10Quadratic sectionResponseCoefficient foldXi
  ring

theorem outward_gamma {n : ℕ} {T : Table n} (o : orderTwo T) (w : Wing) :
    FoldResidual.gamma (inverseTable (oriented T w)) = outward w*FoldResidual.gamma T := by
  cases w
  · change FoldResidual.gamma (inverseTable T) = -1*FoldResidual.gamma T
    rw [(FoldResidual.inverse_coefficients o).2.2,neg_one_mul]
  · change FoldResidual.gamma (inverseTable (inverseTable T)) = 1*FoldResidual.gamma T
    rw [(FoldResidual.inverse_coefficients (Cubic.inverse_coordinates o).1).2.2,
      (FoldResidual.inverse_coefficients o).2.2,neg_neg,one_mul]

/-- The precise local error still to be estimated. It is defined from
the actual real-cell defect, with the exact canonical height correction
and the two frozen signed polynomials removed. The polynomial source is
evaluated at the common target t. No division by H² occurs. -/
def signedLocalRemainder {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (w : Wing)
    (r H : ℝ) (F : Plane → Plane) (m f p v : ℝ → ℝ) (t s : ℝ) : ℝ :=
  correctedCellDefect H (heightShift T) (v t) (v s) (realCellDefect F m f p v H t s)+
    outward w*H^3*(r*Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t+
      H*FoldResidual.gamma T*FoldResidual.hermite t)

def projectionBudget {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (D : ℝ) : ℝ :=
  (|q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T|)*D

def shiftedShield {n : ℕ} (T : Table n) (U : Uniform) (Kf Kb : ℝ) : ℝ :=
  sectionShield U Kf Kb+comparisonAmplitude U Kf Kb*|heightShift T|

/-- Explicit residual transport on the same actual prefix. Bulk is
the sum of the signed local remainders, not the previous sum of
absolute cubic defects. Terminal is independent of that sum. -/
structure ActualSignedWing {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (U : Uniform)
    (w : Wing) (d r h L B Kb Db Kf K C a : ℝ) (M : Selection) (Y : Plane → ℝ)
    (bulk terminal : ℝ) : Prop where
  reading : ∃ k z N v,
    PaperStoppedChain T J U w d r h L 0 M k z ∧
    N ≤ k ∧ 0 < N ∧ U.δ/(4*r) ≤ z N ∧
    (∀ j < N, z j < U.δ/(4*r)) ∧ (∀ j ≤ N, z j ∈ innerInterval U r) ∧
    let m := scaledReading r (innerHeight M U w r) L
    let f := scaledReading r Y L
    let p := spatialSlope J w r L f
    let F := scaledRates J w r L
    let H := h*r
    let A := fun j => alignedFactor H (v (z j)) (v (z (j+1)))
    let P := fun j => ∏ k ∈ range j,A k
    let rho := fun j => realCellDefect F m f p v H (z j) (z (j+1))
    let res := fun j => signedLocalRemainder J T w r H F m f p v (z j) (z (j+1))
    let D := fun j => m (z j)-f (z j)-heightShift T*H^2
    (∀ t ∈ innerInterval U r,
      (F (t,m t)).2-p t*(F (t,m t)).1 = v t*(m t-f t) ∧ (m t=f t → v t=flowNormalColumn J w r L f t)) ∧
    (∀ j < N, D j = A j*D (j+1)+correctedCellDefect H (heightShift T) (v (z j)) (v (z (j+1))) (rho j)) ∧
    (∀ j ≤ N, 0 < P j ∧ P j ≤ comparisonAmplitude U Kf Kb*Real.exp (-comparisonExponent*(z j)^2)) ∧
    (∀ j < N,
      let t := z j
      let s := z (j+1)
      let X := (t,m t)
      let Q := (s,m s)
      let T' := inverseTable (oriented T w)
      ∃ Z : Fin n → Plane,
        Stages T'.1 F H X Z ∧ Q = stepOutput T'.2.1 F H X Z ∧
        (1+H*v t/2)*correctedCellDefect H (heightShift T) (v t) (v s) (rho j) =
          f s-f t-(s-t)/2*(p t+p s)-slowStageRemainder T' F H X Q Z+
          (p t+p s)/2*fastStageRemainder T' F H X Q Z-
          H/4*((F Q).1-(F X).1)*(p s-p t)+heightShift T*H^3*((p t+p s)/2-(v t+v s)/2)) ∧
    terminal = P N*D N ∧ bulk = (∑ j ∈ range N,P j*res j) ∧
    -- A proved transport implication, not a hypothesis that the
    -- actual local remainder is small.
    (∀ A₀ ≥ (0:ℝ), ∀ p₀ : ℕ, (∀ j < N, |res j| ≤ A₀*H^3*r^2*(1+z (j+1))^p₀) →
      |bulk| ≤ A₀*comparisonAmplitude U Kf Kb*momentBudget comparisonExponent p₀*r^2*H^2)
  projection :
    |(innerHeight M U w r (0,L)-Y (0,L))/r^2-heightShift T*(h*r)^2+
      outward w*(sectionResponseCoefficient J T/2)*r*(h*r)^2-(terminal+bulk)| ≤
      projectionBudget J T (actualMomentBudget U B Kb Db Kf K C a)*r^2*(h*r)^2
  shielding : |terminal| ≤ shiftedShield T U Kf Kb*Real.exp (-shieldDecay U/r^2)

set_option maxHeartbeats 1800000 in
/-- Unconditional signed projection on the actual selected pair.
The two polynomial signed modes are integrated on the genuine
chain. The leftover local error remains a named transported sum. -/
theorem actual_signed_wing_projection {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {w : Wing} {d r h L B Kb Db Kf K C a : ℝ} {M : Selection} {Y : Plane → ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1) (valid : U.valid)
    (region : U.stageRegion = Metric.ball 0 d) (ord : orderTwo T)
    (pref : ActualMomentPrefix T J U w d r h L B Kb Db Kf K C a M Y) :
    ∃ bulk terminal, ActualSignedWing J T U w d r h L B Kb Db Kf K C a M Y bulk terminal := by
  classical
  let H := h*r
  let m := scaledReading r (innerHeight M U w r) L
  let f := scaledReading r Y L
  let p := spatialSlope J w r L f
  let F := scaledRates J w r L
  let q := heightShift T
  let γ := FoldResidual.gamma T
  let Q := Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T)
  let Ψ := FoldResidual.hermite
  let S := sectionResponseCoefficient J T
  let Dm := actualMomentBudget U B Kb Db Kf K C a
  let A₀ := |q10Constant J T|+|q10Quadratic J T|
  let amp := comparisonAmplitude U Kf Kb
  have amp0 : 0 ≤ amp := (Real.exp_pos _).le
  have Hp : 0 < H := by unfold H; positivity
  have Hr : H ≤ r := by dsimp [H]; simpa using mul_le_mul_of_nonneg_right h1 rp.le
  have H1 := Hr.trans r1
  have sig : |outward w| = 1 := outward_abs w
  obtain ⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,columns,state,normal,meshJet,cells,endGap,weights,prod,shield,green,moments⟩ :=
    pref.transport
  dsimp only at columns cells weights shield moments
  let A := fun j => alignedFactor H (v (z j)) (v (z (j+1)))
  let P := fun j => ∏ k ∈ range j,A k
  let ρ := fun j => realCellDefect F m f p v H (z j) (z (j+1))
  let R := fun j => correctedCellDefect H q (v (z j)) (v (z (j+1))) (ρ j)
  let res := fun j => signedLocalRemainder J T w r H F m f p v (z j) (z (j+1))
  let D := fun j => m (z j)-f (z j)-q*H^2
  let terminal := P N*D N
  let bulk := ∑ j ∈ range N,P j*res j
  let Iq := H*(∑ j ∈ range N,P j*Q (z j))
  let Iψ := H*(∑ j ∈ range N,P j*Ψ (z j))
  have zero : z 0 = 0 := chain.node0.trans (zero_div _)
  have mesh (j : ℕ) (hj : j < N) := chain.mesh j (hj.trans_le Nk)
  have abscissa (j : ℕ) (hj : j < N) : z j ∈ Icc (z j) (z (j+1)) :=
    ⟨le_rfl,by linarith only [(mesh j hj).1,Hp]⟩
  have momentQ : |Iq-S/2| ≤ A₀*Dm*r := by
    have b := moments z abscissa (q10Constant J T) (q10Quadratic J T)
    rw [q10_mass_coefficient J T] at b
    simpa only [Iq,S,A₀,Q,P,A,H,Dm,q10_even_test] using b
  have momentH : |Iψ| ≤ (5/4)*Dm*r := by
    have b := moments z abscissa (-1/4) 1
    have eq (t : ℝ) : evenTest (-1/4) 1 t = Ψ t := by unfold evenTest Ψ FoldResidual.hermite; ring
    simp_rw [eq] at b
    norm_num at b
    simpa [Iψ,H,abs_mul,abs_of_pos hp,abs_of_pos rp,Dm,P,A] using b
  have cell (j : ℕ) (hjN : j < N) : D j = A j*D (j+1)+R j :=
    corrected_cell_identity (q := q) (cells j hjN).1
  have sumgreen : D 0 = terminal+∑ j ∈ range N,P j*R j := endpoint_green cell
  have eq : D 0+outward w*(S/2)*r*H^2-(terminal+bulk) =
      -outward w*r*H^2*(Iq-S/2)-outward w*H^3*γ*Iψ := by
    have sum : bulk = (∑ j ∈ range N,P j*R j)+outward w*r*H^2*Iq+
        outward w*H^3*γ*Iψ := by
      have term (j : ℕ) : P j*res j =
          P j*R j+(outward w*H^3*r)*(P j*Q (z j))+(outward w*H^4*γ)*(P j*Ψ (z j)) := by
        unfold res R signedLocalRemainder q Q γ Ψ
        ring
      unfold bulk Iq Iψ
      simp_rw [term,sum_add_distrib,← mul_sum]
      ring
    rw [sumgreen,sum]
    ring
  have qB := mul_le_mul_of_nonneg_left momentQ (show 0 ≤ r*H^2 by positivity)
  have hB := mul_le_mul_of_nonneg_left momentH (show 0 ≤ H^3*|γ| by positivity)
  have d0 : 0 ≤ Dm := by
    have b := moments z abscissa 1 0
    norm_num at b
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans b) rp
  have γB : H^3*(|γ| *(5/4)*Dm*r) ≤ (5/4)*|γ| *Dm*r^2*H^2 := by
    have b := mul_le_mul_of_nonneg_right Hr (show 0 ≤ (5/4)*|γ| *Dm*r*H^2 by positivity)
    nlinarith only [b]
  have proj : |D 0+outward w*(S/2)*r*H^2-(terminal+bulk)| ≤
      projectionBudget J T Dm*r^2*H^2 := by
    rw [eq]
    have b := abs_sub (-outward w*r*H^2*(Iq-S/2)) (outward w*H^3*γ*Iψ)
    rw [abs_mul,abs_mul,abs_mul,abs_neg,sig,one_mul,abs_of_pos rp,abs_of_nonneg (sq_nonneg H),
      abs_mul,abs_mul,abs_mul,sig,one_mul,abs_of_pos (pow_pos Hp 3)] at b
    unfold projectionBudget
    change _ ≤ (A₀+(5/4)*|γ|)*Dm*r^2*H^2
    nlinarith only [b,qB,hB,γB]
  have endWeight : |P N| ≤ amp*Real.exp (-shieldDecay U/r^2) := by
    rw [abs_of_pos (weights N le_rfl).1]
    have a : 0 < comparisonExponent := by norm_num [comparisonExponent]
    have tail : Real.exp (-comparisonExponent*(z N)^2) ≤ Real.exp (-shieldDecay U/r^2) := by
      apply Real.exp_le_exp.mpr
      have e := pow_le_pow_left₀ (show 0 ≤ U.δ/(4*r) by have := valid.1; positivity) stop 2
      have q : shieldDecay U/r^2 = comparisonExponent*(U.δ/(4*r))^2 := by unfold shieldDecay; ring
      rw [neg_div,q]
      nlinarith only [mul_le_mul_of_nonneg_left e a.le]
    exact (weights N le_rfl).2.trans (mul_le_mul_of_nonneg_left tail (Real.exp_pos _).le)
  have endBound : |terminal| ≤ shiftedShield T U Kf Kb*Real.exp (-shieldDecay U/r^2) := by
    have id : terminal = P N*(m (z N)-f (z N))-P N*q*H^2 := by dsimp [terminal,D]; ring
    rw [id]
    have a : |P N*(m (z N)-f (z N))| ≤ sectionShield U Kf Kb*Real.exp (-shieldDecay U/r^2) := shield
    have b : |P N*q*H^2| ≤ amp*|q| *Real.exp (-shieldDecay U/r^2) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg H)]
      have H2 : H^2 ≤ 1 := by nlinarith only [mul_le_mul H1 H1 Hp.le zero_le_one]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right endWeight (abs_nonneg _)) H2 (sq_nonneg H) (by positivity)).trans_eq (by ring)
    exact ((abs_sub ..).trans (add_le_add a b)).trans_eq (by unfold shiftedShield q amp; ring)
  refine ⟨bulk,terminal,⟨?_,?_,endBound⟩⟩
  · refine ⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,
      (fun t ht => ⟨(columns t ht).1,(columns t ht).2.2.2⟩),cell,weights,?_,rfl,rfl,?_⟩
    · intro j hj
      have den : 1+H*v (z j)/2 ≠ 0 := by
        intro eq
        have b : 0 < A j := (cells j hj).2.1
        unfold A alignedFactor at b
        rw [eq,div_zero] at b
        exact (lt_irrefl 0) b
      exact actual_signed_stage_identity rp hp region ord chain (hj.trans_le Nk) den
    · intro D₀ D00 p₀ err
      have each (j : ℕ) (hj : j ∈ range N) :
          |P j*res j| ≤ D₀*amp*H^3*r^2*(Real.exp (-comparisonExponent*(z j)^2)*(1+z (j+1))^p₀) := by
        have hn := mem_range.mp hj
        rw [abs_mul,abs_of_pos (weights j hn.le).1]
        exact (mul_le_mul (weights j hn.le).2 (err j hn) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have b := (abs_sum_le_sum_abs ..).trans (sum_le_sum each)
      rw [← mul_sum] at b
      have tot := mesh_gaussian_sum (show 0 < comparisonExponent by norm_num [comparisonExponent]) Hp H1 zero
        (fun j hj => (nodes j hj).1) mesh p₀
      have c := mul_le_mul_of_nonneg_left tot (show 0 ≤ D₀*amp*H^2*r^2 by positivity)
      change |∑ j ∈ range N,P j*res j| ≤ _
      nlinarith only [b,c]
  · have id : D 0 = (innerHeight M U w r (0,L)-Y (0,L))/r^2-q*H^2 := by
      unfold D m f scaledReading
      rw [zero,sub_div]
    rwa [id] at proj

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp

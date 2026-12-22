module
public import RKPilot.GeneralTableau.NumericTransport
public import RKPilot.GeneralTableau.FlowRootInterface

/-! An absolute uniform comparison on the actual selected inner pair.
The continuous graph is only available through δ/(2r). We use a prefix
of the actual first stopped RK orbit, ending just after δ/(4r),
rather than imposing an enhanced continuation of that flow graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback ParallelWeightedTransport
open scoped ContDiff
noncomputable section

theorem actual_inner_prefix {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {U : Uniform} {w : Wing} {M : Selection} {r h d L : ℝ} {k : ℕ} {z : ℕ → ℝ}
    (valid : U.valid) (rp : 0 < r) (_hp : 0 < h)
    (cap : 3*(h*r) ≤ U.δ/(4*r))
    (c : PaperStoppedChain T J U w d r h L 0 M k z) :
    ∃ N ≤ k, 0 < N ∧ z N ∈ Icc (U.δ/(4*r)) (U.δ/(2*r)) ∧
      (∀ j < N, z j < U.δ/(4*r)) ∧ ∀ j ≤ N, z j ∈ innerInterval U r := by
  have zp : 0 < U.δ/(4*r) := div_pos valid.1 (by positivity)
  have zero : z 0 = 0 := c.node0.trans (zero_div _)
  have reach : ∃ j, j ≤ k ∧ U.δ/(4*r) ≤ z j := by
    refine ⟨k,le_rfl,?_⟩
    have e := c.terminal.1
    apply le_trans _ e
    have f : U.δ/(4*r) ≤ (3*U.δ/4)/r := by
      apply (le_div_iff₀ rp).mpr
      have id : U.δ/(4*r)*r = U.δ/4 := by field_simp [rp.ne']
      rw [id]; linarith only [valid.1]
    exact f
  classical
  let N := Nat.find reach
  have hN : N ≤ k ∧ U.δ/(4*r) ≤ z N := Nat.find_spec reach
  have Np : 0 < N := by
    by_contra! h
    have e : N = 0 := Nat.eq_zero_of_le_zero h
    have d := hN.2
    rw [e,zero] at d
    linarith only [d,zp]
  have before (j : ℕ) (hj : j < N) : z j < U.δ/(4*r) := by
    by_contra! h
    exact (Nat.find_min reach hj) ⟨hj.le.trans hN.1,h⟩
  have endpt : z N ≤ U.δ/(2*r) := by
    obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero Np.ne'
    have e := c.mesh i (by omega : i < k)
    have b := before i (by omega)
    have id : U.δ/(2*r) = 2*(U.δ/(4*r)) := by ring
    rw [id,eq]
    linarith only [e.2,b,cap]
  refine ⟨N,hN.1,Np,⟨hN.2,endpt⟩,before,?_⟩
  intro j hj
  have lo := (c.nodes j (hj.trans hN.1)).1
  rcases lt_or_eq_of_le hj with lt|eq
  · exact ⟨lo,(before j lt).le.trans (by rw [show U.δ/(2*r)=2*(U.δ/(4*r)) by ring]; linarith only [zp])⟩
  · exact ⟨lo,eq ▸ endpt⟩

def comparisonExponent : ℝ := 1/55296

def comparisonAmplitude (U : Uniform) (Kf K : ℝ) : ℝ :=
  Real.exp ((12*normalLoss U Kf K)^2/(4*comparisonExponent))

def sectionBulk (U : Uniform) (B K D Kf : ℝ) : ℝ :=
  chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D*
    (32*4^5*comparisonAmplitude U Kf K*gaussianPowerBudget comparisonExponent)

def sectionShield (U : Uniform) (Kf K : ℝ) : ℝ :=
  2*pointTubeBudget U*comparisonAmplitude U Kf K

def shieldDecay (U : Uniform) : ℝ := comparisonExponent*(U.δ/4)^2

theorem section_budgets_nonneg (U : Uniform) {B K D Kf : ℝ} (B0 : 0 ≤ B) (K0 : 0 ≤ K)
    (D0 : 0 ≤ D) (_Kf0 : 0 ≤ Kf) :
    0 ≤ sectionBulk U B K D Kf ∧ 0 ≤ sectionShield U Kf K := by
  have P0 : 0 ≤ pointSizeBudget U K := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
  have C := (comparisonScale_ge B0 K0 D0 P0).1
  have E0 : 0 ≤ chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D :=
    chordResidualBudget_nonneg B0 (zero_le_one.trans C) D0
  unfold sectionBulk sectionShield comparisonAmplitude pointTubeBudget gaussianPowerBudget comparisonExponent detuningWidth
  exact ⟨by positivity,by positivity⟩

/-- Actual Green formula, on a prefix of the paper's unique first
stopped numerical chain. The columns and residuals come from the same
fixed z readings of the original pair, including the section at 0. -/
structure ActualPrefixComparison {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (U : Uniform)
    (w : Wing) (d r h L B K D Kf : ℝ) (M : Selection) (Y : Plane → ℝ) : Prop where
  transport : ∃ (k : ℕ) (z : ℕ → ℝ) (N : ℕ) (v : ℝ → ℝ),
    PaperStoppedChain T J U w d r h L 0 M k z ∧
    N ≤ k ∧ 0 < N ∧ U.δ/(4*r) ≤ z N ∧
    (∀ j < N, z j < U.δ/(4*r)) ∧
    (∀ j ≤ N, z j ∈ innerInterval U r) ∧
    let m := scaledReading r (innerHeight M U w r) L
    let f := scaledReading r Y L
    let p := spatialSlope J w r L f
    let F := scaledRates J w r L
    let A := fun j => alignedFactor (h*r) (v (z j)) (v (z (j+1)))
    let ρ := fun j => realCellDefect F m f p v (h*r) (z j) (z (j+1))
    let e := fun j => m (z j)-f (z j)
    (∀ t ∈ innerInterval U r,
      (F (t,m t)).2-p t*(F (t,m t)).1 = v t*(m t-f t) ∧
      t/2304-normalLoss U Kf K*r ≤ v t ∧ |v t| ≤ normalUpper U K*(1+t)) ∧
    (∀ j < N, e j = A j*e (j+1)+ρ j ∧ 0 < A j ∧
      Real.log (A j) ≤ -(1/4608:ℝ)*(h*r)*z (j+1)+(3*normalLoss U Kf K/2)*(h*r) ∧
      |ρ j| ≤ chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D*
        (1+z (j+1))^5*(h*r)^3) ∧
    |e N| ≤ 2*pointTubeBudget U ∧
    (∀ j ≤ N, 0 < ∏ k ∈ Finset.range j,A k ∧
      (∏ k ∈ Finset.range j,A k) ≤ comparisonAmplitude U Kf K*Real.exp (-comparisonExponent*(z j)^2)) ∧
    |(∏ j ∈ Finset.range N,A j)*e N| ≤ sectionShield U Kf K*Real.exp (-shieldDecay U/r^2) ∧
    (∑ j ∈ Finset.range N, |(∏ k ∈ Finset.range j,A k)*ρ j|) ≤ sectionBulk U B K D Kf*(h*r)^2 ∧
    e 0 = (∏ j ∈ Finset.range N,A j)*e N+
      ∑ j ∈ Finset.range N,(∏ k ∈ Finset.range j,A k)*ρ j
  value : |innerHeight M U w r (0,L)-Y (0,L)| ≤ r^2*(
    sectionBulk U B K D Kf*(h*r)^2+sectionShield U Kf K*Real.exp (-shieldDecay U/r^2))

set_option maxHeartbeats 1400000 in
/-- The real comparison of the two selected graphs: a uniform quadratic
bulk bound in H=hr and an absolute, separately shielded terminal term.
This is weaker by one power of r in inner height than the signed
profile required for the full displacement law. -/
theorem actual_prefix_comparison {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {T : Table n} {U : Uniform} {w : Wing} {M : Selection} {Y : Plane → ℝ}
    {a K D B d r h L Kf Df Kg B₁ Bll : ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid) (crit : critical J U φ)
    (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ a/2)
    (rp : 0 < r) (r1 : r ≤ 1) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ a/2) (lp : |r^2*L| ≤ a/2)
    (B0 : 0 ≤ B) (D0 : 0 ≤ D) (Kf0 : 0 ≤ Kf)
    (small : StepSmall B K h) (normalSmall : h*normalUpper U K*(1+U.δ/2) ≤ 1)
    (cap : 3*(h*r) ≤ U.δ/(4*r))
    (row : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B) (ord : orderTwo T)
    (wt : ∑ i, |T.2.1 i| ≤ B)
    (reg : ∀ q : Plane × Plane, ‖q‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q : Plane × Plane, ‖q‖ < a → ‖fderiv ℝ (physicalRates J) q‖ ≤ K)
    (lip : ∀ p q : Plane × Plane, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (g : InnerFlowWing J φ U w d r Kg B₁ Bll Y)
    (rates : ActualResponseBounds J φ U w r Kf Df Y)
    (chains : ∀ l ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2), ∃ k z, PaperStoppedChain T J U w d r h l u M k z) :
    ActualPrefixComparison T J U w d r h L B K D Kf M Y := by
  let H := h*r
  let Xm := innerHeight M U w r
  let m := scaledReading r Xm L
  let f := scaledReading r Y L
  let p := spatialSlope J w r L f
  let V := scaledRates J w r L
  let Bc := chordResidualBudget B (comparisonScale B K D (pointSizeBudget U K)) D
  let K0 := zero_le_one.trans box.bound_one
  have hp := small.positive
  have Hp : 0 < H := by dsimp [H]; positivity
  have H1 : H ≤ 1 := by dsimp [H]; nlinarith only [mul_le_mul small.upper r1 rp.le zero_le_one]
  have jets := actual_scaled_field_jets (L := L) hΩ hn hj rp r1 box.radius_pos K0 D0 reg db lip w
  have bm := actual_numerical_reading box hΩ hn hj valid crit region dp da rp r1 hl ep lp B0 small row inv ord wt chains
  have bf : ScaledReadingBounds J φ U w a d r L K f := by
    apply actual_reading_bounds box hΩ hn hj valid crit region dp da rp r1 hl ep lp
      (fun z hz => g.room (z,L) ⟨hz,hl⟩)
    intro z hz
    have e := (g.tangent (z,L) ⟨hz,hl⟩).1
    change (parts J (r^2) (r^2*L) (innerPoint w r Y (z,L))).1 ∈ Icc (r^2/8) (3*r^2) at e
    exact ⟨by linarith only [e.1,sq_nonneg r],by linarith only [e.2,sq_nonneg r]⟩
  have flow := actual_flow_spatial box hn hj rp Kf0 hl g rates bf reg db
  obtain ⟨v,columns⟩ := actual_normal_columns box hj rp r1 Kf0 bm bf
    (fun z hz => (flow z hz).2.1) (fun z hz => (flow z hz).2.2.2)
  obtain ⟨k,z,chain⟩ := chains L hl 0 ⟨le_rfl,(half_pos valid.1).le⟩
  obtain ⟨N,Nk,Np,stop,first,nodes⟩ := actual_inner_prefix valid rp hp cap chain
  have mesh (j : ℕ) (hj : j < N) := chain.mesh j (hj.trans_le Nk)
  have zero : z 0 = 0 := chain.node0.trans (zero_div _)
  obtain ⟨ord',row',wt'⟩ := outward_table ord row inv wt w
  let A := fun j => alignedFactor H (v (z j)) (v (z (j+1)))
  let rho := fun j => realCellDefect V m f p v H (z j) (z (j+1))
  let e := fun j => m (z j)-f (z j)
  have C0 : 0 ≤ comparisonScale B K D (pointSizeBudget U K) := by
    have P0 : 0 ≤ pointSizeBudget U K := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
    exact zero_le_one.trans (comparisonScale_ge B0 K0 D0 P0).1
  have cells (j : ℕ) (hjN : j < N) :
      e j = A j*e (j+1)+rho j ∧ 0 < A j ∧
      Real.log (A j) ≤ -(1/4608:ℝ)*H*z (j+1)+(3*normalLoss U Kf K/2)*H ∧
      |rho j| ≤ Bc*(1+z (j+1))^5*H^3 := by
    have br := (chain.return_branch j (hjN.trans_le Nk) _).mpr rfl
    change branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L)) U.stageRegion (-w.sign) h
      (innerPoint w r Xm (z j,L)) (innerPoint w r Xm (z (j+1),L)) at br
    rw [region,show -w.sign = outward w by cases w <;> norm_num [Wing.sign,outward],
      ← chart_reading rp w Xm L (z j),← chart_reading rp w Xm L (z (j+1))] at br
    have ff := actual_aligned_cell box hΩ hn hj rp r1 dp da ep lp B0 D0 Kf0 small normalSmall row' ord' wt' jets bm bf
      (fun z hz => ⟨(flow z hz).1,(flow z hz).2.1,(flow z hz).2.2.1,(flow z hz).2.2.2.1⟩)
      columns (nodes j hjN.le) (nodes (j+1) (by omega)) (mesh j hjN) br
    exact ⟨ff.1,ff.2.1,ff.2.2.1,ff.2.2.2.trans (mul_le_mul_of_nonneg_right
      (cell_budget_power B0 C0 D0 (by linarith only [(nodes (j+1) (by omega : j+1 ≤ N)).1])) (pow_nonneg Hp.le 3))⟩
  have terminal : |e N| ≤ 2*pointTubeBudget U := by
    have a := bm.tube (z N) (nodes N le_rfl)
    have b := bf.tube (z N) (nodes N le_rfl)
    have q := abs_sub (r^2*m (z N)-φ (outward w*(r*z N))) (r^2*f (z N)-φ (outward w*(r*z N)))
    rw [show r^2*m (z N)-φ (outward w*(r*z N))-(r^2*f (z N)-φ (outward w*(r*z N))) =
      r^2*e N by dsimp [e]; ring,abs_mul,abs_of_nonneg (sq_nonneg r)] at q
    apply le_of_mul_le_mul_left (a := r^2) _ (sq_pos_of_pos rp)
    change |r^2*m (z N)-φ (outward w*(r*z N))| ≤ pointTubeBudget U*r^2 at a
    change |r^2*f (z N)-φ (outward w*(r*z N))| ≤ pointTubeBudget U*r^2 at b
    nlinarith only [q,a,b]
  let b := transportRates U Kf K Kf0 K0
  have Bc0 := chordResidualBudget_nonneg B0 C0 D0
  obtain ⟨weights,endTerm,bulkSum,bound⟩ := actual_weighted_transport b rfl rfl Hp H1 Bc0
    (by unfold pointTubeBudget detuningWidth; positivity : 0 ≤ 2*pointTubeBudget U)
    zero (fun j hj => (nodes j hj).1) mesh (fun j hj => (cells j hj).1)
    (fun j hj => ⟨(cells j hj).2.1,(cells j hj).2.2.1⟩)
    (fun j hj => (cells j hj).2.2.2) terminal
  have exponent : b.exponent = comparisonExponent := by norm_num [b,transportRates,Rates.exponent,comparisonExponent]
  have amplitude : transportAmplitude b = comparisonAmplitude U Kf K := by
    unfold transportAmplitude comparisonAmplitude
    rw [exponent]
    congr 1
    have l : b.loss/b.lower = 12*normalLoss U Kf K := by dsimp [b,transportRates]; ring
    rw [l]
  have bulk : Bc*bulkFactor b = sectionBulk U B K D Kf := by unfold bulkFactor sectionBulk; rw [amplitude,exponent]
  have shield : (2*pointTubeBudget U)*transportAmplitude b = sectionShield U Kf K := by unfold sectionShield; rw [amplitude]
  rw [bulk,shield,exponent] at bound
  rw [amplitude,exponent] at weights
  rw [shield,exponent] at endTerm
  rw [bulk] at bulkSum
  have tail : Real.exp (-comparisonExponent*(z N)^2) ≤ Real.exp (-shieldDecay U/r^2) := by
    apply Real.exp_le_exp.mpr
    have z0 : 0 ≤ U.δ/(4*r) := div_nonneg valid.1.le (by positivity)
    have sq := pow_le_pow_left₀ z0 stop.1 2
    have exp0 : 0 ≤ comparisonExponent := by norm_num [comparisonExponent]
    have e := mul_le_mul_of_nonneg_left sq exp0
    have id : shieldDecay U/r^2 = comparisonExponent*(U.δ/(4*r))^2 := by unfold shieldDecay; field_simp [rp.ne']
    rw [neg_div,id]; linarith only [e]
  have v0 := bound.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left tail
    (section_budgets_nonneg U B0 K0 D0 Kf0).2))
  rw [show e 0 = (Xm (0,L)-Y (0,L))/r^2 by dsimp [e,m,f,scaledReading]; rw [zero]; ring,
    abs_div,abs_of_nonneg (sq_nonneg r),div_le_iff₀ (sq_pos_of_pos rp)] at v0
  have endBound := endTerm.trans (mul_le_mul_of_nonneg_left tail (section_budgets_nonneg U B0 K0 D0 Kf0).2)
  refine ⟨⟨k,z,N,v,chain,Nk,Np,stop.1,first,nodes,columns,cells,terminal,weights,endBound,bulkSum,
    endpoint_green (fun j hj => (cells j hj).1)⟩,?_⟩
  exact v0.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.NumericRoot

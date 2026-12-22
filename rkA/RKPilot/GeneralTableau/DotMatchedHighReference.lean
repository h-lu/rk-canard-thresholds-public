module
public import RKPilot.GeneralTableau.DotMatchedShiftedBase
import all RKPilot.GeneralTableau.GraphTransform

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ν h A κ C ℓ K Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {w : Wing} {d M F₀ : ℝ} {a1 : 1 ≤ A} {χ g : Plane → ℝ}
  {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}


/-- The inward margin h, together with the lower derivative 1-3h,
leaves a fixed margin on the entire invariant graph. -/
theorem fixed_graph_margin
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (fixed : invariantStripGraph E P A S) (fw : ∀ z, e z = E (S z) z)
    (hp : 0 < h) (h3 : h ≤ 1/3) : ∀ z, |S z| ≤ A-1/3 := by
  let R := Set.range (fun z => |S z|)
  let a := sSup R
  have ne : R.Nonempty := ⟨_,0,rfl⟩
  have bd : BddAbove R := ⟨A,by rintro _ ⟨z,rfl⟩; exact fixed.1 z⟩
  have le (z) : |S z| ≤ a := le_csSup bd ⟨z,rfl⟩
  have pos : 0 ≤ 1-3*h := by linarith only [h3]
  have key : a ≤ A-h-(1-3*h)*(A-a) := by
    refine csSup_le ne ?_
    rintro _ ⟨y,rfl⟩
    let z := e.symm y
    have eq : S y=P z (S z) := by
      have q := fixed.2.1 z
      change S (E (S z) z) = _ at q
      rwa [← fw,show e z=y from e.apply_symm_apply _] at q
    obtain ⟨reg,lo,_,inside⟩ := c.fixed.normal.2.2.2 z
    have sec (x t : ℝ) (xt : x ≤ t) : (1-3*h)*(t-x) ≤ P z t-P z x := by
      rcases xt.eq_or_lt with rfl|xt
      · simp
      obtain ⟨u,_,eu⟩ := exists_deriv_eq_slope (P z) xt reg.continuous.continuousOn
        ((reg.differentiable (by decide)).differentiableOn)
      exact (le_div_iff₀ (sub_pos.mpr xt)).mp ((lo u).1.trans_eq eu)
    have hi := (abs_le.mp (inside A (abs_le.mpr ⟨by linarith,le_rfl⟩))).2
    have lower := (abs_le.mp (inside (-A) (abs_le.mpr ⟨le_rfl,by linarith⟩))).1
    have t := abs_le.mp (fixed.1 z)
    have m := abs_le.mp (le z)
    change |S y| ≤ _
    rw [eq]
    apply abs_le.mpr
    constructor
    · linarith only [lower,sec _ _ t.1,mul_le_mul_of_nonneg_left m.1 pos]
    · linarith only [hi,sec _ _ t.2,mul_le_mul_of_nonneg_left m.2 pos]
  have bound : a ≤ A-1/3 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [key]
  exact fun z => (le z).trans bound

set_option maxHeartbeats 1300000 in
/-- Extra regularity is needed only for the zero-shift limit. -/
theorem zero_shift_jets {S₀ : Plane → ℝ}
    (sh : ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e) (zero : g=0)
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 13)
    (hp : 0<h) (h3 : h ≤ 1/3) (kp : 0<κ) (cp : 0<C) (qp : 0≤Q) (lp : 0<ℓ)
    (vb : ν∈Icc 0 1) :
    boundedJointJet 13 (graphJetBudget A ℓ (C+1) Q κ 13) S ∧ ∀ z, |S z| ≤ A-1/3 := by
  have eq : translatedHeight P g = P := by subst g; funext z v; exact add_zero _
  have strip := sh.strip
  have step := sh.step
  have fixed := sh.fixed
  rw [eq] at strip step fixed
  have high : ContDiff ℝ 13 (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)) := by
    rw [show (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)) = D from
      funext fun s => (c.forward _ _).symm]
    exact c.smooth.of_le (by simp)
  have same : imageGraph P S e = S := by
    funext z
    change P (e.symm z) (S (e.symm z)) = S z
    rw [← fixed.2.1,← step.inverse.forward,e.apply_symm_apply]
  have sl := step.slope
  rw [same] at sl
  obtain ⟨reg,first⟩ := strip.smooth_graph (n₀:=13) (by decide) high le_rfl sh.rates step sl
    fixed hp kp (by positivity) vb.1 lp
  have bounds := strip.uniform_jets (n₀:=13) high le_rfl sh.rates step fixed reg first jets
    hp (by linarith) kp (by positivity) qp vb
  exact ⟨⟨reg,bounds⟩,fixed_graph_margin (e:=e) c fixed step.inverse.forward hp h3⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

module
public import RKPilot.GeneralTableau.DotMatchedStripBounds
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Strictly between the closed physical collar and normalBase. -/
def collarCore (U : Uniform) (w : Wing) :=
  ball (-w.sign*(5*U.δ/4)) (97*U.δ/128) ×ˢ
    ball ((U.Llo+U.Lhi)/2) ((U.Lhi-U.Llo)/2+1/8)

theorem collar_inside_core {U : Uniform} (valid : U.valid) (w : Wing) :
    collar U.δ w ×ˢ Icc U.Llo U.Lhi ⊆ collarCore U w := by
  rintro ⟨x,L⟩ ⟨hx,hL⟩
  obtain ⟨l,r⟩ := hL
  have dp := valid.1
  constructor <;> rw [mem_ball,Real.dist_eq]
  · cases w <;> obtain ⟨l',r'⟩ := hx <;> dsimp [collar,Wing.sign] at * <;>
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · dsimp at *; exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem core_inside_base {U : Uniform} (valid : U.valid) (w : Wing) :
    collarCore U w ⊆ normalBase U w :=
  Set.prod_mono (ball_subset_ball (by linarith only [valid.1])) (ball_subset_ball (by linarith))

/-- The allowed source is a function of the old base, independent of
the input height. It vanishes on the fixed open neighbourhood of the closed collar. -/
structure CollarShift (U : Uniform) (w : Wing) (M h : ℝ) (g : Plane → ℝ) : Prop where
  jets : boundedJointJet 7 (M*h^2) g
  physical : ∀ z ∈ collarCore U w, g z = 0
  exterior : ∀ z, z ∉ chartRectangle U → g z = 0

def translatedHeight (P : Plane → ℝ → ℝ) (g : Plane → ℝ) (z : Plane) (v : ℝ) :=
  P z v + g z

variable {ν h A κ C ℓ K Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {w : Wing} {d M F₀ : ℝ} {a1 : 1 ≤ A} {χ g : Plane → ℝ}
  {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}

theorem CollarShift.size (shift : CollarShift U w M h g) (z : Plane) : |g z| ≤ M*h^2 := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using shift.jets.2 z 0 (by decide)

theorem CollarShift.slope (shift : CollarShift U w M h g) : graphSlope (M*h^2) g := by
  intro z x
  rw [← Real.norm_eq_abs]
  apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => shift.jets.1.differentiable (by decide) y) _ (mem_univ _) (mem_univ _)
  intro y _
  rw [← norm_iteratedFDeriv_one]
  exact shift.jets.2 y 1 (by decide)

theorem CollarShift.strip (shift : CollarShift U w M h g)
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (hp : 0 < h) (vp : 0 ≤ ν) (small : M*h ≤ 1/2) :
    StripMap U E (translatedHeight P g) ν h A κ (C+1) ∧
    (∀ z v, |v| ≤ A → |translatedHeight P g z v| ≤ A-h/2) := by
  have ambient : ContDiff ℝ 7 (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)) := by
    rw [show (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)) = D from
      funext fun s => (c.forward _ _).symm]
    exact c.smooth.of_le (by simp)
  have cap : M*h^2 ≤ h/2 := by linarith only [mul_le_mul_of_nonneg_right small hp.le]
  have bk : C*h*ν ≤ (C+1)*h*ν := by linarith only [mul_nonneg hp.le vp]
  refine ⟨⟨⟨fun v z x => (c.graphBlocks.base v z x).trans (mul_le_mul_of_nonneg_right bk
    (norm_nonneg _)),fun z v u => (c.graphBlocks.height z v u).trans
    (mul_le_mul_of_nonneg_right bk (abs_nonneg _)),?_,?_⟩,
    ambient.fst.prodMk (ambient.snd.add (shift.jets.1.comp contDiff_fst)),?_⟩,?_⟩
  · intro v z x
    unfold translatedHeight
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (((add_le_add (c.graphBlocks.normalBase v z x) (shift.slope z x))).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [cap,hp]) (norm_nonneg _)))
  · intro z v u
    rw [translatedHeight,translatedHeight,add_sub_add_right_eq_sub]
    exact c.graphBlocks.normalHeight z v u
  · intro z hz v
    have zero : χ z = 0 := by
      by_contra nz
      obtain ⟨a,b⟩ := cut.support z nz
      exact hz ⟨abs_le.mp a.1,b⟩
    constructor
    · rw [c.fixed.cutoff,zero]; simp
    intro hv
    rw [translatedHeight,shift.exterior z hz,(c.normal_formula z).1 v (by linarith),zero]
    simp
  · intro z v hv
    apply (abs_add_le ..).trans
    linarith only [(c.fixed.normal.2.2.2 z).2.2.2 v hv,shift.size z,cap]

theorem CollarShift.higher (shift : CollarShift U w M h g)
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 7)
    (hp : 0 < h) (vp : 0 ≤ ν) (small : M*h ≤ 1/2) :
    stripHigher (fun s => E s.2 s.1) (fun s => translatedHeight P g s.1 s.2) A ν h (Q+1) 7 := by
  intro z v hv k k2 k7
  obtain ⟨a,b⟩ := jets z v hv k k2 k7
  refine ⟨a.trans (by linarith only [mul_nonneg hp.le vp]),?_⟩
  let pr := ContinuousLinearMap.fst ℝ Plane ℝ
  have prN : ‖pr‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun y => by rw [one_mul]; exact norm_fst_le y)
  have bound : ‖iteratedFDeriv ℝ k (g ∘ pr) (z,v)‖ ≤ M*h^2 := by
    rw [pr.iteratedFDeriv_comp_right shift.jets.1 (z,v) (by exact_mod_cast k7)]
    have est := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k g (pr (z,v))) (fun _ => pr)
    have ps : (∏ _ : Fin k, ‖pr‖)≤1 := by
      simpa using (pow_le_one₀ (norm_nonneg pr) prN : ‖pr‖^k≤1)
    exact (est.trans (mul_le_of_le_one_right (norm_nonneg _) ps)).trans (shift.jets.2 z k k7)
  let f := fun s : Plane × ℝ => P s.1 s.2
  have reg : ContDiff ℝ 7 f := by
    rw [show f = (fun s => (D s).2) from funext fun s => by rw [c.forward]]
    exact c.smooth.snd.of_le (by simp)
  change ‖iteratedFDeriv ℝ k (f+g ∘ pr) (z,v)‖ ≤ _
  have ord : (↑k : ℕ∞ω) ≤ 7 := by exact_mod_cast k7
  rw [iteratedFDeriv_add_apply (reg.contDiffAt.of_le ord)
    ((shift.jets.1.comp pr.contDiff).contDiffAt.of_le ord)]
  exact (norm_add_le ..).trans ((add_le_add b bound).trans
    (by linarith only [hp,mul_le_mul_of_nonneg_right small hp.le]))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

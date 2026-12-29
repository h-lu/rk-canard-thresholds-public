module
public import RKPilot.GeneralTableau.SharpLocalDisplacement

/-! Read the original admission predicates, without replacing an
arbitrary selection by a graph constructed by the parent. The index
i - 2 in admittedGraphs is Nat subtraction, hence exactly the positive-part
bridge weight in the frozen A05 definition. Only the two spatial and
two detuning jets used in the comparison below are extracted here. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit NumericRoot
open ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

theorem outward_bridge {δ u : ℝ} (w : Wing) (hu : u ∈ Icc 0 δ) :
    outward w*u ∈ bridge δ w := by
  cases w <;> simp only [outward,bridge,neg_one_mul,one_mul,mem_Icc] at hu ⊢ <;>
    constructor <;> linarith only [hu.1,hu.2]

theorem outward_inner_bridge {U : Uniform} (valid : U.valid) {r z : ℝ}
    (rp : 0 < r) (w : Wing) (hz : z ∈ innerInterval U r) :
    outward w*(r*z) ∈ bridge U.δ w := by
  apply outward_bridge
  refine ⟨mul_nonneg rp.le hz.1,?_⟩
  have b := (le_div_iff₀ (by positivity : 0 < 2*r)).mp hz.2
  linarith only [b,valid.1]

theorem paste_on_bridge {U : Uniform} {φ : ℝ → ℝ} {r B : ℝ}
    {M : Selection} {p : ℕ} (ad : admittedGraphs U φ r M p B)
    (w : Wing) {x L : ℝ} (hx : x ∈ bridge U.δ w) (hl : L ∈ Icc U.Llo U.Lhi) :
    M.paste U.δ w x L = M.u w x L := by
  unfold Selection.paste
  split_ifs with h
  · exact (ad w).1 x ⟨h,hx⟩ L hl
  · rfl

theorem admitted_point_room {U : Uniform} {φ : ℝ → ℝ} {r B d : ℝ}
    {M : Selection} {p : ℕ} (ad : admittedGraphs U φ r M p B)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (w : Wing)
    {x L : ℝ} (hx : x ∈ collar U.δ w ∪ bridge U.δ w) (hl : L ∈ Icc U.Llo U.Lhi) :
    ‖(x,M.paste U.δ w x L)‖ ≤ d := by
  have h := valid.2.2.2.2.2.2.2 ((ad w).2.1 x hx L hl)
  rw [region,mem_ball_zero_iff] at h
  exact h.le

/-- Genuine bridge slices have derivative and a Lipschitz first
derivative on the closed interval, in the outward physical abscissa.
No small factor r² is read from the bridge's low-order jet bound. -/
theorem admitted_bridge_slice {U : Uniform} {φ : ℝ → ℝ} {r B : ℝ}
    {M : Selection} (ad : admittedGraphs U φ r M 4 B) (valid : U.valid)
    (_B0 : 0 ≤ B) (w : Wing) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    let I := Icc 0 U.δ
    let m := fun u => M.u w (outward w*u) L
    (∀ u ∈ I, HasDerivWithinAt m (derivWithin m I u) I u ∧ |derivWithin m I u| ≤ B) ∧
    ∀ u ∈ I, ∀ v ∈ I, |derivWithin m I u-derivWithin m I v| ≤ B*|u-v| := by
  let I := bridge U.δ w
  let g := M.u w
  let D := fun x => derivWithin (g · L) I x
  have h := (ad w).2.2.2
  have h0 := h 0 (by decide) 0 (by decide)
  have h1 := h 1 (by decide) 0 (by decide)
  have h2 := h 2 (by decide) 0 (by decide)
  have diff (x : ℝ) (hx : x ∈ I) : DifferentiableWithinAt ℝ (g · L) I x := by
    exact ((h0.2 x hx L hl).2.1 (by decide))
  have hD (x : ℝ) (hx : x ∈ I) : DifferentiableWithinAt ℝ D I x :=
    (h1.2 x hx L hl).2.1 (by decide)
  have Db (x : ℝ) (hx : x ∈ I) : |D x| ≤ B := by
    simpa [mixed,dx,D] using (h1.2 x hx L hl).1
  have D2 (x : ℝ) (hx : x ∈ I) : |derivWithin D I x| ≤ B := by
    simpa [mixed,dx,D,Function.iterate_succ_apply] using (h2.2 x hx L hl).1
  have conv : Convex ℝ I := by cases w <;> exact convex_Icc ..
  have Dl (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) : |D x-D y| ≤ B*|x-y| := by
    exact conv.norm_image_sub_le_of_norm_derivWithin_le hD (fun z hz => by
      rw [Real.norm_eq_abs]; exact D2 z hz) hy hx
  let I' := Icc 0 U.δ
  let m := fun u => g (outward w*u) L
  have map : MapsTo (fun u => outward w*u) I' I := fun u hu => outward_bridge w hu
  have deriv (u : ℝ) (hu : u ∈ I') :
      HasDerivWithinAt m (D (outward w*u)*outward w) I' u := by
    have line : HasDerivWithinAt (fun v => outward w*v) (outward w) I' u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (outward w)).hasDerivWithinAt
    exact (diff _ (map hu)).hasDerivWithinAt.comp u line map
  have read (u : ℝ) (hu : u ∈ I') :
      derivWithin m I' u = D (outward w*u)*outward w :=
    (deriv u hu).derivWithin (uniqueDiffOn_Icc valid.1 u hu)
  refine ⟨fun u hu => ⟨(read u hu).symm ▸ deriv u hu,?_⟩,?_⟩
  · rw [read u hu,abs_mul,outward_abs,mul_one]
    exact Db _ (map hu)
  · intro u hu v hv
    rw [read u hu,read v hv,← sub_mul,abs_mul,outward_abs,mul_one]
    have h := Dl _ (map hu) _ (map hv)
    rwa [← mul_sub,abs_mul,outward_abs,one_mul] at h

/-- Transfer of the same slice estimate to the inner half-bridge. -/
theorem admitted_inner_slice {U : Uniform} {φ : ℝ → ℝ} {r B : ℝ}
    {M : Selection} (ad : admittedGraphs U φ r M 4 B) (valid : U.valid)
    (B0 : 0 ≤ B) (w : Wing) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    let I := Icc 0 (U.δ/2)
    let m := fun u => M.u w (outward w*u) L
    (∀ u ∈ I, HasDerivWithinAt m (derivWithin m I u) I u ∧ |derivWithin m I u| ≤ B) ∧
    ∀ u ∈ I, ∀ v ∈ I, |derivWithin m I u-derivWithin m I v| ≤ B*|u-v| := by
  let I := Icc 0 (U.δ/2)
  let K := Icc 0 U.δ
  let m := fun u => M.u w (outward w*u) L
  have sub : I ⊆ K := Icc_subset_Icc le_rfl (by linarith only [valid.1])
  have h := admitted_bridge_slice ad valid B0 w hl
  have der (u : ℝ) (hu : u ∈ I) : derivWithin m I u = derivWithin m K u :=
    ((h.1 u (sub hu)).1.mono sub).derivWithin (uniqueDiffOn_Icc (half_pos valid.1) u hu)
  refine ⟨fun u hu => ⟨(der u hu).symm ▸ (h.1 u (sub hu)).1.mono sub,
    (der u hu).symm ▸ (h.1 u (sub hu)).2⟩,?_⟩
  intro u hu v hv
  rw [der u hu,der v hv]
  exact h.2 u (sub hu) v (sub hv)

/-- The literal physical section splitting of any admitted selection
has two detuning derivatives on Λ, with the unweighted bound 2 B. -/
theorem admitted_split_jets {U : Uniform} {φ : ℝ → ℝ} {r B : ℝ}
    {M : Selection} (ad : admittedGraphs U φ r M 4 B) (valid : U.valid)
    (rp : 0 < r) (_B0 : 0 ≤ B) :
    let I := Icc U.Llo U.Lhi
    let g := detuningSplit M r
    (∀ L ∈ I, HasDerivWithinAt g (derivWithin g I L) I L) ∧
    ∀ L ∈ I, ∀ μ ∈ I, |derivWithin g I L-derivWithin g I μ| ≤ 2*B*|L-μ| := by
  let I := Icc U.Llo U.Lhi
  let y := fun w L => M.u w 0 L
  let D := fun w L => derivWithin (y w) I L
  have at0 (w : Wing) : (0:ℝ) ∈ bridge U.δ w := by
    simpa only [mul_zero] using (outward_bridge w (show (0:ℝ) ∈ Icc 0 U.δ from ⟨le_rfl,valid.1.le⟩))
  have dy (w : Wing) (L : ℝ) (hl : L ∈ I) : HasDerivWithinAt (y w) (D w L) I L := by
    have h := ((ad w).2.2.2 0 (by decide) 0 (by decide)).2 0 (at0 w) L hl
    exact (h.2.2 rfl (by decide)).hasDerivWithinAt
  have dD (w : Wing) (L : ℝ) (hl : L ∈ I) : DifferentiableWithinAt ℝ (D w) I L := by
    exact (((ad w).2.2.2 0 (by decide) 1 (by decide)).2 0 (at0 w) L hl).2.2 rfl (by decide)
  have bD (w : Wing) (L : ℝ) (hl : L ∈ I) : |derivWithin (D w) I L| ≤ B := by
    have h := (((ad w).2.2.2 0 (by decide) 2 (by decide)).2 0 (at0 w) L hl).1
    change |derivWithin (D w) I L| ≤ B / r^((0:ℕ)-2) at h
    simpa using h
  have lips (w : Wing) (L : ℝ) (hl : L ∈ I) (μ : ℝ) (hm : μ ∈ I) :
      |D w L-D w μ| ≤ B*|L-μ| :=
    (convex_Icc ..).norm_image_sub_le_of_norm_derivWithin_le (dD w)
      (fun z hz => by rw [Real.norm_eq_abs]; exact bD w z hz) hm hl
  let g := detuningSplit M r
  have der (L : ℝ) (hl : L ∈ I) : HasDerivWithinAt g (D .repelling L-D .attracting L) I L := by
    rw [show g = fun L => y .repelling L-y .attracting L from funext (detuningSplit_read rp M)]
    exact (dy .repelling L hl).sub (dy .attracting L hl)
  have read (L : ℝ) (hl : L ∈ I) : derivWithin g I L = D .repelling L-D .attracting L :=
    (der L hl).derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
  refine ⟨fun L hl => (read L hl).symm ▸ der L hl,?_⟩
  intro L hl μ hm
  rw [read L hl,read μ hm,show D .repelling L-D .attracting L-(D .repelling μ-D .attracting μ) =
      (D .repelling L-D .repelling μ)-(D .attracting L-D .attracting μ) by ring]
  exact (abs_sub ..).trans (by linarith only [lips .repelling L hl μ hm,lips .attracting L hl μ hm])

end
end RKPilot.SmallStep.CompactFold.IndependentWings

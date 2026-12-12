module
public import RKPilot.GeneralTableau.DotMatchedShiftedLimit
import all RKPilot.GeneralTableau.EnhancedFlowFifthJet
import all RKPilot.GeneralTableau.Collar

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow
open scoped ContDiff Topology
noncomputable section


/-! Fifth-order ODE upgrade from EnhancedFlowFifthJet, with the actual
shifted steps and the specified reference. -/

theorem ShiftedPaste.glued_five {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
    {U : Uniform} {w : Wing} {d r h B σ E Kₑ K C D P : ℝ}
    {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}
    (g : ShiftedPaste T J φ U w d r h B σ E Kₑ K C D S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (P0 : 0≤P)
    (sp : 0<σ)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x) :
    jetBounds (fun x L => gluedHeight T J φ U w d r h S a N (outward w*x,L))
      (bridge U.δ w) (Icc U.Llo U.Lhi) 5 2 (fun i => (P+max B D)/r^(i-2)) := by
  apply physical_mixed_from_local_five w rp r1 (B0.trans (le_max_left B D)) P0
  · cases w <;> simp only [bridge] <;> apply uniqueDiffOn_Icc <;> linarith only [valid.1]
  · exact uniqueDiffOn_Icc valid.2.1
  · exact fun x hx => curve x ((bridge_coordinate_bound valid w hx).trans_lt (by linarith only [valid.1]))
  · exact g.glued_local valid rp r1 B0 sp

set_option maxHeartbeats 2600000 in
theorem shifted_limit_five {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d r σ E Kₑ K C B D P Bt Kf : ℝ}
    {h : ℕ → ℝ} {S : ℕ → Plane → ℝ} {e : ℕ → Plane ≃ₜ Plane}
    {a : ℕ → ℝ → ℝ} {N : ℕ → ℝ → ℕ} {y : ℕ → ℝ → ℝ}
    {Sf : Plane→ℝ} (u : Ultrafilter ℕ)
    (valid : U.valid) (sp : 0<σ) (region : U.stageRegion=ball 0 d) (dp : 0<d)
    (rp : 0 < r) (r1 : r ≤ 1) (B0 : 0 ≤ B) (D0 : 0 ≤ D) (P0 : 0 ≤ P) (Kf0 : 0 ≤ Kf)
    (rows : A06.RowBound T.1 Bt)
    (wt : ∑ i, |T.2.1 i| ≤ Bt) (ord : orderTwo T)
    (bound : ∀ L ∈ Icc U.Llo U.Lhi, ∀ p, ‖p‖ ≤ d → ‖vector J (r^2) (r^2 * L) p‖ ≤ Kf)
    (lip : ∀ L ∈ Icc U.Llo U.Lhi, ∀ p q, ‖p‖ ≤ d → ‖q‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) p - vector J (r^2) (r^2 * L) q‖ ≤ Kf * ‖p - q‖)
    (physReg : ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ qy,
      ‖(x, qy)‖ ≤ 3 * d / 8 → ContDiffAt ℝ ω (physicalRates J) ((x, qy), (r^2, r^2 * L)))
    (curve : ∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (hp : ∀ i, 0 < h i) (hlim : Tendsto h (u : Filter ℕ) (𝓝 0))
    (seed : ∀ i, ShiftedPaste T J φ U w d r (h i) B σ E Kₑ K C D (S i) (e i) (a i) (N i) (y i))
    (inside : ∀ i, pasteInterior T J φ U w d r (h i) (S i) (a i) (N i))
    (Slim : ∀ p, Tendsto (fun i => S i p) (u : Filter ℕ) (𝓝 (Sf p)))
    (room : ∀ i, ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖(x, gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * x, L))‖ ≤ 3 * d / 8) :
    ∃ g : Plane → ℝ,
      jetBounds (fun x L => (φ x + r^2 * Sf (x, L)) - φ x) (collar U.δ w) (Icc U.Llo U.Lhi)
        5 2 (fun _ => B * r^2) ∧
      (∀ p ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi, g p = φ p.1 + r^2 * Sf p) ∧
      jetBounds (Function.curry g) (bridge U.δ w) (Icc U.Llo U.Lhi) 5 2
        (fun i => (P + max B D) / r ^ (i - 2)) ∧
      (∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ‖(x, g (x, L))‖ ≤ 3 * d / 8 ∧
        let v := parts J (r^2) (r^2 * L) (x, g (x, L))
        r^2 * v.2 = derivWithin (fun t => g (t, L)) (collar U.δ w ∪ bridge U.δ w) x * v.1 ∧
          v.1 ∈ Icc (r^2 / 16) (3 * r^2)) ∧
      (∀ p ∈ (collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi,
        Tendsto (fun i => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * p.1, p.2))
          (u : Filter ℕ) (𝓝 (g p))) := by
  obtain ⟨g,same,_bridge4,lawAll,hgLim⟩ := shifted_limit u valid sp region dp rp r1 B0 D0 P0 Kf0
    rows wt ord bound lip curve hp hlim seed inside Slim room
  let I := collar U.δ w ∪ bridge U.δ w
  let Λ := Icc U.Llo U.Lhi
  let s := I ×ˢ Λ
  let f := fun i (p : Plane) => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * p.1, p.2)
  let J₀ := P + max B D * (1 / r) ^ 7
  have J0 : 0 ≤ J₀ := by dsimp [J₀]; positivity
  have uniX := paste_unique valid.1 w
  have uniL : UniqueDiffOn ℝ Λ := uniqueDiffOn_Icc valid.2.1
  have conv : Convex ℝ s := (paste_convex valid.1 w).prod (convex_Icc ..)
  have uni := uniX.prod uniL
  have smooth (i : ℕ) : ContDiffOn ℝ 7 (f i) s ∧ ∀ p ∈ s, ∀ k ≤ 7, ‖iteratedFDerivWithin ℝ k (f i) s p‖ ≤ J₀ :=
    (seed i).paste_joint valid rp r1 B0 P0 sp curve
  obtain ⟨g', g'Reg, _g'Bound, g'Lim, g'Jets⟩ :=
    convex_joint_limit (f := f) u 6 conv uni J0 (fun i => (smooth i).1) (fun i => (smooth i).2)
  have gg' : EqOn g g' s := fun p hp => tendsto_nhds_unique (hgLim p hp) (g'Lim p hp)
  have gReg : ContDiffOn ℝ 6 g s := g'Reg.congr gg'
  have gJets (p : Plane) (hp : p ∈ s) (k : ℕ) (hk : k ≤ 6) :
      Tendsto (fun i => iteratedFDerivWithin ℝ k (f i) s p) (u : Filter ℕ)
        (𝓝 (iteratedFDerivWithin ℝ k g s p)) := by
    have e : iteratedFDerivWithin ℝ k g s p = iteratedFDerivWithin ℝ k g' s p :=
      iteratedFDerivWithin_congr gg' hp k
    rw [e]
    exact g'Jets p hp k hk
  let Ψ : Plane → ℝ := fun q =>
    r^2 * (parts J (r^2) (r^2 * q.2) (q.1, g q)).2 / (parts J (r^2) (r^2 * q.2) (q.1, g q)).1
  have rΨ : ContDiffOn ℝ 6 Ψ s := by
    intro q hq
    have hrm : ‖(q.1, g q)‖ ≤ 3 * d / 8 := (lawAll q.1 hq.1 q.2 hq.2).1
    have hpr : ContDiffAt ℝ ω (physicalRates J) ((q.1, g q), (r^2, r^2 * q.2)) :=
      physReg q.1 hq.1 q.2 hq.2 (g q) hrm
    have harg : ContDiffWithinAt ℝ 6 (fun z : Plane => ((z.1, g z), (r^2, r^2 * z.2))) s q := by
      have hgq : ContDiffWithinAt ℝ 6 g s q := gReg q hq
      exact (contDiffWithinAt_fst.prodMk hgq).prodMk
        (contDiffWithinAt_const.prodMk (contDiffWithinAt_const.mul contDiffWithinAt_snd))
    have hparts : ContDiffWithinAt ℝ 6 (fun z : Plane => parts J (r^2) (r^2 * z.2) (z.1, g z)) s q := by
      simpa only [Function.comp_def, physicalRates] using
        (hpr.of_le (by simp : (6 : ℕ∞ω) ≤ ω)).comp_contDiffWithinAt q harg
    have hnz : (parts J (r^2) (r^2 * q.2) (q.1, g q)).1 ≠ 0 := by
      have hv := (lawAll q.1 hq.1 q.2 hq.2).2.2.1
      linarith only [hv, sq_pos_of_pos rp]
    exact (contDiffWithinAt_const.mul hparts.snd).div hparts.fst hnz
  have hg_ode (x : ℝ) (hx : x ∈ I) (L : ℝ) (hL : L ∈ Λ) :
      dx I (Function.curry g) x L = Ψ (x, L) := by
    have hlaw := (lawAll x hx L hL).2
    have hnz : (parts J (r^2) (r^2 * L) (x, g (x, L))).1 ≠ 0 := by
      linarith only [hlaw.2.1, sq_pos_of_pos rp]
    exact eq_div_of_mul_eq hnz hlaw.1.symm
  -- 1. Upgrade bridge bounds to (5, 2)
  have bridgeUni := bridge_unique valid.1 w
  let K := bridge U.δ w
  let t := K ×ˢ Λ
  have tsub : t ⊆ s := fun p hp => ⟨Or.inr hp.1, hp.2⟩
  have tUni := bridgeUni.prod uniL
  obtain ⟨ab, bb, hbridge_ab, hbridge_K⟩ := bridge_endpoints valid.1 w
  have hb5_nonneg : 0 ≤ (P + max B D) / r ^ (5 - 2) := by
    have hB0 : 0 ≤ max B D := B0.trans (le_max_left B D)
    positivity
  have hbridge5 : jetBounds (Function.curry g) K Λ 5 2 (fun i => (P + max B D) / r ^ (i - 2)) := by
    have hlim_t : ∀ p ∈ t, ∀ k ≤ 6, Tendsto
        (fun i => iteratedFDerivWithin ℝ k (Function.uncurry (Function.curry (f i))) t p)
        (u : Filter ℕ) (𝓝 (iteratedFDerivWithin ℝ k (Function.uncurry (Function.curry g)) t p)) := by
      intro p hp k hk
      change Tendsto (fun i => iteratedFDerivWithin ℝ k (f i) t p) (u : Filter ℕ)
        (𝓝 (iteratedFDerivWithin ℝ k g t p))
      rw [iteratedFDerivWithin_subset tsub tUni uni (gReg.of_le (by exact_mod_cast hk)) hp]
      exact (gJets p (tsub hp) k hk).congr' (Eventually.of_forall fun i =>
        (iteratedFDerivWithin_subset tsub tUni uni
          ((smooth i).1.of_le (by exact_mod_cast (show k ≤ 7 by omega))) hp).symm)
    have hb4_lip := lipschitz_fourth_of_joint_limit (g := Function.curry g)
      (f := fun i => Function.curry (f i)) u hbridge_ab hbridge_K valid.2.1 rfl
      (gReg.mono tsub) (fun i => ((smooth i).1.of_le (by decide : (6 : ℕ∞ω) ≤ 7)).mono tsub)
      hlim_t (fun i => (seed i).glued_five valid rp r1 B0 P0 sp curve)
    apply ode_fifth_jet_upgrade (G := Function.curry g) hbridge_ab hbridge_K valid.2.1 rfl
      hb5_nonneg (gReg.mono tsub) hb4_lip.1 _ (rΨ.mono tsub) hb4_lip.2
    rintro ⟨x, L⟩ ⟨hx, hL⟩
    have hdf : DifferentiableWithinAt ℝ (fun v => g (v, L)) I x :=
      ((gReg.differentiableOn (by decide) (x, L) ⟨Or.inr hx, hL⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt
        (fun v hv => show (v, L) ∈ s from ⟨hv, hL⟩)).differentiableWithinAt
    have hd_sub : derivWithin (fun v => g (v, L)) K x = derivWithin (fun v => g (v, L)) I x :=
      (hdf.hasDerivWithinAt.mono (fun v hv => Or.inr hv)).derivWithin (bridgeUni x hx)
    change derivWithin (fun v => g (v, L)) K x = Ψ (x, L)
    rw [hd_sub]
    exact hg_ode x (Or.inr hx) L hL
  -- 2. Upgrade collar excess bounds to (5, 2)
  let Icol := collar U.δ w
  have colUni := collar_uniqueDiff valid w
  obtain ⟨ac, bc, hcol_ab, hcol_eq⟩ := collar_endpoints valid.1 w
  let Gcol : Graph := fun x L => (φ x + r^2 * Sf (x, L)) - φ x
  let Gcol_i : ℕ → Graph := fun i x L => (φ x + r^2 * S i (x, L)) - φ x
  let Ψcol : Plane → ℝ := fun q => Ψ q - deriv φ q.1
  have colConv : Convex ℝ (Icol ×ˢ Λ) := by
    dsimp only [Icol]
    rw [hcol_eq]
    exact (convex_Icc ac bc).prod (convex_Icc ..)
  have rGcol_i (i : ℕ) : ContDiffOn ℝ 7 (Function.uncurry (Gcol_i i)) (Icol ×ˢ Λ) := by
    have hfun : Function.uncurry (Gcol_i i) = fun p : Plane => r^2 * S i p := by
      ext ⟨x, L⟩; simp [Gcol_i]
    rw [hfun]
    exact (contDiff_const.mul (seed i).incoming.numeric.joint.1).contDiffOn
  have hcol_cap (i : ℕ) (p : Plane) (hp : p ∈ Icol ×ˢ Λ) (k : ℕ) (hk : k ≤ 7) :
      ‖iteratedFDerivWithin ℝ k (Function.uncurry (Gcol_i i)) (Icol ×ˢ Λ) p‖ ≤ B * r^2 := by
    have hfun : Function.uncurry (Gcol_i i) = fun q : Plane => r^2 * S i q := by
      ext ⟨x, L⟩; simp [Gcol_i]
    rw [hfun, iteratedFDerivWithin_eq_iteratedFDeriv (colUni.prod uniL)
      ((contDiff_const.mul (seed i).incoming.numeric.joint.1).contDiffAt.of_le (by exact_mod_cast hk)) hp]
    change ‖iteratedFDeriv ℝ k (fun q : Plane => r^2 • S i q) p‖ ≤ B * r^2
    rw [iteratedFDeriv_const_smul_apply' ((seed i).incoming.numeric.joint.1.contDiffAt.of_le (by exact_mod_cast hk)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left ((seed i).incoming.numeric.joint.2 p k hk) (sq_nonneg r)).trans_eq (by ring)
  obtain ⟨Gc', Gc'Reg, _Gc'Bd, Gc'Lim, Gc'Jets⟩ :=
    convex_joint_limit (f := fun i => Function.uncurry (Gcol_i i)) u 6 colConv (colUni.prod uniL)
      (by positivity : 0 ≤ B * r^2) rGcol_i hcol_cap
  have hGc_eq : EqOn (Function.uncurry Gcol) Gc' (Icol ×ˢ Λ) := by
    intro p hp
    have hlim_g : Tendsto (fun i => Function.uncurry (Gcol_i i) p) (u : Filter ℕ)
        (𝓝 (Function.uncurry Gcol p)) := by
      change Tendsto (fun i => (φ p.1 + r^2 * S i p) - φ p.1) (u : Filter ℕ)
        (𝓝 ((φ p.1 + r^2 * Sf p) - φ p.1))
      exact (((Slim p).const_mul (r^2)).const_add (φ p.1)).sub_const (φ p.1)
    exact tendsto_nhds_unique hlim_g (Gc'Lim p hp)
  have rGcol : ContDiffOn ℝ 6 (Function.uncurry Gcol) (Icol ×ˢ Λ) := Gc'Reg.congr hGc_eq
  have hcol_lim : ∀ p ∈ Icol ×ˢ Λ, ∀ k ≤ 6, Tendsto
      (fun i => iteratedFDerivWithin ℝ k (Function.uncurry (Gcol_i i)) (Icol ×ˢ Λ) p)
      (u : Filter ℕ)
      (𝓝 (iteratedFDerivWithin ℝ k (Function.uncurry Gcol) (Icol ×ˢ Λ) p)) := by
    intro p hp k hk
    rw [iteratedFDerivWithin_congr hGc_eq hp k]
    exact Gc'Jets p hp k hk
  have rΨcol : ContDiffOn ℝ 6 Ψcol (Icol ×ˢ Λ) := by
    refine (rΨ.mono (show Icol ×ˢ Λ ⊆ s from fun p hp => ⟨Or.inl hp.1, hp.2⟩)).sub ?_
    intro q hq
    have hqx : |q.1| < 3 * U.δ :=
      (collar_coordinate_bound valid w hq.1).trans_lt (by linarith only [valid.1])
    have dφ : ContDiffAt ℝ 6 (deriv φ) q.1 :=
      (curve q.1 hqx).deriv.regular.of_le (by simp : (6 : ℕ∞ω) ≤ ω)
    exact (dφ.comp q contDiffAt_fst).contDiffWithinAt
  have hcol5 : jetBounds Gcol Icol Λ 5 2 (fun _ => B * r^2) := by
    have h4l := lipschitz_fourth_of_joint_limit u hcol_ab hcol_eq valid.2.1 rfl rGcol
      (fun i => (rGcol_i i).of_le (by decide : (6 : ℕ∞ω) ≤ 7)) hcol_lim
      (fun i => collar_mixed_five valid w (seed i).incoming.numeric.joint)
    apply ode_fifth_jet_upgrade hcol_ab hcol_eq valid.2.1 rfl (by positivity) rGcol h4l.1 _ rΨcol h4l.2
    rintro ⟨x, L⟩ ⟨hx, hL⟩
    have hdf : DifferentiableWithinAt ℝ (fun v => g (v, L)) I x :=
      ((gReg.differentiableOn (by decide) (x, L) ⟨Or.inl hx, hL⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt
        (fun v hv => show (v, L) ∈ s from ⟨hv, hL⟩)).differentiableWithinAt
    have hd_sub : derivWithin (fun v => g (v, L)) Icol x = derivWithin (fun v => g (v, L)) I x :=
      (hdf.hasDerivWithinAt.mono (fun v hv => Or.inl hv)).derivWithin (colUni x hx)
    have hqx : |x| < 3 * U.δ :=
      (collar_coordinate_bound valid w hx).trans_lt (by linarith only [valid.1])
    have hdφ : HasDerivWithinAt φ (deriv φ x) Icol x :=
      ((curve x hqx).regular.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
    have hdg : HasDerivWithinAt (fun v => g (v, L)) (Ψ (x, L)) Icol x := by
      have hs : HasDerivWithinAt (fun v => g (v, L)) (derivWithin (fun v => g (v, L)) Icol x) Icol x :=
        (hdf.mono (fun v hv => Or.inl hv)).hasDerivWithinAt
      have hdy : derivWithin (fun v => g (v, L)) I x = Ψ (x, L) := hg_ode x (Or.inl hx) L hL
      rw [hd_sub, hdy] at hs
      exact hs
    have hd_diff := hdg.sub hdφ
    have hcongr : ∀ v ∈ Icol, Gcol v L = g (v, L) - φ v := by
      intro v hv
      simp only [Gcol, same (v, L) ⟨hv, hL⟩]
    have heq_G : HasDerivWithinAt (Gcol · L) (Ψcol (x, L)) Icol x :=
      hd_diff.congr hcongr (hcongr x hx)
    exact heq_G.derivWithin (colUni x hx)
  exact ⟨g,hcol5,same,hbridge5,lawAll,hgLim⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

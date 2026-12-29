module
public import RKPilot.GeneralTableau.ActualCenteredHessian
public import RKPilot.GeneralTableau.BridgeGlueGerm

/-! The fixed-target interface of the actual selected RK wing. Reading and
differentiating the graph no longer requires a fixed stopping count.
A stopped chain is read on this very graph in physical coordinates. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
  {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}

theorem SectionFamily.glued_point (f : SectionFamily T J φ U w d r h C S e a N y)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid) (rp : 0 < r)
    (small : U.driftHi*h*r^2 < U.δ/8) {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi)
    {i : ℕ} (hi : i ≤ N L+1) (ht : t ∈ Icc (3*U.δ/4) (a L)) :
    let p := point T J φ w d r h S i (t,L)
    p = (outward w*radius w p,gluedHeight T J φ U w d r h S a N (radius w p,L)) :=
  Prod.ext (signed_distance w _).symm (f.glued_on_image c valid rp small hl hi ht).symm

theorem SectionFamily.glued_section (f : SectionFamily T J φ U w d r h C S e a N y)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid) (rp : 0 < r)
    (small : U.driftHi*h*r^2 < U.δ/8) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    gluedHeight T J φ U w d r h S a N (0,L) = y L := by
  obtain ⟨i,hi,t,ht,hit⟩ := f.value L hl
  apply f.glued_eq c valid rp small hl
  refine ⟨i,hi,t,ht,?_⟩
  change (radius w (point T J φ w d r h S i (t,L)), (point T J φ w d r h S i (t,L)).2) = (0,y L)
  rw [hit]
  simp [OverlapOrbit.radius]

/-- Coverage by the actual closed phase stack, in physical units. -/
theorem MixedWing.reads (wing : MixedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ S e a N y)
    (rp : 0 < r) {b : Plane} (hl : b.2 ∈ Icc U.Llo U.Lhi) (hu : b.1 ∈ Icc 0 (a b.2)) :
    ∃ i ≤ N b.2+1, ∃ t ∈ Icc (3*U.δ/4) (a b.2),
      (phaseImage T J φ w d r h S i (t,b.2)).1 = b.1 := by
  obtain ⟨i,hi,t,ht,eq⟩ := wing.cover b.2 hl (b.1/r)
    ⟨div_nonneg hu.1 rp.le,div_le_div_of_nonneg_right hu.2 rp.le⟩
  exact ⟨i,hi,t,ht,(div_left_inj₀ rp.ne').mp eq⟩

/-- Smoothness of the pasted physical bridge, with the full rectangle as
its differentiation domain. In particular this includes detuning faces
and the change of last arc at the zero section. -/
theorem MixedWing.glued_regular (wing : MixedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ S e a N y)
    (rp : 0 < r) (valid : U.valid) (small : U.driftHi*h*r^2 < U.δ/8)
    (stage : ∀ L ∈ Icc U.Llo U.Lhi, ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l)
    (curve : ∀ x, |x| < 2*U.δ → ContDiffAt ℝ 2 φ x) :
    ContDiffOn ℝ 2 (gluedHeight T J φ U w d r h S a N) (Icc 0 U.δ ×ˢ Icc U.Llo U.Lhi) := by
  let f := wing.family
  have dp := valid.1
  intro b hb
  have launch (v : ℝ) (hv : v ∈ Icc (3*U.δ/4) (a b.2)) : ContDiffAt ℝ 2 φ (outward w*v) := by
    apply curve
    rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_of_nonneg (by linarith [hv.1])]
    linarith only [hv.2,(f.launch_band wing.collar valid small hb.2).2,dp]
  by_cases inner : b.1 < 3*U.δ/4
  · obtain ⟨i,hi,t,ht,hit⟩ := wing.reads rp hb.2 ⟨hb.1.1,inner.le.trans (f.length_pos b.2 hb.2).le⟩
    have reg := image_regular (stage b.2 hb.2).self_of_nhds wing.collar (launch t ht) (f.arc b.2 hb.2) hi ht
    obtain ⟨g⟩ := target_chart reg (projection_positive (f.arc b.2 hb.2) hi ht reg)
    have loc : target (phaseImage T J φ w d r h S i) (t,b.2) = b := Prod.ext hit rfl
    have cap : (phaseImage T J φ w d r h S i (t,b.2)).1 < 3*U.δ/4 := hit.symm ▸ inner
    have eq := f.glued_germ wing.collar valid rp small hb.2 (stage b.2 hb.2) launch hi ht cap g
    have smooth := g.height_smooth reg
    rw [loc] at smooth
    have germ : gluedHeight T J φ U w d r h S a N =ᶠ[𝓝[Icc 0 U.δ ×ˢ Icc U.Llo U.Lhi] b] g.height := by
      dsimp only at eq
      rwa [loc] at eq
    exact smooth.contDiffWithinAt.congr_of_eventuallyEq_of_mem germ hb
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := wing.collar
    have absx : |outward w*b.1| < 2*U.δ := by
      rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_of_nonneg hb.1.1]
      linarith [hb.1.2]
    have reg : ContDiffAt ℝ 2 (collarHeight φ w r S) b := by
      unfold collarHeight
      exact ((curve _ absx).comp (f := fun p : Plane => outward w*p.1) b (by fun_prop)).add
        (contDiffAt_const.mul (sel.smooth.contDiffAt.comp (f := fun p : Plane => base w p.2 p.1) b (by unfold base; fun_prop)))
    have eq : gluedHeight T J φ U w d r h S a N =ᶠ[𝓝 b] collarHeight φ w r S := by
      have cut : U.δ/2 < b.1 := by linarith only [inner,dp]
      filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt cut] with p hp
      simp [gluedHeight,not_lt_of_ge hp.le]
    exact (reg.congr_of_eventuallyEq eq).contDiffWithinAt

/-- The finite outward chain from an inner target to the original launch
arc. All its heights are evaluations of the one glued numerical graph.
Every step is the unique continued RK step in the paper's signed direction. -/
structure ActualStoppedChain (T : Table n) (J : Data ρ) (U : Uniform) (w : Wing)
    (r h L u : ℝ) (height : Plane → ℝ) (k : ℕ) (z : ℕ → ℝ) : Prop where
  nonempty : 0 < k
  target : z k = u
  launch : z 0 ∈ Icc (3*U.δ/4) (7*U.δ/8)
  range : ∀ i ≤ k, z i ∈ Icc u (7*U.δ/8)
  drop : ∀ i < k, z (i+1) < z i
  edge : ∀ i < k, ∀ dest : Plane,
    branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h
      (outward w*z i,height (z i,L)) dest ↔ dest = (outward w*z (i+1),height (z (i+1),L))

/-- This reads the orbit already constructed in the parent, in launch-to-
target order. The common target is arbitrary, not restricted to the fold. -/
theorem MixedWing.stopped_chain (wing : MixedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ S e a N y)
    (valid : U.valid) (rp : 0 < r) (small : U.driftHi*h*r^2 < U.δ/8)
    {L u : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (hu : u ∈ Icc 0 (U.δ/2)) :
    ∃ k ≤ N L+1, ∃ t ∈ Icc (3*U.δ/4) (a L),
      ActualStoppedChain T J U w r h L u (gluedHeight T J φ U w d r h S a N) k
        (fun i => (phaseImage T J φ w d r h S i (t,L)).1) := by
  let f := wing.family
  have range := f.launch_band wing.collar valid small hl
  obtain ⟨k,hk,t,ht,eq⟩ := wing.reads rp (b := (u,L)) hl ⟨hu.1,by linarith [hu.2,range.1,valid.1]⟩
  change k ≤ N L+1 at hk
  change t ∈ Icc (3*U.δ/4) (a L) at ht
  change (phaseImage T J φ w d r h S k (t,L)).1 = u at eq
  have kp : 0 < k := by
    by_contra! zero
    obtain rfl := Nat.eq_zero_of_le_zero zero
    rw [launch_radius] at eq
    linarith [ht.1,hu.2,valid.1]
  let z := fun i => (phaseImage T J φ w d r h S i (t,L)).1
  have st := f.stack rp hl
  have z0 : z 0 = t := launch_radius t L
  refine ⟨k,hk,t,ht,kp,eq,by rw [launch_radius]; exact ⟨ht.1,ht.2.trans range.2.le⟩,?_,?_,?_⟩
  · intro i hi
    have l : u ≤ z i := by rw [← eq]; exact st.earlier hi hk ht
    exact ⟨l,((st.earlier (i := 0) (j := i) (by omega) (hi.trans hk) ht).trans_eq z0).trans
      (ht.2.trans range.2.le)⟩
  · intro i hi
    exact st.drop (by omega) ht
  · intro i hi dest
    have here := f.glued_point wing.collar valid rp small hl (i := i) (by omega) ht
    have next := f.glued_point wing.collar valid rp small hl (i := i+1) (by omega) ht
    change branch _ _ _ _ _ (outward w*z i,gluedHeight T J φ U w d r h S a N (z i,L)) dest ↔
      dest = (outward w*z (i+1),gluedHeight T J φ U w d r h S a N (z (i+1),L))
    change point T J φ w d r h S i (t,L) = (outward w*z i,gluedHeight T J φ U w d r h S a N (z i,L)) at here
    change point T J φ w d r h S (i+1) (t,L) = (outward w*z (i+1),gluedHeight T J φ U w d r h S a N (z (i+1),L)) at next
    rw [← here,← next]
    exact (f.arc L hl).edge i (by omega) t ht dest

/-- Restrict the exact same centered chart germ to the entire closed inner
rectangle. The genuine within-domain Fréchet Hessian of the glued graph
equals the ambient chart Hessian. This uses neither a fixed last index
nor differentiation of a piecewise choice of height. -/
theorem HessianWing.glued_hessian_at
    (wing : HessianWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ S e a N y)
    (rp : 0 < r) (valid : U.valid) (small : U.driftHi*h*r^2 < U.δ/8)
    (stage : ∀ L ∈ Icc U.Llo U.Lhi, ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l)
    (curve : ∀ x, |x| < 2*U.δ → ContDiffAt ℝ 2 φ x)
    {L z : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (hz : z ∈ Icc 0 (U.δ/(2*r))) :
    let D := Icc 0 (U.δ/r) ×ˢ Icc U.Llo U.Lhi
    let W := fun p : Plane => innerExcess J φ w r (gluedHeight T J φ U w d r h S a N) p.1 p.2
    ContDiffWithinAt ℝ 2 W D (z,L) ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(1,0),(1,0)]| ≤ Bᵥ*r+KΓ*r^2 ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(0,1),(0,1)]| ≤ Bₗₗ*r ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(1,0),(0,1)]| ≤ Bₘ*r ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(0,1),(1,0)]| ≤ Bₘ*r ∧
      ‖iteratedFDerivWithin ℝ 2 W D (z,L)‖ ≤ Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r) := by
  let f := wing.mixed.family
  let G := gluedHeight T J φ U w d r h S a N
  let lift := fun p : Plane => (r*p.1,p.2)
  let I := Icc U.Llo U.Lhi
  let D := Icc 0 (U.δ/r) ×ˢ I
  let phys := Icc 0 U.δ ×ˢ I
  let p := (z,L)
  have dp := valid.1
  have ru : r*z ≤ U.δ/2 := by
    have b := (le_div_iff₀ (by positivity : 0 < 2*r)).mp hz.2
    linarith
  have pd : p ∈ D := ⟨⟨hz.1,(le_div_iff₀ rp).mpr (by linarith only [ru,dp] : z*r ≤ U.δ)⟩,hl⟩
  have cap : r*z ≤ a L := by linarith only [ru,f.length_pos L hl,dp]
  obtain ⟨i,hi,t,ht,hit⟩ := wing.mixed.reads rp (b := (r*z,L)) hl ⟨mul_nonneg rp.le hz.1,cap⟩
  let q := phaseImage T J φ w d r h S i
  have rt : ∀ v ∈ Icc (3*U.δ/4) (a L), ContDiffAt ℝ 2 φ (outward w*v) := by
    intro v hv
    apply curve
    rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_of_nonneg (by linarith [hv.1])]
    linarith [hv.2,(f.launch_band wing.mixed.collar valid small hl).2,dp]
  have reg := image_regular (stage L hl).self_of_nhds wing.mixed.collar (rt t ht) (f.arc L hl) hi ht
  obtain ⟨g⟩ := target_chart reg (projection_positive (f.arc L hl) hi ht reg)
  have loc : target q (t,L) = lift p := Prod.ext hit rfl
  have inner : (q (t,L)).1 < 3*U.δ/4 := by rw [show (q (t,L)).1 = r*z from hit]; linarith only [ru,dp]
  have germ := f.glued_germ wing.mixed.collar valid rp small hl (stage L hl) rt hi ht inner g
  let W := fun p : Plane => innerExcess J φ w r G p.1 p.2
  let Wg := fun p : Plane => innerExcess J φ w r g.height p.1 p.2
  have zhit : ((q (t,L)).1/r,L) = p := Prod.ext ((congrArg (· / r) hit).trans (by dsimp [p]; field_simp)) rfl
  have hess : CenteredHessian Wg p (Bᵥ*r+KΓ*r^2) (Bₗₗ*r) (Bₘ*r) :=
    zhit ▸ wing.hessian L hl t ht i hi g
  have map : MapsTo lift D phys := by
    intro b hb
    refine ⟨⟨mul_nonneg rp.le hb.1.1,?_⟩,hb.2⟩
    linarith only [(le_div_iff₀ rp).mp hb.1.2]
  have tend : Tendsto lift (𝓝[D] p) (𝓝[phys] (lift p)) :=
    (show ContinuousAt lift p by fun_prop).continuousWithinAt.tendsto_nhdsWithin map
  have eq : W =ᶠ[𝓝[D] p] Wg := by
    filter_upwards [tend.eventually (loc ▸ germ)] with b hb
    change G (r*b.1,b.2) = g.height (r*b.1,b.2) at hb
    simp only [W,Wg,innerExcess,hb]
  have uni : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc (div_pos dp rp)).prod (uniqueDiffOn_Icc valid.2.1)
  have same : iteratedFDerivWithin ℝ 2 W D p = iteratedFDeriv ℝ 2 Wg p :=
    (eq.iteratedFDerivWithin_eq (eq.eq_of_nhdsWithin pd) 2).trans
      (iteratedFDerivWithin_eq_iteratedFDeriv uni hess.regular pd)
  change ContDiffWithinAt ℝ 2 W D p ∧ _
  rw [same]
  exact ⟨hess.regular.contDiffWithinAt.congr_of_eventuallyEq_of_mem eq pd,
    hess.zz_bound,hess.ll_bound,hess.zl_bound,hess.lz_bound,hess.norm_bound.trans_eq (by ring)⟩

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

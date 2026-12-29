module
public import RKPilot.GeneralTableau.DotMatchedShiftedSeam
import all RKPilot.GeneralTableau.BridgeDetuningSeam
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Adapt the inverse-phase argument of BridgeGlueGerm to the open
core law of a shifted graph and the actual finite image germs. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open BridgeDetuning ActualDetuningReadback AdmissionJets
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {d r h C K σ B E Kₑ : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
  {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}


private theorem launch_core (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (valid : U.valid) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    base w L (a L) ∈ collarCore U w := by
  have range := f.launch L hl
  exact collar_inside_core valid w (in_collar w valid.1
    ⟨by linarith only [range.1,valid.1],by linarith only [range.2,valid.1]⟩ hl)

/-- A local inverse chart is the germ of the pasted height relative to the
closed bridge. The first case uses a representation not at its outer
launch endpoint. At the inner endpoint we use the *actual* predecessor
in the invariant collar to move to the next arc, not a clamped phase. -/
private theorem shifted_germ_inner_rep (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (sh : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e)
    (c : CoreStep T J φ U w d r h S e) (valid : U.valid) (rp : 0 < r)
    (sp : 0 < σ) {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi)
    (reg : ∀ i ≤ N L+1, ∀ v ∈ Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (v,L))
    {j : ℕ} (hj : j ≤ N L+1) (ht : t ∈ Icc (3*U.δ/4) (a L)) (ta : t < a L)
    (g : TargetChart (phaseImage T J φ w d r h S j) (t,L)) :
    let D := Icc (0:ℝ) U.δ ×ˢ Icc U.Llo U.Lhi
    gluedHeight T J φ U w d r h S a N =ᶠ[𝓝[D] (target (phaseImage T J φ w d r h S j) (t,L))] g.height := by
  let lo := 3*U.δ/4
  let I := Icc U.Llo U.Lhi
  let D := Icc (0:ℝ) U.δ ×ˢ I
  let q := phaseImage T J φ w d r h S
  let b := target (q j) (t,L)
  let s := g.phase
  let x := fun i u l => (q i (u,l)).1
  have arc := f.family.arc L hl
  have rj := reg j hj t ht
  have cb : b.2 = L := rfl
  have sb : s b = t := g.atTarget
  have cs : ContinuousAt s b := g.smooth.continuousAt
  let top := fun p : Plane => predecessor w e (lo,p.2)
  have top_eq (l) (hL : l ∈ I) : top (0,l) = a l := by
    have eq := (c.predecessor_inverse (a l,l)).1
    change predecessor w e (inward w e l (a l),l) = a l at eq
    rw [f.family.endpoint l hL] at eq
    exact eq
  have top_at (p : Plane) (hp : p.2 ∈ I) : top p = a p.2 := top_eq p.2 hp
  have ctop : Continuous top := predecessor_continuous.comp (continuous_const.prodMk continuous_snd)
  have below : ∀ᶠ p in 𝓝 b, s p < top p := cs.eventually_lt ctop.continuousAt
    (by rw [sb,top_at b hl]; exact ta)
  have lowmem : lo ∈ Icc lo (a L) := left_mem_Icc.mpr (f.family.length_pos L hl).le
  have early : ∀ᶠ p in 𝓝 b, ∀ i : Fin j, 0 < x i lo p.2 := by
    apply Filter.eventually_all.mpr
    intro i
    have cx : ContinuousAt (fun p : Plane => x i lo p.2) b :=
      (reg i (by have := i.isLt; omega) lo lowmem).continuousAt.fst.comp_of_eq
        (f := fun p : Plane => (lo,p.2)) (continuous_const.prodMk continuous_snd).continuousAt rfl
    exact continuousAt_const.eventually_lt cx (arc.positive i (by have := i.isLt; omega) lo lowmem)
  have last {l} (hL : l ∈ I) (before : ∀ i : Fin j, 0 < x i lo l) : j ≤ N l+1 := by
    by_contra! fail
    exact (not_lt_of_ge (f.family.arc l hL).cover.2.1) (div_pos (before ⟨N l+1,fail⟩) rp)
  have read {p : Plane} (hL : p.2 ∈ I) (pre : ∀ i : Fin j, 0 < x i lo p.2)
      (held : (q j (s p,p.2)).1 = p.1) (high : s p < top p) (low : lo ≤ s p) :
      gluedHeight T J φ U w d r h S a N p = g.height p :=
    f.glued_eq sh valid rp sp hL ⟨j,last hL pre,s p,⟨low,(high.trans_eq (top_at p hL)).le⟩,Prod.ext held rfl⟩
  have inner : ∀ᶠ p in 𝓝[D] b, lo ≤ s p → gluedHeight T J φ U w d r h S a N p = g.height p := by
    filter_upwards [self_mem_nhdsWithin,early.filter_mono nhdsWithin_le_nhds,
      g.right.filter_mono nhdsWithin_le_nhds,below.filter_mono nhdsWithin_le_nhds] with p hp pre hx high low
    exact read hp.2 pre hx high low
  by_cases boundary : t = lo
  · obtain ⟨P,hP,mono⟩ := local_order rj (projection_positive arc hj ht rj)
    have inP := (sb ▸ cs.tendsto).eventually hP
    have cP : lo ∈ P := boundary ▸ mem_of_mem_nhds hP
    let outer := fun p : Plane => predecessor w e (s p,p.2)
    have outer0 : outer b = a L := by dsimp [outer]; rw [sb,boundary]; exact top_eq L hl
    have co : ContinuousAt outer b := predecessor_continuous.continuousAt.comp (cs.prodMk continuousAt_snd)
    have high := continuousAt_const.eventually_lt co (outer0 ▸ f.family.length_pos L hl)
    have back (p : Plane) : inward w e p.2 (outer p) = s p := (c.predecessor_inverse (s p,p.2)).2
    have launch := launch_core f valid hl
    have glue : ∀ᶠ p in 𝓝 b, q (j+1) (outer p,p.2) = q j (s p,p.2) := by
      have se := ((outer0 ▸ (co.prodMk continuousAt_snd).tendsto).eventually (c.seam_germ launch j))
      filter_upwards [se] with p hp
      have bb : inward w e p.2 (outer p) = s p := back p
      rw [bb] at hp
      exact congrArg (fun v : Plane => (OverlapOrbit.radius w v,v.2)) hp
    filter_upwards [inner,self_mem_nhdsWithin,early.filter_mono nhdsWithin_le_nhds,
      g.right.filter_mono nhdsWithin_le_nhds,
      (continuousAt_snd.tendsto.eventually (cb ▸ mono)).filter_mono nhdsWithin_le_nhds,
      inP.filter_mono nhdsWithin_le_nhds,high.filter_mono nhdsWithin_le_nhds,
      glue.filter_mono nhdsWithin_le_nhds] with p ok hp pre hx order hs ho se
    by_cases low : lo ≤ s p
    · exact ok low
    have sl := lt_of_not_ge low
    have xpos : 0 < x j lo p.2 := lt_of_le_of_lt hp.1.1 ((order hs cP sl).trans_eq' hx)
    have extra : j+1 ≤ N p.2+1 := by
      have jj := last hp.2 pre
      by_contra! fail
      have eq : j = N p.2+1 := by omega
      rw [eq] at xpos
      exact (not_lt_of_ge (f.family.arc p.2 hp.2).cover.2.1) (div_pos xpos rp)
    have upper : outer p ≤ a p.2 := (f.family.order p.2 hp.2).le_iff_le.mp
      (by rw [back,f.family.endpoint p.2 hp.2]; exact sl.le)
    have hit : q (j+1) (outer p,p.2) = (p.1,g.height p) := se.trans (Prod.ext hx rfl)
    exact f.glued_eq sh valid rp sp hp.2 ⟨j+1,extra,outer p,⟨ho.le,upper⟩,hit⟩
  · have above := continuousAt_const.eventually_lt cs (sb ▸ lt_of_le_of_ne ht.1 (Ne.symm boundary))
    filter_upwards [inner,above.filter_mono nhdsWithin_le_nhds] with p eq hp using eq hp.le

/-- The germ statement holds for *every* inverse chart at an inner retained
target. At an outer launch endpoint below the launch band, use the other
representation of the same seam. -/
theorem ShiftedSection.glued_germ (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (sh : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e)
    (c : CoreStep T J φ U w d r h S e) (valid : U.valid) (rp : 0 < r)
    (sp : 0 < σ) {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi)
    (reg : ∀ i ≤ N L+1, ∀ v ∈ Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (v,L))
    {j : ℕ} (hj : j ≤ N L+1) (ht : t ∈ Icc (3*U.δ/4) (a L))
    (inner : (phaseImage T J φ w d r h S j (t,L)).1 < 3*U.δ/4)
    (g : TargetChart (phaseImage T J φ w d r h S j) (t,L)) :
    let D := Icc (0:ℝ) U.δ ×ˢ Icc U.Llo U.Lhi
    gluedHeight T J φ U w d r h S a N =ᶠ[𝓝[D] (target (phaseImage T J φ w d r h S j) (t,L))] g.height := by
  let lo := 3*U.δ/4
  let q := phaseImage T J φ w d r h S
  let D := Icc (0:ℝ) U.δ ×ˢ Icc U.Llo U.Lhi
  rcases lt_or_eq_of_le ht.2 with ta|ta
  · exact shifted_germ_inner_rep f sh c valid rp sp hl reg hj ht ta g
  · subst t
    have jp : j ≠ 0 := by
      rintro rfl
      rw [launch_radius] at inner
      linarith [f.family.length_pos L hl]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp
    have hi : i ≤ N L := by omega
    have start : lo ∈ Icc lo (a L) := left_mem_Icc.mpr (f.family.length_pos L hl).le
    have sm := reg i (by omega) lo start
    obtain ⟨k⟩ := target_chart sm (projection_positive (f.family.arc L hl) (show i ≤ N L+1 by omega) start sm)
    have gl := shifted_germ_inner_rep f sh c valid rp sp hl reg (show i ≤ N L+1 by omega) start (f.family.length_pos L hl) k
    have launch := launch_core f valid hl
    have seam := c.seam_target_jet launch (f.family.endpoint L hl) i k g
    change target (q (i+1)) (a L,L) = target (q i) (lo,L) ∧ _ at seam
    exact (seam.1 ▸ gl).trans (seam.2.1.symm.filter_mono nhdsWithin_le_nhds)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

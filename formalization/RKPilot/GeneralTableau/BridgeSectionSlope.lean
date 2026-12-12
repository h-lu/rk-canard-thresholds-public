module
public import RKPilot.GeneralTableau.BridgeMixedExcess
public import RKPilot.GeneralTableau.BridgeTransportEstimates
public import RKPilot.GeneralTableau.BridgeDetuningSeam
import all RKPilot.GeneralTableau.BridgeDetuningSeam
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The actual physical slope at the selected zero, as detuning varies. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {U : Uniform} {w : Wing} {d r h ℓ C L : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
  {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}

/-- The phase is the unique retained zero at this detuning. -/
def SectionFamily.zeroSlope (f : SectionFamily T J φ U w d r h C S e a N y) (l : ℝ) : ℝ :=
  if hl : l ∈ Icc U.Llo U.Lhi then
    phaseSlope (phaseImage T J φ w d r h S (N l+1)) ((f.arc l hl).phase.exists.choose,l)
  else 0

private theorem slope_at_hit (f : SectionFamily T J φ U w d r h C S e a N y)
    {l t : ℝ} {i : ℕ} (hl : l ∈ Icc U.Llo U.Lhi) (hi : i ≤ N l+1)
    (ht : t ∈ Icc (3*U.δ/4) (a l)) (hit : (phaseImage T J φ w d r h S i (t,l)).1 = 0) :
    f.zeroSlope l = phaseSlope (phaseImage T J φ w d r h S i) (t,l) := by
  have arc := f.arc l hl
  have last : i = N l+1 := by
    by_contra ne
    have pos := arc.positive i (by omega) t ht
    change 0 < (phaseImage T J φ w d r h S i (t,l)).1 at pos
    linarith only [pos,hit]
  subst i
  have zero : (arcPoint T J φ w d r h l S (N l+1) t).1 = 0 := by
    change outward w*_ = 0 at hit
    exact (mul_eq_zero.mp hit).resolve_left (by cases w <;> norm_num [outward])
  rw [SectionFamily.zeroSlope,dite_eq_left hl,arc.phase.unique arc.phase.exists.choose_spec ⟨ht,zero⟩]

private theorem slope_of_image {q : Plane → Plane} {b : Plane} {g : Plane → ℝ}
    (reg : DifferentiableAt ℝ q b) (pos : 0 < (fderiv ℝ q b (1,0)).1)
    (height : DifferentiableAt ℝ g (target q b))
    (graph : (fun z => g (target q z)) =ᶠ[𝓝 b] fun z => (q z).2) :
    phaseSlope q b = fderiv ℝ g (target q b) (1,0) := by
  let v := fderiv ℝ q b (1,0)
  let G := fderiv ℝ g (target q b)
  have dh := height.hasFDerivAt.comp b (reg.hasFDerivAt.fst.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have df := reg.hasFDerivAt.snd.unique (dh.congr_of_eventuallyEq graph.symm)
  have eq : v.2 = G (v.1,0) := congrArg (fun A : Plane →L[ℝ] ℝ => A (1,0)) df
  rw [show ((v.1,0):Plane) = v.1 • ((1,0):Plane) by ext <;> simp,map_smul] at eq
  exact (div_eq_iff pos.ne').mpr (eq.trans (mul_comm ..))

/-- The slope of the final image has the same closed-interval germ as the
spatial column of the original fixed-target chart. At an endpoint hit the
next launch represents that very germ on the other side of the switch. -/
theorem selected_zero_slope_germ (rp : 0 < r) (hl : L ∈ Icc U.Llo U.Lhi)
    (c : CollarChoice T J φ U w d r h ℓ S e) (f : SectionFamily T J φ U w d r h C S e a N y)
    (stages : ∀ l ∈ Icc U.Llo U.Lhi, ∀ᶠ k in 𝓝 l, BranchRegular T J U w d (r^2) h k)
    (curve : ∀ l ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3*U.δ/4) (a l), ContDiffAt ℝ 2 φ (outward w*t))
    (plateau : base w L (a L) ∈ normalBase U w) {t : ℝ} (ht : t ∈ Icc (3*U.δ/4) (a L))
    (zero : (arcPoint T J φ w d r h L S (N L+1) t).1 = 0)
    (g : TargetChart (phaseImage T J φ w d r h S (N L+1)) (t,L)) :
    f.zeroSlope =ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun l => fderiv ℝ g.height (0,l) (1,0) := by
  let lo := 3*U.δ/4
  let j := N L+1
  let I := Icc U.Llo U.Lhi
  let q := phaseImage T J φ w d r h S
  let x := fun i t l => (q i (t,l)).1
  let s := fun l => g.phase (0,l)
  have arc := f.arc L hl
  have reg (i) (hi : i ≤ j) (u) (hu : u ∈ Icc lo (a L)) : ContDiffAt ℝ 2 (q i) (u,L) :=
    image_regular (stages L hl).self_of_nhds c (curve L hl u hu) arc hi hu
  have rj := reg j le_rfl t ht
  have hit : x j t L = 0 := by change outward w*_ = 0; rw [zero,mul_zero]
  have atZero : target (q j) (t,L) = (0,L) := Prod.ext hit rfl
  have base_s : s L = t := by change g.phase (0,L) = t; rw [← atZero]; exact g.atTarget
  have line : ContinuousAt (fun l : ℝ => ((0,l):Plane)) L := continuousAt_const.prodMk continuousAt_id
  have cs : ContinuousAt s L := (atZero ▸ g.smooth.continuousAt).comp line
  have held : ∀ᶠ l in 𝓝 L, x j (s l) l = 0 := line.tendsto.eventually (atZero ▸ g.right)
  have heights : ∀ᶠ l in 𝓝 L, DifferentiableAt ℝ g.height (0,l) :=
    line.tendsto.eventually ((atZero ▸ (g.height_smooth rj).eventually (by decide)).mono
      fun _ hr => hr.differentiableAt (by decide))
  let onImage := fun i (p : Plane) => g.height (target (q i) p) = (q i p).2
  have onJ : ∀ᶠ l in 𝓝 L, ∀ᶠ p in 𝓝 (s l,l), onImage j p :=
    (base_s ▸ (cs.prodMk continuousAt_id).tendsto).eventually g.on_image.eventually_nhds
  have read {i l v} (hL : l ∈ I) (hi : i ≤ N l+1) (hv : v ∈ Icc lo (a l))
      (atZero : x i v l = 0) (smooth : DifferentiableAt ℝ g.height (0,l))
      (graph : ∀ᶠ p in 𝓝 (v,l), onImage i p) :
      f.zeroSlope l = fderiv ℝ g.height (0,l) (1,0) := by
    have eq : target (q i) (v,l) = (0,l) := Prod.ext atZero rfl
    have rr := image_regular (stages l hL).self_of_nhds c (curve l hL v hv) (f.arc l hL) hi hv
    rw [slope_at_hit f hL hi hv atZero,← eq]
    exact slope_of_image (rr.differentiableAt (by decide)) (projection_positive (f.arc l hL) hi hv rr)
      (eq ▸ smooth) graph
  have rightPos : 0 < x j (a L) L := (div_pos_iff_of_pos_right rp).mp arc.cover.2.2
  have ta : t < a L := lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [hit,rightPos])
  let top := fun l => predecessor w e (lo,l)
  have top_eq (l) (hL : l ∈ I) : top l = a l := by
    have h := (predecessor_inward c (a l,l)).1
    rwa [f.endpoint l hL] at h
  have ct : Continuous top := predecessor_continuous.comp (continuous_const.prodMk continuous_id)
  have below := cs.eventually_lt ct.continuousAt (by rw [base_s,top_eq L hl]; exact ta : s L < top L)
  have early : ∀ᶠ l in 𝓝 L, ∀ i : Fin j, 0 < x i lo l := by
    apply Filter.eventually_all.mpr
    intro i
    have low : lo ∈ Icc lo (a L) := left_mem_Icc.mpr (f.length_pos L hl).le
    have cx := (reg i i.isLt.le lo low).continuousAt.fst.comp (f := fun l => (lo,l))
      (continuousAt_const.prodMk continuousAt_id)
    exact continuousAt_const.eventually_lt cx (arc.positive i (by have := i.isLt; dsimp [j] at this; omega) lo low)
  have last {l} (hL : l ∈ I) (before : ∀ i : Fin j, 0 < x i lo l) : j ≤ N l+1 := by
    by_contra! shorter
    exact (not_lt_of_ge (f.arc l hL).cover.2.1) (div_pos (before ⟨N l+1,shorter⟩) rp)
  have inner : ∀ᶠ l in 𝓝[I] L, lo ≤ s l → f.zeroSlope l = fderiv ℝ g.height (0,l) (1,0) := by
    filter_upwards [self_mem_nhdsWithin,early.filter_mono nhdsWithin_le_nhds,below.filter_mono nhdsWithin_le_nhds,
      held.filter_mono nhdsWithin_le_nhds,onJ.filter_mono nhdsWithin_le_nhds,heights.filter_mono nhdsWithin_le_nhds]
      with l hL before hi hz hg dh low
    exact read hL (last hL before) ⟨low,(hi.trans_eq (top_eq l hL)).le⟩ hz dh hg
  by_cases boundary : t = lo
  · obtain ⟨P,hP,mono⟩ := local_order rj (projection_positive arc (i := j) le_rfl ht rj)
    have inP := (base_s ▸ cs.tendsto).eventually hP
    have cP : lo ∈ P := boundary ▸ mem_of_mem_nhds hP
    let outer := fun l => predecessor w e (s l,l)
    let inwardBase := fun b : Plane => (inward w e b.2 b.1,b.2)
    have outer0 : outer L = a L := by dsimp only [outer]; rw [base_s,boundary]; exact top_eq L hl
    have co : ContinuousAt outer L := predecessor_continuous.continuousAt.comp (cs.prodMk continuousAt_id)
    have high := continuousAt_const.eventually_lt co (outer0 ▸ f.length_pos L hl)
    have back (l) : inward w e l (outer l) = s l := (predecessor_inward c (s l,l)).2
    have gl : ∀ᶠ p in 𝓝 (a L,L), q (j+1) p = q j (inwardBase p) :=
      (seam_germ c (stages L hl) plateau j).mono fun p v => congrArg (frame w) v
    have inside : Continuous inwardBase := by dsimp [inwardBase,inward,OverlapOrbit.radius,base]; fun_prop
    have here : inwardBase (a L,L) = (t,L) := Prod.ext ((f.endpoint L hl).trans boundary.symm) rfl
    have onOuter : ∀ᶠ p in 𝓝 (a L,L), onImage (j+1) p := by
      filter_upwards [gl,(here ▸ inside.tendsto (a L,L)).eventually g.on_image] with p step good
      change g.height ((q (j+1) p).1,p.2) = (q (j+1) p).2
      rw [step]; exact good
    have go := (outer0 ▸ (co.prodMk continuousAt_id).tendsto).eventually gl
    have germ := (outer0 ▸ (co.prodMk continuousAt_id).tendsto).eventually onOuter.eventually_nhds
    filter_upwards [inner,self_mem_nhdsWithin,early.filter_mono nhdsWithin_le_nhds,held.filter_mono nhdsWithin_le_nhds,
      mono.filter_mono nhdsWithin_le_nhds,inP.filter_mono nhdsWithin_le_nhds,high.filter_mono nhdsWithin_le_nhds,
      go.filter_mono nhdsWithin_le_nhds,germ.filter_mono nhdsWithin_le_nhds,heights.filter_mono nhdsWithin_le_nhds]
      with l ok hL pre hz order hs high step hg dh
    by_cases low : lo ≤ s l
    · exact ok low
    · have sl := lt_of_not_ge low
      have xpos := (order hs cP sl).trans_eq' hz
      have extra : j+1 ≤ N l+1 := by
        by_contra! fail
        have hj := last hL pre
        have eq : j = N l+1 := by omega
        change 0 < x j lo l at xpos
        rw [eq] at xpos
        exact (not_lt_of_ge (f.arc l hL).cover.2.1) (div_pos xpos rp)
      have hb : outer l ≤ a l := (f.order l hL).le_iff_le.mp (by rw [back,f.endpoint l hL]; exact sl.le)
      have z0 : x (j+1) (outer l) l = 0 := by
        change (q (j+1) (outer l,l)).1 = 0
        change q (j+1) (outer l,l) = q j (inwardBase (outer l,l)) at step
        rw [step,show inwardBase (outer l,l) = (s l,l) from Prod.ext (back l) rfl]; exact hz
      exact read hL extra ⟨high.le,hb⟩ z0 dh hg
  · have above := continuousAt_const.eventually_lt cs (base_s ▸ lt_of_le_of_ne ht.1 (Ne.symm boundary))
    filter_upwards [inner,above.filter_mono nhdsWithin_le_nhds] with l ok low using ok low.le

/-- Symmetry of the chart Hessian converts the spatial derivative of the
detuning column into the L-derivative of the selected physical slope. -/
theorem mixed_section_derivative {g : Plane → ℝ} {s : ℝ → ℝ} {lo hi L : ℝ}
    (reg : ContDiffAt ℝ 2 g (0,L)) (hl : L ∈ Icc lo hi)
    (germ : s =ᶠ[𝓝[Icc lo hi] L] fun l => fderiv ℝ g (0,l) (1,0)) :
    HasDerivWithinAt s (secondVariation g (0,L) (1,0) (0,1)) (Icc lo hi) L := by
  have d := (ContinuousLinearMap.apply ℝ ℝ ((1,0):Plane)).hasFDerivAt.comp_hasDerivAt L
    (((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt L
      ((hasDerivAt_const L (0:ℝ)).prodMk (hasDerivAt_id' L)))
  rw [SecondVariation.apply_eq,(reg.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)]
  exact d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem germ hl

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

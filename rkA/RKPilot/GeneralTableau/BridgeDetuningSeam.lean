module
public import RKPilot.GeneralTableau.BridgeDetuningTarget
import all RKPilot.GeneralTableau.OverlapOrbit

/-! The endpoint transition of the actual closed arc and the selected section
as the last image changes with detuning. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {U : Uniform} {w : Wing} {d r h L ℓ C : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

/-- Launch phase on the next outer copy of the fundamental arc. -/
def predecessor (w : Wing) (e : Plane ≃ₜ Plane) (b : Plane) : ℝ :=
  radius w (e.symm (base w b.2 b.1))

theorem predecessor_continuous : Continuous (predecessor w e) := by
  unfold predecessor OverlapOrbit.radius base
  fun_prop

private theorem preserves_L (c : CollarChoice T J φ U w d r h ℓ S e) (b : Plane) : (e b).2 = b.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := c
  rw [sel.location.step.inverse.forward,baseOnGraph,sel.location.chart.fixed.cutoff]

theorem predecessor_inward (c : CollarChoice T J φ U w d r h ℓ S e) (b : Plane) :
    predecessor w e (inward w e b.2 b.1,b.2) = b.1 ∧ inward w e b.2 (predecessor w e b) = b.1 := by
  have fwd : base w b.2 (radius w (e (base w b.2 b.1))) = e (base w b.2 b.1) :=
    rebase (w := w) (preserves_L c (base w b.2 b.1))
  have back : (e.symm (base w b.2 b.1)).2 = b.2 := by
    simpa only [e.apply_symm_apply,base] using (preserves_L c (e.symm (base w b.2 b.1))).symm
  constructor
  · change radius w (e.symm (base w b.2 (radius w (e (base w b.2 b.1))))) = b.1
    rw [fwd,e.symm_apply_apply,radius_base]
  · change radius w (e (base w b.2 (radius w (e.symm (base w b.2 b.1))))) = b.1
    rw [rebase back,e.apply_symm_apply,radius_base]

/-- Collar invariance holds on an open set of launches before iteration.
Transporting that equality identifies the two images on an entire germ. -/
theorem seam_germ {a : ℝ} (c : CollarChoice T J φ U w d r h ℓ S e)
    (stage : ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l)
    (ha : base w L a ∈ normalBase U w) (i : ℕ) :
    ∀ᶠ b : Plane in 𝓝 (a,L), point T J φ w d r h S (i+1) b =
      point T J φ w d r h S i (inward w e b.2 b.1,b.2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := c
  have cont : Continuous (fun b : Plane => base w b.2 b.1) := by unfold base; fun_prop
  have openB : IsOpen (normalBase U w) := isOpen_ball.prod isOpen_ball
  filter_upwards [(cont.tendsto (a,L)).eventually (openB.mem_nhds ha),
    continuous_snd.continuousAt.tendsto.eventually stage] with b hb hl
  let z := base w b.2 b.1
  let start := collarGraphPoint φ (r^2) S
  have law := sel.location.endpoint z hb
  have step := (hl _ _ ((law.2.1 _).mpr rfl)).1
  have loc : base w b.2 (inward w e b.2 b.1) = e z := rebase law.1
  change (advance T J d (r^2) h b.2 w)^[i+1] (start z) =
    (advance T J d (r^2) h b.2 w)^[i] (start (base w b.2 (inward w e b.2 b.1)))
  rw [Function.iterate_succ_apply,loc]
  exact congrArg ((advance T J d (r^2) h b.2 w)^[i]) step

/-- Adjacent endpoint charts at one physical target, including all first
and second derivatives in target abscissa and detuning. -/
def TargetSeam {q q' : Plane → Plane} {b b' : Plane} (g : TargetChart q b) (k : TargetChart q' b') : Prop :=
  let p := target q b
  let p' := target q' b'
  p' = p ∧ k.height =ᶠ[𝓝 p'] g.height ∧ fderiv ℝ k.height p' = fderiv ℝ g.height p ∧
    ∀ v u, secondVariation k.height p' v u = secondVariation g.height p v u

theorem seam_target_jet {a lo : ℝ} (c : CollarChoice T J φ U w d r h ℓ S e)
    (stage : ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l) (ha : base w L a ∈ normalBase U w)
    (endpoint : inward w e L a = lo) (i : ℕ)
    (g : TargetChart (phaseImage T J φ w d r h S i) (lo,L))
    (k : TargetChart (phaseImage T J φ w d r h S (i+1)) (a,L)) : TargetSeam g k := by
  let q := phaseImage T J φ w d r h S
  let p := target (q (i+1)) (a,L)
  let lift := fun z : Plane => (k.phase z,z.2)
  let inner := fun b : Plane => (inward w e b.2 b.1,b.2)
  have atOuter : lift p = (a,L) := Prod.ext k.atTarget rfl
  have atInner : inner (a,L) = (lo,L) := Prod.ext endpoint rfl
  have toOuter : Tendsto lift (𝓝 p) (𝓝 (a,L)) := atOuter ▸ (k.smooth.continuousAt.prodMk continuousAt_snd).tendsto
  have cont : Continuous inner := by
    dsimp only [inner,inward,OverlapOrbit.radius,base]
    fun_prop
  have toInner : Tendsto (inner ∘ lift) (𝓝 p) (𝓝 (lo,L)) := atInner ▸ (cont.tendsto (a,L)).comp toOuter
  have seam : ∀ᶠ b in 𝓝 (a,L), q (i+1) b = q i (inner b) := by
    filter_upwards [seam_germ c stage ha i] with b hb
    exact congrArg (fun v : Plane => (radius w v,v.2)) hb
  have shared : p = target (q i) (lo,L) := by
    have coord : (q (i+1) (a,L)).1 = (q i (lo,L)).1 := congrArg Prod.fst (seam.self_of_nhds.trans (congrArg (q i) atInner))
    exact Prod.ext coord rfl
  have same : k.height =ᶠ[𝓝 p] g.height := by
    filter_upwards [toOuter.eventually seam,k.right,toInner.eventually g.on_image] with z step hx equal
    change g.height (target (q i) (inner (lift z))) = (q i (inner (lift z))).2 at equal
    have hits : target (q i) (inner (lift z)) = z := Prod.ext ((congrArg Prod.fst step).symm.trans hx) rfl
    rw [hits,← step] at equal
    exact equal.symm
  exact ⟨shared,same,same.fderiv_eq.trans (congrArg (fderiv ℝ g.height) shared),
    fun v u => (SecondVariation.congr same v u).trans (congrArg (fun z => secondVariation g.height z v u) shared)⟩

/-- Horizontal monotonicity also holds on an open phase interval about a
boundary launch. This is used when an inverse phase leaves its closed arc. -/
private theorem local_order {q : Plane → Plane} {b : Plane}
    (reg : ContDiffAt ℝ 2 q b) (pos : 0 < (fderiv ℝ q b (1,0)).1) :
    ∃ I ∈ 𝓝 b.1, ∀ᶠ l in 𝓝 b.2, StrictMonoOn (fun t => (q (t,l)).1) I := by
  have dc := (reg.fderiv_right (m := 1) (by norm_num)).continuousAt
  have cp : ContinuousAt (fun u => (fderiv ℝ q u (1,0)).1) b := (dc.clm_apply continuousAt_const).fst
  have good : ∀ᶠ p in 𝓝 b, DifferentiableAt ℝ q p ∧ 0 < (fderiv ℝ q p (1,0)).1 :=
    ((reg.eventually (by decide)).mono fun _ a => a.differentiableAt (by decide)).and
      (continuousAt_const.eventually_lt cp pos)
  obtain ⟨I,iL,D,dL,sub⟩ := mem_nhds_prod_iff.mp good
  obtain ⟨ε,ep,inc⟩ := Metric.mem_nhds_iff.mp iL
  refine ⟨ball b.1 ε,ball_mem_nhds _ ep,?_⟩
  filter_upwards [dL] with l hl
  have col (t) (ht : t ∈ ball b.1 ε) := (sub (Set.mk_mem_prod (inc ht) hl)).1.hasFDerivAt.fst.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t l))
  apply strictMonoOn_of_deriv_pos (convex_ball ..) (fun t ht => (col t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [(col t (interior_subset ht)).deriv]
  exact (sub (Set.mk_mem_prod (inc (interior_subset ht)) hl)).2

/-- The finite retained-family data on a single selected collar. The section
ordinate ranges over precisely the closed images up to the first crossing. -/
structure SectionFamily (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h C : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) (a : ℝ → ℝ) (N : ℝ → ℕ) (y : ℝ → ℝ) : Prop where
  endpoint : ∀ l ∈ Icc U.Llo U.Lhi, inward w e l (a l) = 3*U.δ/4
  length_pos : ∀ l ∈ Icc U.Llo U.Lhi, 3*U.δ/4 < a l
  order : ∀ l ∈ Icc U.Llo U.Lhi, StrictMono (inward w e l)
  arc : ∀ l ∈ Icc U.Llo U.Lhi, SectionArc T J φ U w d r h l C S (a l) (N l)
  value : ∀ l ∈ Icc U.Llo U.Lhi, ∃ i ≤ N l+1, ∃ t ∈ Icc (3*U.δ/4) (a l),
    point T J φ w d r h S i (t,l) = (0,y l)

private theorem value_at {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}
    (f : SectionFamily T J φ U w d r h C S e a N y) {l t : ℝ} (hl : l ∈ Icc U.Llo U.Lhi)
    {j : ℕ} (hj : j ≤ N l+1) (ht : t ∈ Icc (3*U.δ/4) (a l))
    (hit : (phaseImage T J φ w d r h S j (t,l)).1 = 0) :
    y l = (point T J φ w d r h S j (t,l)).2 := by
  have x : (point T J φ w d r h S j (t,l)).1 = 0 := by
    change outward w * _ = 0 at hit
    exact (mul_eq_zero.mp hit).resolve_left (by cases w <;> norm_num [outward])
  exact (f.arc l hl).sectionValue.unique (f.value l hl) ⟨j,hj,t,ht,Prod.ext x rfl⟩

/-- On the closed detuning interval the selected height has the same germ
as the unrestricted fixed-target chart. At a seam the continuation can use
the next outer launch and one extra iterate. -/
theorem selected_section_germ {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}
    (rp : 0 < r) (hl : L ∈ Icc U.Llo U.Lhi) (c : CollarChoice T J φ U w d r h ℓ S e)
    (f : SectionFamily T J φ U w d r h C S e a N y)
    (stage : ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l)
    (curve : ∀ t ∈ Icc (3*U.δ/4) (a L), ContDiffAt ℝ 2 φ (outward w*t))
    (plateau : base w L (a L) ∈ normalBase U w)
    {t : ℝ} (ht : t ∈ Icc (3*U.δ/4) (a L))
    (zero : (arcPoint T J φ w d r h L S (N L+1) t).1 = 0) :
    let q := phaseImage T J φ w d r h S (N L+1)
    ∃ g : TargetChart q (t,L), y =ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun l => g.height (0,l) := by
  let lo := 3*U.δ/4
  let j := N L+1
  let I := Icc U.Llo U.Lhi
  let q := phaseImage T J φ w d r h S
  let x := fun i u l => (q i (u,l)).1
  have arc := f.arc L hl
  have reg (i) (hi : i ≤ j) (u) (hu : u ∈ Icc lo (a L)) :
      ContDiffAt ℝ 2 (q i) (u,L) := image_regular stage.self_of_nhds c (curve u hu) arc hi hu
  have rj := reg j le_rfl t ht
  have pos := projection_positive arc (i := j) le_rfl ht rj
  obtain ⟨g⟩ := target_chart rj pos
  have hit : x j t L = 0 := by change outward w * _ = 0; rw [zero,mul_zero]
  have atZero : target (q j) (t,L) = (0,L) := Prod.ext hit rfl
  let s := fun l => g.phase (0,l)
  have base_s : s L = t := by change g.phase (0,L) = t; rw [← atZero]; exact g.atTarget
  have cs : ContinuousAt s L := ((atZero ▸ g.smooth.continuousAt).comp (f := fun l : ℝ => (0,l))
    (continuousAt_const.prodMk continuousAt_id))
  have held : ∀ᶠ l in 𝓝 L, x j (s l) l = 0 :=
    ((continuousAt_const (y := (0:ℝ))).prodMk (continuousAt_id (x := L))).tendsto.eventually (atZero ▸ g.right)
  have lowmem : lo ∈ Icc lo (a L) := left_mem_Icc.mpr (f.length_pos L hl).le
  have rightPos : 0 < x j (a L) L := (div_pos_iff_of_pos_right rp).mp arc.cover.2.2
  have ta : t < a L := lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [rightPos,hit])
  let top := fun l => predecessor w e (lo,l)
  have top_eq (l) (hL : l ∈ I) : top l = a l := by
    have a0 := (predecessor_inward c (a l,l)).1
    rwa [f.endpoint l hL] at a0
  have ctop : Continuous top := predecessor_continuous.comp (continuous_const.prodMk continuous_id)
  have below : ∀ᶠ l in 𝓝 L, s l < top l := cs.eventually_lt ctop.continuousAt
    (by rw [base_s,top_eq L hl]; exact ta)
  have early : ∀ᶠ l in 𝓝 L, ∀ i : Fin j, 0 < x i lo l := by
    apply Filter.eventually_all.mpr
    intro i
    have cx : ContinuousAt (x i lo) L := (reg i i.isLt.le lo lowmem).continuousAt.fst.comp
      (f := fun l => (lo,l)) (continuousAt_const.prodMk continuousAt_id)
    exact continuousAt_const.eventually_lt cx (arc.positive i (by have := i.isLt; dsimp [j] at this; omega) lo lowmem)
  have lasts {l} (hL : l ∈ I) (before : ∀ i : Fin j, 0 < x i lo l) : j ≤ N l+1 := by
    by_contra! fail
    have dx := before ⟨N l+1,fail⟩
    exact (not_lt_of_ge (f.arc l hL).cover.2.1) (div_pos dx rp)
  refine ⟨g,?_⟩
  by_cases boundary : t = lo
  · obtain ⟨P,hP,mono⟩ := local_order rj pos
    have inP : ∀ᶠ l in 𝓝 L, s l ∈ P := (base_s ▸ cs.tendsto).eventually hP
    have cP : lo ∈ P := boundary ▸ mem_of_mem_nhds hP
    let outer := fun l => predecessor w e (s l,l)
    have outer0 : outer L = a L := by dsimp only [outer]; rw [base_s,boundary]; exact top_eq L hl
    have co : ContinuousAt outer L := predecessor_continuous.continuousAt.comp (cs.prodMk continuousAt_id)
    have high : ∀ᶠ l in 𝓝 L, lo < outer l := continuousAt_const.eventually_lt co
      (outer0 ▸ f.length_pos L hl)
    have seam := (outer0 ▸ (co.prodMk continuousAt_id).tendsto).eventually (seam_germ c stage plateau j)
    filter_upwards [self_mem_nhdsWithin,held.filter_mono nhdsWithin_le_nhds,below.filter_mono nhdsWithin_le_nhds,
      early.filter_mono nhdsWithin_le_nhds,mono.filter_mono nhdsWithin_le_nhds,inP.filter_mono nhdsWithin_le_nhds,
      high.filter_mono nhdsWithin_le_nhds,seam.filter_mono nhdsWithin_le_nhds] with l hL hz ha pre order hs ho glue
    have last := lasts hL pre
    by_cases inner : lo ≤ s l
    · exact value_at f hL last ⟨inner,(ha.trans_eq (top_eq l hL)).le⟩ hz
    · have sl := lt_of_not_ge inner
      have xpos := (order hs cP sl).trans_eq' hz
      have extra : j+1 ≤ N l+1 := by
        by_contra! fail
        have equal : j = N l+1 := by omega
        change 0 < x j lo l at xpos
        rw [equal] at xpos
        exact (not_lt_of_ge (f.arc l hL).cover.2.1) (div_pos xpos rp)
      have back := (predecessor_inward c (s l,l)).2
      change inward w e l (outer l) = s l at back
      have bound : outer l ≤ a l := (f.order l hL).le_iff_le.mp (by rw [back,f.endpoint l hL]; exact sl.le)
      change point T J φ w d r h S (j+1) (outer l,l) =
        point T J φ w d r h S j (inward w e l (outer l),l) at glue
      rw [back] at glue
      have xzero : (q (j+1) (outer l,l)).1 = 0 := by
        change radius w (point T J φ w d r h S (j+1) (outer l,l)) = 0
        rw [glue]; exact hz
      change y l = (point T J φ w d r h S j (s l,l)).2
      exact (value_at f hL extra ⟨ho.le,bound⟩ xzero).trans (congrArg Prod.snd glue)
  · have above : ∀ᶠ l in 𝓝 L, lo < s l := continuousAt_const.eventually_lt cs
      (base_s ▸ lt_of_le_of_ne ht.1 (Ne.symm boundary))
    filter_upwards [self_mem_nhdsWithin,held.filter_mono nhdsWithin_le_nhds,below.filter_mono nhdsWithin_le_nhds,
      early.filter_mono nhdsWithin_le_nhds,above.filter_mono nhdsWithin_le_nhds] with l hL hz ha pre hs
    exact value_at f hL (lasts hL pre) ⟨hs.le,(ha.trans_eq (top_eq l hL)).le⟩ hz

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

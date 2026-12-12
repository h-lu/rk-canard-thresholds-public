module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeSecondSecant
import all RKPilot.GeneralTableau.BridgeDetuningSeam

/-! Read the original glued center function through a change in
the retained stopping index. The seam used at a crossing is the
full physical germ of the R22 completed launch. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
  {d r h η K C Csection : ℝ} {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
  {a : ℝ→ℝ} {N : ℝ→ℕ}


/-- Read the literal glued graph at x=0 from any actual retained
point with outward radius zero. No independent section selection. -/
theorem same_glued_center_value_at
    (rp : 0<r) (hp : 0<h) (δp : 0<U.δ)
    (g : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    {l t : ℝ} (hl : l∈Icc U.Llo U.Lhi) {j : ℕ} (hj : j≤N l+1)
    (ht : t∈Icc (3*U.δ/4) (a l))
    (hit : (phaseImage T (canonicalDatum ρ) φ w d r h S j (t,l)).1=0) :
    sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 l=
      (point T (canonicalDatum ρ) φ w d r h S j (t,l)).2 := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S j (t,l)
  have read : ArcReading T (canonicalDatum ρ) φ U w d r h S a N (0,l) q.2 :=
    ⟨j,hj,t,ht,Prod.ext hit rfl⟩
  change gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (outward w*0,l)=q.2
  rw [mul_zero,gluedHeight,ite_eq_left (show (0:ℝ)<U.δ/2 by positivity)]
  exact same_completed_retained_eq rp hp (g.arcs l hl) read

set_option maxHeartbeats 3000000 in
/-- At an interior center phase the actual projected chart
continues in the same cell. At a seam, if it leaves that cell
through its lower launch endpoint, the exact completed inverse
launch gives the next outer copy. The old positive early
images and the new final-cover sign certify retention of that
extra cell; N(l) is never assumed locally constant. -/
theorem same_completed_center_readout_germ {Uc : Uniform} {m L : ℝ}
    (rp : 0<r) (hp : 0<h) (δp : 0<U.δ) (hl : L∈Icc U.Llo U.Lhi)
    (buf : CompletionBuffer Uc w m)
    (data : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2)
    (ir : Continuous σ)
    (strict : ∀ l, StrictMono (completedInwardRadius P S w l))
    (agree : ∀ z∈buf.core, P (z,S z)=originalMap T (canonicalDatum ρ) φ w d (r^2) h (z,S z))
    (fixed : ∀ z,(P (z,S z)).2=S (P (z,S z)).1)
    (plateau : base w L (a L)∈buf.core)
    (regular : ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    {t : ℝ} (ht : t∈Icc (3*U.δ/4) (a L))
    (zero : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0) :
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)
    ∃ g : TargetChart q (t,L),
      sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 =ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun l=>g.height (0,l) := by
  let lo := 3*U.δ/4
  let j := N L+1
  let I := Icc U.Llo U.Lhi
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let x := fun i u l => (q i (u,l)).1
  have arc := (data.arcs L hl).arc
  have len (l : ℝ) (hL : l∈I) : lo<a l := by
    have b := (data.arcs l hL).range.1
    dsimp [lo]
    linarith only [b,mul_pos hp (sq_pos_of_pos rp)]
  have endpoint (l : ℝ) (hL : l∈I) : completedInwardRadius P S w l (a l)=lo := (data.arcs l hL).endpoint
  have li (l : ℝ) := (actual_radial_inverse (w:=w) (L:=l) left right frozen).1
  have ri (l : ℝ) := (actual_radial_inverse (w:=w) (L:=l) left right frozen).2
  have preCont : Continuous (fun b : Plane=>completedOutwardRadius σ w b.2 b.1) := by
    unfold completedOutwardRadius OverlapOrbit.radius
    have c : Continuous (fun b : Plane=>base w b.2 b.1) := by unfold base; fun_prop
    exact (ir.comp c).fst.const_mul _
  have value_at {l u : ℝ} (hL : l∈I) {i : ℕ} (hi : i≤N l+1)
      (hu : u∈Icc lo (a l)) (hit : x i u l=0) :
      sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 l=(point T (canonicalDatum ρ) φ w d r h S i (u,l)).2 :=
    same_glued_center_value_at rp hp δp data hL hi hu hit
  have reg (i) (hi : i ≤ j) (u) (hu : u ∈ Icc lo (a L)) :
      ContDiffAt ℝ 2 (q i) (u,L) := regular i hi u hu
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
  have lowmem : lo ∈ Icc lo (a L) := left_mem_Icc.mpr (len L hl).le
  have rightPos : 0 < x j (a L) L := (div_pos_iff_of_pos_right rp).mp arc.cover.2.2
  have ta : t < a L := lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [rightPos,hit])
  let top := fun l => completedOutwardRadius σ w l lo
  have top_eq (l) (hL : l ∈ I) : top l = a l := by
    have a0 := li l (a l)
    rwa [endpoint l hL] at a0
  have ctop : Continuous top := preCont.comp (continuous_const.prodMk continuous_id)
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
    exact (not_lt_of_ge (data.arcs l hL).arc.cover.2.1) (div_pos dx rp)
  refine ⟨g,?_⟩
  by_cases boundary : t = lo
  · obtain ⟨Iphase,hP,mono⟩ := local_order rj pos
    have inP : ∀ᶠ l in 𝓝 L, s l ∈ Iphase := (base_s ▸ cs.tendsto).eventually hP
    have cP : lo ∈ Iphase := boundary ▸ mem_of_mem_nhds hP
    let outer := fun l => completedOutwardRadius σ w l (s l)
    have outer0 : outer L = a L := by dsimp only [outer]; rw [base_s,boundary]; exact top_eq L hl
    have co : ContinuousAt outer L := preCont.continuousAt.comp (cs.prodMk continuousAt_id)
    have high : ∀ᶠ l in 𝓝 L, lo < outer l := continuousAt_const.eventually_lt co
      (outer0 ▸ len L hl)
    have seam := (outer0 ▸ (co.prodMk continuousAt_id).tendsto).eventually (same_completed_seam_germ (T:=T) (d:=d) (i:=j) rp buf plateau agree fixed frozen)
    filter_upwards [self_mem_nhdsWithin,held.filter_mono nhdsWithin_le_nhds,below.filter_mono nhdsWithin_le_nhds,
      early.filter_mono nhdsWithin_le_nhds,mono.filter_mono nhdsWithin_le_nhds,inP.filter_mono nhdsWithin_le_nhds,
      high.filter_mono nhdsWithin_le_nhds,seam.filter_mono nhdsWithin_le_nhds] with l hL hz ha pre order hs ho glue
    have last := lasts hL pre
    by_cases inner : lo ≤ s l
    · exact value_at hL last ⟨inner,(ha.trans_eq (top_eq l hL)).le⟩ hz
    · have sl := lt_of_not_ge inner
      have xpos := (order hs cP sl).trans_eq' hz
      have extra : j+1 ≤ N l+1 := by
        by_contra! fail
        have equal : j = N l+1 := by omega
        change 0 < x j lo l at xpos
        rw [equal] at xpos
        exact (not_lt_of_ge (data.arcs l hL).arc.cover.2.1) (div_pos xpos rp)
      have back := ri l (s l)
      change completedInwardRadius P S w l (outer l) = s l at back
      have bound : outer l ≤ a l := (strict l).le_iff_le.mp (by rw [back,endpoint l hL]; exact sl.le)
      change point T (canonicalDatum ρ) φ w d r h S (j+1) (outer l,l) =
        point T (canonicalDatum ρ) φ w d r h S j (completedInwardRadius P S w l (outer l),l) at glue
      rw [back] at glue
      have xzero : (q (j+1) (outer l,l)).1 = 0 := by
        change radius w (point T (canonicalDatum ρ) φ w d r h S (j+1) (outer l,l)) = 0
        rw [glue]; exact hz
      change sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 l = (point T (canonicalDatum ρ) φ w d r h S j (s l,l)).2
      exact (value_at hL extra ⟨ho.le,bound⟩ xzero).trans (congrArg Prod.snd glue)
  · have above : ∀ᶠ l in 𝓝 L, lo < s l := continuousAt_const.eventually_lt cs
      (base_s ▸ lt_of_le_of_ne ht.1 (Ne.symm boundary))
    filter_upwards [self_mem_nhdsWithin,held.filter_mono nhdsWithin_le_nhds,below.filter_mono nhdsWithin_le_nhds,
      early.filter_mono nhdsWithin_le_nhds,above.filter_mono nhdsWithin_le_nhds] with l hL hz ha pre hs
    exact value_at hL (lasts hL pre) ⟨hs.le,(ha.trans_eq (top_eq l hL)).le⟩ hz

/-- The actual selected center section, on the original closed
detuning interval, is C² within including its two faces.
The witnesses are local original fixed-target charts. -/
theorem same_completed_center_contDiffOn {Uc : Uniform} {m : ℝ}
    (rp : 0<r) (hp : 0<h) (δp : 0<U.δ)
    (buf : CompletionBuffer Uc w m)
    (data : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2)
    (ir : Continuous σ)
    (strict : ∀ l, StrictMono (completedInwardRadius P S w l))
    (agree : ∀ z∈buf.core, P (z,S z)=originalMap T (canonicalDatum ρ) φ w d (r^2) h (z,S z))
    (fixed : ∀ z,(P (z,S z)).2=S (P (z,S z)).1)
    (plateau : ∀ L∈Icc U.Llo U.Lhi, base w L (a L)∈buf.core)
    (regular : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) :
    let y := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
    ContDiffOn ℝ 2 y (Icc U.Llo U.Lhi) ∧
    ∀ L∈Icc U.Llo U.Lhi,
      ∃ t∈Icc (3*U.δ/4) (a L),
        (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
        ∃ g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L),
          y=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun l=>g.height (0,l) := by
  let y := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
  have sectionLocal (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      ∃ t∈Icc (3*U.δ/4) (a L),
        (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
        ∃ g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L),
          y=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun l=>g.height (0,l) := by
    obtain ⟨t,⟨ht,zero⟩,_⟩ := (data.arcs L hl).arc.phase
    obtain ⟨g,near⟩ := same_completed_center_readout_germ rp hp δp hl buf data left right frozen ir strict
      agree fixed (plateau L hl) (regular L hl) ht zero
    exact ⟨t,ht,zero,g,near⟩
  refine ⟨?_,sectionLocal⟩
  intro L hl
  obtain ⟨t,ht,zero,g,near⟩ := sectionLocal L hl
  have atZero : target (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L)=(0,L) := by
    refine Prod.ext ?_ rfl
    change outward w*(arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0
    rw [zero,mul_zero]
  have r := g.height_smooth (regular L hl _ le_rfl t ht)
  rw [atZero] at r
  have q : ContDiffAt ℝ 2 (fun l : ℝ=>g.height (0,l)) L :=
    r.comp L (by fun_prop)
  exact q.contDiffWithinAt.congr_of_eventuallyEq near (near.eq_of_nhdsWithin hl)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

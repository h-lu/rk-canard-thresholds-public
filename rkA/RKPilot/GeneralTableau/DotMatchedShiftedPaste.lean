module
public import RKPilot.GeneralTableau.DotMatchedShiftedGerm
public import RKPilot.GeneralTableau.AdmissionBridgeSelection

/-! Read the scaled jets back on the original closed rectangles via the
shifted seam and the physical target chart of AdmissionBridgeGlued. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning AdmissionJets ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h C K B σ E Kₑ D P : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

structure ShiftedPaste (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h B σ E Kₑ K C D : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane)
    (a : ℝ → ℝ) (N : ℝ → ℕ) (y : ℝ → ℝ) : Prop
    extends ShiftedSection T J φ U w d r h K C S e a N y where
  incoming : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e
  core : CoreStep T J φ U w d r h S e
  targets : ShiftedTargets T J φ U w d r h D S a N

theorem ShiftedPaste.paste_local (g : ShiftedPaste T J φ U w d r h B σ E Kₑ K C D S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B)
    (sp : 0 < σ) :
    ∀ q∈(collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi, ∃ f : Plane→ℝ,
      let p := (outward w*q.1/r,q.2)
      ContDiffAt ℝ 7 f p ∧ (∀ k≤7, ‖iteratedFDeriv ℝ k f p‖≤max B D) ∧
        (fun b : Plane => gluedHeight T J φ U w d r h S a N (outward w*b.1,b.2)) =ᶠ[
          𝓝[(collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi] q]
          fun b => φ b.1+r^2*f (outward w*b.1/r,b.2) := by
  let I := (collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi
  let O := Icc 0 (2*U.δ) ×ˢ Icc U.Llo U.Lhi
  let sign := fun b : Plane => (outward w*b.1,b.2)
  have reflect (x : ℝ) : outward w*(outward w*x)=x := by cases w <;> simp [outward]
  have maps : MapsTo sign I O := by
    intro b hb
    refine ⟨?_,hb.2⟩
    have hx := hb.1
    cases w <;> rcases hx with hc|hc <;>
      simp only [sign,collar,bridge,outward,mem_Icc,neg_one_mul,one_mul] at hc ⊢ <;>
      constructor <;> linarith only [hc.1,hc.2,valid.1]
  have cont : Continuous sign := by dsimp [sign]; fun_prop
  intro q hq
  let b := sign q
  have hb := maps hq
  by_cases inner : b.1<3*U.δ/4
  · have near : Tendsto sign (𝓝[I] q) (𝓝[Icc 0 U.δ ×ˢ Icc U.Llo U.Lhi] b) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      have cs : ContinuousAt (fun v : Plane => outward w*v.1) q := by fun_prop
      have limit : b.1<U.δ := by linarith only [inner,valid.1]
      filter_upwards [self_mem_nhdsWithin,(cs.eventually_lt continuousAt_const limit).filter_mono nhdsWithin_le_nhds]
        with v hv hx
      have mem := maps hv
      exact ⟨⟨mem.1.1,hx.le⟩,mem.2⟩
    obtain ⟨i,hi,t,ht,hit⟩ := g.toShiftedSection.closed_target_cover rp hb.2
      ⟨hb.1.1,inner.le.trans (g.family.length_pos b.2 hb.2).le⟩
    obtain ⟨c,_,smooth,bound⟩ := g.targets.jets b.2 hb.2 t ht i hi
    have eq : target (scaledPhase T J φ w d r h S i) (t,b.2)=(outward w*q.1/r,q.2) :=
      Prod.ext (congrArg (fun x : ℝ => x/r) hit) rfl
    obtain ⟨k,physical⟩ := physical_target_chart rp c
    have loc : target (phaseImage T J φ w d r h S i) (t,b.2)=b := Prod.ext hit rfl
    have glued := g.toShiftedSection.glued_germ g.incoming g.core valid rp sp hb.2 (g.targets.regular _ hb.2)
      hi ht (hit.trans_lt inner) k
    dsimp only at glued
    rw [loc] at glued physical
    have eqG := near.eventually (glued.trans (physical.filter_mono nhdsWithin_le_nhds))
    rw [eq] at smooth bound
    refine ⟨c.height,smooth,fun j hj => (bound j (by omega)).trans (le_max_right ..),?_⟩
    filter_upwards [eqG] with p hp
    change gluedHeight T J φ U w d r h S a N (outward w*p.1,p.2)=
      φ (outward w*(outward w*p.1))+r^2*c.height (outward w*p.1/r,p.2) at hp
    rw [reflect] at hp
    exact hp
  · let V : Plane→L[ℝ] Plane :=
      ((outward w*r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    let f := S ∘ V
    have Vn : ‖V‖≤1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      apply norm_prod_le_iff.mpr
      refine ⟨?_,norm_snd_le v⟩
      change |outward w*r*v.1|≤_
      rw [abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,abs_of_pos rp]
      exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans (norm_fst_le v)
    let p := (outward w*q.1/r,q.2)
    have sm : ContDiffAt ℝ 7 f p := g.incoming.numeric.joint.1.contDiffAt.comp _ V.contDiff.contDiffAt
    refine ⟨f,sm,?_,?_⟩
    · intro k hk
      have b := affine_jet_norm (g := S) (L := V) (c := 0) (x := p) (k := k)
        (by rw [zero_add]; exact g.incoming.numeric.joint.1.contDiffAt.of_le (by exact_mod_cast (show k≤7 by omega))) B0
        (by rw [zero_add]; exact g.incoming.numeric.joint.2 _ k (by omega)) Vn
      have eq : (fun z => S (0+V z))=f := by funext z; rw [zero_add]; rfl
      rw [eq,one_pow,mul_one] at b
      exact b.trans (le_max_left ..)
    · have cut : U.δ/2<b.1 := by linarith only [not_lt.mp inner,valid.1]
      have cs : ContinuousAt (fun v : Plane => outward w*v.1) q := by fun_prop
      filter_upwards [(continuousAt_const.eventually_lt cs cut).filter_mono nhdsWithin_le_nhds] with v hv
      change U.δ/2<outward w*v.1 at hv
      simp only [gluedHeight,ite_eq_right (not_lt_of_ge hv.le),collarHeight,reflect,base]
      congr 2
      change S (v.1,v.2)=S (V (outward w*v.1/r,v.2))
      apply congrArg S
      apply Prod.ext
      · change v.1=outward w*r*(outward w*v.1/r)
        rw [mul_assoc,mul_div_cancel₀ _ rp.ne',reflect]
      · rfl

theorem ShiftedPaste.glued_local (g : ShiftedPaste T J φ U w d r h B σ E Kₑ K C D S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B)
    (sp : 0 < σ) :
    ∀ q∈bridge U.δ w ×ˢ Icc U.Llo U.Lhi, ∃ f : Plane→ℝ,
      let p := (outward w*q.1/r,q.2)
      ContDiffAt ℝ 7 f p ∧ (∀ k≤7, ‖iteratedFDeriv ℝ k f p‖≤max B D) ∧
        (fun b : Plane => gluedHeight T J φ U w d r h S a N (outward w*b.1,b.2)) =ᶠ[
          𝓝[bridge U.δ w ×ˢ Icc U.Llo U.Lhi] q]
          fun b => φ b.1+r^2*f (outward w*b.1/r,b.2) := by
  intro q hq
  obtain ⟨f,reg,bound,eq⟩ := g.paste_local valid rp r1 B0 sp q ⟨Or.inr hq.1,hq.2⟩
  exact ⟨f,reg,bound,eq.filter_mono (nhdsWithin_mono q (fun p hp => ⟨Or.inr hp.1,hp.2⟩))⟩

theorem ShiftedPaste.glued_mixed (g : ShiftedPaste T J φ U w d r h B σ E Kₑ K C D S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (_D0 : 0≤D) (P0 : 0≤P)
    (sp : 0 < σ)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x) :
    jetBounds (fun x L => gluedHeight T J φ U w d r h S a N (outward w*x,L))
      (bridge U.δ w) (Icc U.Llo U.Lhi) 4 2 (fun i => (P+max B D)/r^(i-2)) := by
  apply physical_mixed_from_local w rp r1 (B0.trans (le_max_left B D)) P0
  · cases w <;> simp only [bridge] <;> apply uniqueDiffOn_Icc <;> linarith only [valid.1]
  · exact uniqueDiffOn_Icc valid.2.1
  · intro x hx
    have absx : |x|<3*U.δ := by
      cases w <;> simp only [bridge,mem_Icc] at hx <;>
        exact abs_lt.mpr ⟨by linarith only [hx.1,valid.1],by linarith only [hx.2,valid.1]⟩
    exact ⟨(curve x absx).regular,fun k hk => (curve x absx).bound k (by omega)⟩
  · intro q hq
    obtain ⟨f,fr,fb,eq⟩ := g.glued_local valid rp r1 B0 sp q hq
    exact ⟨f,fr.of_le (by decide),fun k hk => fb k (by omega),eq⟩

theorem ShiftedPaste.glued_room (g : ShiftedPaste T J φ U w d r h B σ E Kₑ K C D S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (dp : 0<d)
    (sp : 0 < σ) (margin : r^2*max B D≤d/24)
    (criticalRoom : ∀ x, |x|≤2*U.δ → ‖(x,φ x)‖≤d/3) :
    ∀ x∈bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
      ‖(x,gluedHeight T J φ U w d r h S a N (outward w*x,L))‖≤3*d/8 := by
  intro x hx L hl
  let b : Plane := (x,L)
  have hb : b∈bridge U.δ w ×ˢ Icc U.Llo U.Lhi := ⟨hx,hl⟩
  obtain ⟨f,reg,bound,eq⟩ := g.glued_local valid rp r1 B0 sp b hb
  have law := eq.eq_of_nhdsWithin hb
  have v := bound 0 (by decide)
  rw [norm_iteratedFDeriv_zero] at v
  change gluedHeight T J φ U w d r h S a N (outward w*x,L)=φ x+r^2*f (outward w*x/r,L) at law
  rw [law,show (x,φ x+r^2*f (outward w*x/r,L))=(x,φ x)+(0,r^2*f (outward w*x/r,L)) by
    ext <;> simp]
  have c := criticalRoom x ((bridge_coordinate_bound valid w hx).trans (by linarith only [valid.1]))
  have n : ‖((0:ℝ),r^2*f (outward w*x/r,L))‖≤d/24 := by
    rw [Prod.norm_def,norm_zero,max_le_iff]
    refine ⟨by positivity,?_⟩
    rw [norm_mul,Real.norm_eq_abs (r^2),abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left v (sq_nonneg r)).trans margin
  exact (norm_add_le ..).trans ((add_le_add c n).trans (by linarith))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

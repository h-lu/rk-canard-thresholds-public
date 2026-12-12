module
public import RKPilot.GeneralTableau.AdmissionBridgeActualTransport
public import RKPilot.GeneralTableau.AdmissionBridgeMixed
import all RKPilot.GeneralTableau.BridgeTransportArc

/-! Read the high-order actual target charts on the full closed bridge,
using the existing overlap and phase seam identities. This is the
literal graph of the retained RK arcs, including its central section. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B D P : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

/-- The inverse chart for the physical image is the very same scaled
target chart, evaluated at the scaled target. No new phase selection
or derivative bound is needed for the change of coordinates. -/
theorem physical_target_chart (rp : 0<r) {i : ℕ} {b : Plane}
    (c : TargetChart (scaledPhase T J φ w d r h S i) b) :
    ∃ k : TargetChart (phaseImage T J φ w d r h S i) b,
      k.height =ᶠ[𝓝 (target (phaseImage T J φ w d r h S i) b)]
        fun u => φ (outward w*u.1)+r^2*c.height (u.1/r,u.2) := by
  let f := phaseImage T J φ w d r h S i
  let g := scaledPhase T J φ w d r h S i
  let scale := fun p : Plane => (p.1/r,p.2)
  have eq (u : Plane) : scale (target f u)=target g u := rfl
  have reg : ContDiff ℝ 2 scale := by dsimp [scale]; fun_prop
  have tend : Tendsto scale (𝓝 (target f b)) (𝓝 (target g b)) :=
    (eq b) ▸ reg.continuous.continuousAt.tendsto
  let k : TargetChart f b := {
    phase := c.phase ∘ scale
    atTarget := by change c.phase (scale (target f b))=_; rw [eq]; exact c.atTarget
    smooth := ((eq b).symm ▸ c.smooth : ContDiffAt ℝ 2 c.phase (scale (target f b))).comp _ reg.contDiffAt
    right := by
      filter_upwards [tend.eventually c.right] with u hu
      change (f (c.phase (scale u),u.2)).1/r=u.1/r at hu
      exact (div_left_inj₀ rp.ne').mp hu
    left := by
      filter_upwards [c.left] with u hu
      change c.phase (scale (target f u))=u.1
      rw [eq]; exact hu }
  refine ⟨k,?_⟩
  filter_upwards [k.right] with u hu
  let p := point T J φ w d r h S i (k.phase u,u.2)
  have same : radius w p=u.1 := hu
  have xp : p.1=outward w*u.1 := by rw [← same,signed_distance]
  change p.2=φ (outward w*u.1)+r^2*((p.2-φ p.1)/r^2)
  rw [← xp]
  field_simp [rp.ne']
  ring

theorem HighBridgeSeed.read_target (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    {L : ℝ} (hl : L∈Icc U.Llo U.Lhi) {u : ℝ} (hu : u∈Icc 0 (a L)) :
    ∃ i≤N L+1, ∃ t∈Icc (3*U.δ/4) (a L), (phaseImage T J φ w d r h S i (t,L)).1=u := by
  have launch (v : ℝ) (hv : v∈Icc (3*U.δ/4) (a L)) : ContDiffAt ℝ 2 φ (outward w*v) := by
    apply (curve _ ?_).regular.of_le (by simp)
    rw [abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,
      abs_of_nonneg (by linarith only [hv.1,valid.1])]
    linarith only [hv.2,(g.launch L hl).2,valid.1]
  have reg : ∀ i≤N L+1, ∀ v∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (v,L) :=
    fun i hi v hv => image_regular (g.stage L hl).self_of_nhds g.collarChoice (launch v hv) (g.family.arc L hl) hi hv
  obtain ⟨i,hi,t,ht,hit⟩ := inner_target_cover (g.family.arc L hl) (g.launch L hl).1.le reg (u/r)
    ⟨div_nonneg hu.1 rp.le,div_le_div_of_nonneg_right hu.2 rp.le⟩
  exact ⟨i,hi,t,ht,(div_left_inj₀ rp.ne').mp hit⟩

/-- Every physical target, including the faces x=0, L=Llo,Lhi and the
collar cutoff, is locally the same physical graph reconstructed from
a uniformly bounded scaled height. -/
theorem HighBridgeSeed.paste_local (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B)
    (small : U.driftHi*h*r^2<U.δ/8)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (jets : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
      let q := scaledPhase T J φ w d r h S i
      ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
        ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D) :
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
    obtain ⟨i,hi,t,ht,hit⟩ := g.read_target valid rp curve hb.2
      ⟨hb.1.1,inner.le.trans (g.family.length_pos b.2 hb.2).le⟩
    obtain ⟨c,_,smooth,bound⟩ := jets b.2 hb.2 t ht i hi
    have eq : target (scaledPhase T J φ w d r h S i) (t,b.2)=(outward w*q.1/r,q.2) :=
      Prod.ext (congrArg (fun x : ℝ => x/r) hit) rfl
    obtain ⟨k,physical⟩ := physical_target_chart rp c
    have loc : target (phaseImage T J φ w d r h S i) (t,b.2)=b := Prod.ext hit rfl
    have launch (v : ℝ) (hv : v∈Icc (3*U.δ/4) (a b.2)) : ContDiffAt ℝ 2 φ (outward w*v) := by
      apply (curve _ ?_).regular.of_le (by simp)
      rw [abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,
        abs_of_nonneg (by linarith only [hv.1,valid.1])]
      linarith only [hv.2,(g.launch b.2 hb.2).2,valid.1]
    have glued := g.family.glued_germ g.collarChoice valid rp small hb.2 (g.stage b.2 hb.2) launch hi ht
      (hit.symm ▸ inner) k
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
    have sm : ContDiffAt ℝ 7 f p := g.joint.1.contDiffAt.comp _ V.contDiff.contDiffAt
    refine ⟨f,sm,?_,?_⟩
    · intro k hk
      have b := affine_jet_norm (g := S) (L := V) (c := 0) (x := p) (k := k)
        (by rw [zero_add]; exact g.joint.1.contDiffAt.of_le (by exact_mod_cast (show k≤7 by omega))) B0
        (by rw [zero_add]; exact g.joint.2 _ k (by omega)) Vn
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

theorem HighBridgeSeed.glued_local (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B)
    (small : U.driftHi*h*r^2<U.δ/8)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (jets : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
      let q := scaledPhase T J φ w d r h S i
      ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
        ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D) :
    ∀ q∈bridge U.δ w ×ˢ Icc U.Llo U.Lhi, ∃ f : Plane→ℝ,
      let p := (outward w*q.1/r,q.2)
      ContDiffAt ℝ 7 f p ∧ (∀ k≤7, ‖iteratedFDeriv ℝ k f p‖≤max B D) ∧
        (fun b : Plane => gluedHeight T J φ U w d r h S a N (outward w*b.1,b.2)) =ᶠ[
          𝓝[bridge U.δ w ×ˢ Icc U.Llo U.Lhi] q]
          fun b => φ b.1+r^2*f (outward w*b.1/r,b.2) := by
  intro q hq
  obtain ⟨f,reg,bound,eq⟩ := g.paste_local valid rp r1 B0 small curve jets q ⟨Or.inr hq.1,hq.2⟩
  exact ⟨f,reg,bound,eq.filter_mono (nhdsWithin_mono q (fun p hp => ⟨Or.inr hp.1,hp.2⟩))⟩

theorem HighBridgeSeed.glued_mixed (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (_D0 : 0≤D) (P0 : 0≤P)
    (small : U.driftHi*h*r^2<U.δ/8)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (jets : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
      let q := scaledPhase T J φ w d r h S i
      ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
        ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D) :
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
    obtain ⟨f,fr,fb,eq⟩ := g.glued_local valid rp r1 B0 small curve jets q hq
    exact ⟨f,fr.of_le (by decide),fun k hk => fb k (by omega),eq⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

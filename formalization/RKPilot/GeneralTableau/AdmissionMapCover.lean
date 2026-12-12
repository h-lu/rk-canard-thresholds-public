module
public import RKPilot.GeneralTableau.AdmissionMapRate
import all RKPilot.GeneralTableau.BridgeGlueOrder
import all RKPilot.GeneralTableau.BridgeDetuningStages
import all RKPilot.GeneralTableau.ActualInnerTube

/-! Closed target coverage and graph secants for the same phase stack.
Only the actual selected critical curve and the frozen admitted graph
jets are used; no additional choice of an inner graph is made. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings
open scoped ContDiff Topology
noncomputable section

theorem collar_radius_iff (w : Wing) {δ x : ℝ} :
    x∈collar δ w ↔ outward w*x∈Icc (δ/2) (2*δ) := by
  cases w <;> simp only [collar,outward,mem_Icc,neg_one_mul,one_mul]
  · constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem bridge_radius_iff (w : Wing) {δ x : ℝ} :
    x∈bridge δ w ↔ outward w*x∈Icc 0 δ := by
  cases w <;> simp only [bridge,outward,mem_Icc,neg_one_mul,one_mul]
  · constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem reflect_radius (w : Wing) (x : ℝ) : outward w*(outward w*x)=x := by
  cases w <;> simp [outward]

theorem radius_sub_sign (w : Wing) (p q : Plane) :
    radius w p-radius w q=w.sign*(q.1-p.1) := by
  cases w <;> simp [OverlapOrbit.radius,outward,Wing.sign]; ring

theorem radius_dist (w : Wing) (p q : Plane) : |radius w p-radius w q|=|p.1-q.1| := by
  rw [OverlapOrbit.radius,OverlapOrbit.radius,← mul_sub,abs_mul,
    show |outward w|=1 by cases w <;> norm_num [outward],one_mul]

theorem radius_increment_dist (w : Wing) (p q u v : Plane) :
    |(radius w p-radius w q)-(radius w u-radius w v)| ≤ ‖(q-p)-(v-u)‖ := by
  rw [radius_sub_sign,radius_sub_sign,← mul_sub,abs_mul,
    show |w.sign|=1 by cases w <;> norm_num [Wing.sign],one_mul]
  exact norm_fst_le ((q-p)-(v-u))

/-- The frozen spatial jet bound controls every chord in a bridge
slice, including its closed faces. -/
theorem admitted_bridge_graph_secant {U : Uniform} {φ : ℝ→ℝ} {r cap : ℝ}
    {Z : Selection} (ad : admittedGraphs U φ r Z 4 cap) (cap1 : 1≤cap)
    (w : Wing) {L x y : ℝ} (hl : L∈Icc U.Llo U.Lhi)
    (hx : x∈bridge U.δ w) (hy : y∈bridge U.δ w) :
    ‖((x,Z.paste U.δ w x L):Plane)-(y,Z.paste U.δ w y L)‖≤cap*|x-y| := by
  let I := bridge U.δ w
  let g := Z.u w
  have h0 := (ad w).2.2.2 0 (by decide) 0 (by decide)
  have h1 := (ad w).2.2.2 1 (by decide) 0 (by decide)
  have diff : DifferentiableOn ℝ (g · L) I :=
    fun z hz => (h0.2 z hz L hl).2.1 (by decide)
  have derivB (z : ℝ) (hz : z∈I) : ‖derivWithin (g · L) I z‖≤cap := by
    simpa [mixed,dx,g,I] using (h1.2 z hz L hl).1
  have conv : Convex ℝ I := by cases w <;> exact convex_Icc ..
  have chord := conv.norm_image_sub_le_of_norm_derivWithin_le diff derivB hy hx
  rw [paste_on_bridge ad w hx hl,paste_on_bridge ad w hy hl]
  exact norm_prod_le_iff.mpr ⟨le_mul_of_one_le_left (abs_nonneg _) cap1,chord⟩

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

theorem HighBridgeSeed.edge_mesh (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (rp : 0<r) {L : ℝ} (hl : L∈Icc U.Llo U.Lhi) {i : ℕ} (hi : i≤N L)
    {t : ℝ} (ht : t∈Icc (3*U.δ/4) (a L)) :
    radius w (point T J φ w d r h S i (t,L))-radius w (point T J φ w d r h S (i+1) (t,L))
      ∈Icc (h*r^2/8) (3*(h*r^2)) := by
  obtain ⟨m,hm,ret⟩ := g.retained L hl t ht
  have b := (ret.edge i (hi.trans hm)).2
  change radius w (point T J φ w d r h S i (t,L))/r-
    radius w (point T J φ w d r h S (i+1) (t,L))/r∈_ at b
  rw [← sub_div] at b
  exact ⟨by nlinarith only [(le_div_iff₀ rp).mp b.1],
    by nlinarith only [(div_le_iff₀ rp).mp b.2]⟩

/-- Continuity of each closed launch interval in the actual physical
phase stack, derived from the original critical curve and the
continued-stage germs of the very same retained edges. -/
theorem HighBridgeSeed.phase_continuous
    (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (crit : critical J U φ)
    {L : ℝ} (hl : L∈Icc U.Llo U.Lhi) :
    ∀ i≤N L+1, ContinuousOn (fun t => point T J φ w d r h S i (t,L))
      (Icc (3*U.δ/4) (a L)) := by
  let I := Icc (3*U.δ/4) (a L)
  let p := fun (i : ℕ) (t : ℝ) => point T J φ w d r h S i (t,L)
  have sign : Continuous (fun t : ℝ => outward w*t) := by fun_prop
  have domain : MapsTo (fun t : ℝ => outward w*t) I (Icc (-2*U.δ) (2*U.δ)) := by
    intro t ht
    have low : 0≤t := by linarith only [ht.1,valid.1]
    have high := ht.2.trans (g.launch L hl).2
    cases w <;> simp only [outward,mem_Icc,neg_one_mul,one_mul] <;>
      constructor <;> linarith only [low,high,valid.1]
  intro i
  induction i with
  | zero =>
    intro _
    change ContinuousOn (fun t : ℝ => (outward w*t,φ (outward w*t)+r^2*S (outward w*t,L))) I
    exact sign.continuousOn.prodMk
      ((crit.2.1.comp sign.continuousOn domain).add
        (continuousOn_const.mul (g.joint.1.continuous.comp (sign.prodMk continuous_const)).continuousOn))
  | succ i ih =>
    intro hi t ht
    have edge := ((g.family.arc L hl).edge i (by omega) t ht _).mpr rfl
    have reg := ((g.stage L hl).self_of_nhds _ _ edge).2.continuousAt
    have prev := (ih (by omega) t ht).prodMk (continuousWithinAt_const (b := L))
    have eq : p (i+1)=fun s => physicalStep T J w d (r^2) h (p i s,L) := by
      funext s
      exact point_succ i (s,L)
    change ContinuousWithinAt (p (i+1)) I t
    rw [eq]
    exact reg.comp_continuousWithinAt (f := fun s : ℝ => (p i s,L)) prev

/-- Actual coverage through the terminal crossing, in physical
outward coordinates. Unlike a strict-interior zero-step argument,
this includes the exact section and every shared endpoint. -/
theorem HighBridgeSeed.closed_target_cover
    (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (crit : critical J U φ) (rp : 0<r)
    {L u : ℝ} (hl : L∈Icc U.Llo U.Lhi) (hu : u∈Icc 0 (a L)) :
    ∃ i≤N L+1, ∃ t∈Icc (3*U.δ/4) (a L),
      radius w (point T J φ w d r h S i (t,L))=u := by
  let lo := 3*U.δ/4
  let p := fun (i : ℕ) (t : ℝ) => point T J φ w d r h S i (t,L)
  let x := fun i t => radius w (p i t)
  let arc := g.family.arc L hl
  have cont (i : ℕ) (hi : i≤N L+1) : ContinuousOn (x i) (Icc lo (a L)) :=
    continuousOn_const.mul (g.phase_continuous valid crit hl i hi).fst
  have la : lo≤a L := (g.family.length_pos L hl).le
  have cover (j : ℕ) (hj : j≤N L+1) : ∀ v∈Icc (x j lo) (a L),
      ∃ i≤j, ∃ t∈Icc lo (a L), x i t=v := by
    induction j with
    | zero =>
      intro v hv
      have top : x 0 (a L)=a L := radius_base w L (a L)
      exact ⟨0,le_rfl,intermediate_value_Icc la (cont 0 hj) ⟨hv.1,by rw [top]; exact hv.2⟩⟩
    | succ j ih =>
      intro v hv
      by_cases upper : x j lo≤v
      · obtain ⟨i,hi,t,ht,eq⟩ := ih (by omega) v ⟨upper,hv.2⟩
        exact ⟨i,by omega,t,ht,eq⟩
      · have seam : x (j+1) (a L)=x j lo := congrArg (radius w) (arc.seam j (by omega))
        exact ⟨j+1,le_rfl,intermediate_value_Icc la (cont (j+1) hj) ⟨hv.1,by rw [seam]; exact le_of_not_ge upper⟩⟩
  have crossing := arc.cover.2.1
  change x (N L+1) lo/r≤0 at crossing
  have floor : x (N L+1) lo≤0 := by simpa using (div_le_iff₀ rp).mp crossing
  exact cover (N L+1) le_rfl u ⟨floor.trans hu.1,hu.2⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

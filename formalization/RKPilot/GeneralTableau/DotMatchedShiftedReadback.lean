module
public import RKPilot.GeneralTableau.DotMatchedShiftedRetention
public import RKPilot.GeneralTableau.BridgeGlueInterface
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Read the original pasted height from the shifted arcs. The value
argument of BridgeGlueOrder uses the proved overlap on the open band.
Coverage follows from phase distortion and the final closed image. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open BridgeDetuning ActualDetuningReadback AdmissionJets
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {d r h C K σ B E Kₑ : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
  {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}

/-- Every retained point whose target still lies on the physical collar is
the actual collar point, not another graph with the same tangent jet. -/
theorem ShiftedSection.overlap_point (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (c : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e) (rp : 0 < r) (sp : 0 < σ)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (cap : a L ≤ U.δ)
    {t : ℝ} (ht : t ∈ Icc (3*U.δ/4) (a L)) {i : ℕ} (hi : i ≤ N L+1)
    (outer : U.δ/2 ≤ (phaseImage T J φ w d r h S i (t,L)).1) :
    let p := point T J φ w d r h S i (t,L)
    p = collarGraphPoint φ (r^2) S (p.1,L) := by
  let p := fun i => point T J φ w d r h S i (t,L)
  let u := fun j => OverlapOrbit.radius w (p j)
  have st := f.family.stack rp hl
  have start : u 0 = t := radius_base w L t
  have band (j) (hj : j ≤ i) : u j ∈ Icc (U.δ/2) U.δ := by
    refine ⟨outer.trans (st.earlier hj hi ht),?_⟩
    have prev := st.earlier (i := 0) (j := j) (by omega) (hj.trans hi) ht
    change u j ≤ u 0 at prev
    exact (prev.trans_eq start).trans (ht.2.trans cap)
  have step (j) (hj : j < i) (ih : p j = collarGraphPoint φ (r^2) S ((p j).1,L)) :
      p (j+1) = collarGraphPoint φ (r^2) S ((p (j+1)).1,L) := by
    let z := ((p j).1,L)
    have same : base w L (u j) = z := by
      ext <;> cases w <;> simp [u,z,base,OverlapOrbit.radius,outward]
    have within : u j ∈ Icc (U.δ/2-σ) U.δ :=
      ⟨by linarith only [(band j hj.le).1,sp],(band j hj.le).2⟩
    have law := ((c.overlap L hl).exact_step _ within).2.2
    rw [same] at law
    have hit := ((f.family.arc L hl).edge j (by omega) t ht _).mpr rfl
    change branch (oriented T w) _ _ _ _ (p j) (p (j+1)) at hit
    rw [ih] at hit
    have dest := (law.2.1 _).mp hit
    have hx := congrArg (fun v : Plane => v.1) dest
    have px : ((p (j+1)).1,L) = e z := Prod.ext hx law.1.symm
    exact dest.trans (congrArg (collarGraphPoint φ (r^2) S) px.symm)
  have all (j : ℕ) (hj : j ≤ i) : p j = collarGraphPoint φ (r^2) S ((p j).1,L) := by
    induction j with
    | zero => exact rfl
    | succ j ih => exact step j (by omega) (ih (by omega))
  exact all i le_rfl

theorem ShiftedSection.glued_eq (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (c : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e) (valid : U.valid) (rp : 0 < r)
    (sp : 0 < σ) {b : Plane} (hl : b.2 ∈ Icc U.Llo U.Lhi) {v : ℝ}
    (read : ArcReading T J φ U w d r h S a N b v) :
    gluedHeight T J φ U w d r h S a N b = v := by
  unfold gluedHeight
  split_ifs with hcut
  · exact f.family.retained_eq rp hl read
  · obtain ⟨i,hi,t,ht,hit⟩ := read
    have x := congrArg Prod.fst hit
    have z := (congrArg Prod.snd hit).symm
    change OverlapOrbit.radius w (point T J φ w d r h S i (t,b.2)) = b.1 at x
    have eq := f.overlap_point c rp sp hl ((f.launch _ hl).2.trans (by linarith [valid.1]))
      ht hi (by rw [show (phaseImage T J φ w d r h S i (t,b.2)).1 = b.1 from x]; exact le_of_not_gt hcut)
    change v = (phaseImage T J φ w d r h S i (t,b.2)).2 at z
    rw [z]
    change collarHeight φ w r S b = (phaseImage T J φ w d r h S i (t,b.2)).2
    have xb : (point T J φ w d r h S i (t,b.2)).1 = outward w*b.1 := by
      rw [← x]
      cases w <;> simp [OverlapOrbit.radius,outward]
    have ordinate := congrArg Prod.snd eq
    change (point T J φ w d r h S i (t,b.2)).2 =
      φ (point T J φ w d r h S i (t,b.2)).1+r^2*S ((point T J φ w d r h S i (t,b.2)).1,b.2) at ordinate
    rw [xb] at ordinate
    exact ordinate.symm

theorem ShiftedSection.glued_on_image (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (c : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e) (valid : U.valid) (rp : 0 < r)
    (sp : 0 < σ) {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi)
    {i : ℕ} (hi : i ≤ N L+1) (ht : t ∈ Icc (3*U.δ/4) (a L)) :
    let q := phaseImage T J φ w d r h S i
    gluedHeight T J φ U w d r h S a N (target q (t,L)) = (q (t,L)).2 := by
  exact f.glued_eq c valid rp sp hl ⟨i,hi,t,ht,rfl⟩

theorem ShiftedSection.glued_point (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (c : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e) (valid : U.valid) (rp : 0 < r)
    (sp : 0 < σ) {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi)
    {i : ℕ} (hi : i ≤ N L+1) (ht : t ∈ Icc (3*U.δ/4) (a L)) :
    let p := point T J φ w d r h S i (t,L)
    p = (outward w*OverlapOrbit.radius w p,gluedHeight T J φ U w d r h S a N (OverlapOrbit.radius w p,L)) :=
  Prod.ext (signed_distance w _).symm (f.glued_on_image c valid rp sp hl hi ht).symm

theorem ShiftedSection.glued_section (f : ShiftedSection T J φ U w d r h K C S e a N y)
    (c : ShiftedLaunch J T U φ w d r h B σ E Kₑ K C S e) (valid : U.valid) (rp : 0 < r)
    (sp : 0 < σ) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    gluedHeight T J φ U w d r h S a N (0,L) = y L := by
  obtain ⟨i,hi,t,ht,hit⟩ := f.family.value L hl
  apply f.glued_eq c valid rp sp hl
  refine ⟨i,hi,t,ht,?_⟩
  change (OverlapOrbit.radius w (point T J φ w d r h S i (t,L)), (point T J φ w d r h S i (t,L)).2) = (0,y L)
  rw [hit]
  simp [OverlapOrbit.radius]

theorem ShiftedSection.closed_target_cover
    (g : ShiftedSection T J φ U w d r h K C S e a N y)
    (rp : 0<r)
    {L u : ℝ} (hl : L∈Icc U.Llo U.Lhi) (hu : u∈Icc 0 (a L)) :
    ∃ i≤N L+1, ∃ t∈Icc (3*U.δ/4) (a L),
      OverlapOrbit.radius w (point T J φ w d r h S i (t,L))=u := by
  let lo := 3*U.δ/4
  let p := fun (i : ℕ) (t : ℝ) => point T J φ w d r h S i (t,L)
  let x := fun i t => OverlapOrbit.radius w (p i t)
  let arc := g.family.arc L hl
  have iv (i : ℕ) (hi : i≤N L+1) (v : ℝ) (hv : v ∈ Icc (x i lo) (x i (a L))) :
      ∃ t∈Icc lo (a L), x i t = v := by
    by_cases before : i ≤ N L
    · have ct : ContinuousOn (x i) (Icc lo (a L)) := by
        intro t ht
        have dp : 0 < deriv (x i) t := (arc.distortion i before t ht).1
        exact (differentiableAt_of_deriv_ne_zero dp.ne').continuousAt.continuousWithinAt
      exact intermediate_value_Icc (g.family.length_pos L hl).le ct hv
    have last : i=N L+1 := by omega
    subst i
    have mem : v/r ∈ (fun u => innerRadius w r (p (N L+1) u)) '' Icc lo (a L) := by
      rw [show (fun u => innerRadius w r (p (N L+1) u)) '' Icc lo (a L) = _ from arc.cover.1]
      exact ⟨div_le_div_of_nonneg_right hv.1 rp.le,div_le_div_of_nonneg_right hv.2 rp.le⟩
    obtain ⟨t,ht,eq⟩ := mem
    exact ⟨t,ht,(div_left_inj₀ rp.ne').mp eq⟩
  have cover (j : ℕ) (hj : j≤N L+1) : ∀ v∈Icc (x j lo) (a L),
      ∃ i≤j, ∃ t∈Icc lo (a L), x i t=v := by
    induction j with
    | zero =>
      intro v hv
      have top : x 0 (a L)=a L := radius_base w L (a L)
      exact ⟨0,le_rfl,iv 0 hj v ⟨hv.1,by rw [top]; exact hv.2⟩⟩
    | succ j ih =>
      intro v hv
      by_cases upper : x j lo≤v
      · obtain ⟨i,hi,t,ht,eq⟩ := ih (by omega) v ⟨upper,hv.2⟩
        exact ⟨i,by omega,t,ht,eq⟩
      · have seam : x (j+1) (a L)=x j lo := congrArg (OverlapOrbit.radius w) (arc.seam j (by omega))
        exact ⟨j+1,le_rfl,iv (j+1) hj v ⟨hv.1,by rw [seam]; exact le_of_not_ge upper⟩⟩
  have crossing := arc.cover.2.1
  change x (N L+1) lo/r≤0 at crossing
  have floor : x (N L+1) lo≤0 := by simpa using (div_le_iff₀ rp).mp crossing
  exact cover (N L+1) le_rfl u ⟨floor.trans hu.1,hu.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

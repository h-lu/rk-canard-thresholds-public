module
public import RKPilot.GeneralTableau.AdmissionBridgeLimitGraphs
import all RKPilot.GeneralTableau.BridgeGlueMesh

/-! Actual one-step laws at the fixed interior targets needed for the
zero-step limit. For an inner target the last crossing image cannot
contain it once h is sufficiently small. This uses the same retained
stack and its endpoint seams. No assumptions about a flow are used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B P : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

theorem outward_mem_paste {δ : ℝ} (δp : 0<δ) (w : Wing) {x : ℝ} :
    x∈collar δ w ∪ bridge δ w ↔ outward w*x∈Icc 0 (2*δ) := by
  rw [paste_interval δ δp]
  cases w <;> simp only [outward,mem_Icc,neg_one_mul,one_mul]
  · constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem HighBridgeSeed.last_radius (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (rp : 0<r) {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) :
    radius w (point T J φ w d r h S (N L+1) (t,L))≤3*(h*r^2) := by
  let lo := 3*U.δ/4
  let f := g.family
  let p := fun i s => point T J φ w d r h S i (s,L)
  let arc := f.arc L hl
  have low : lo∈Icc lo (a L) := ⟨le_rfl,(f.length_pos L hl).le⟩
  have high : a L∈Icc lo (a L) := ⟨(f.length_pos L hl).le,le_rfl⟩
  obtain ⟨m,live,ret⟩ := g.retained L hl lo low
  have b := (ret.edge (N L) live).2.2
  have last := arc.cover.2.1
  change radius w (p (N L+1) lo)/r≤0 at last
  change radius w (p (N L) lo)/r-radius w (p (N L+1) lo)/r≤3*(h*r) at b
  have src : radius w (p (N L) lo)≤3*(h*r^2) := by
    have a : radius w (p (N L) lo)/r≤3*(h*r) := by linarith only [b,last]
    nlinarith only [(div_le_iff₀ rp).mp a]
  have b := (arc.ordered (N L+1) le_rfl).monotoneOn ht high ht.2
  change radius w (p (N L+1) t)/r≤radius w (p (N L+1) (a L))/r at b
  have eq : p (N L+1) (a L)=p (N L) lo := arc.seam (N L) le_rfl
  rw [eq] at b
  exact ((div_le_div_iff_of_pos_right rp).mp b).trans src

/-- The real inward branch at a fixed inner target whose distance
from the section exceeds the maximum last-cell width. -/
theorem HighBridgeSeed.inner_step (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (small : U.driftHi*h*r^2<U.δ/8)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    {x L : ℝ} (hl : L∈Icc U.Llo U.Lhi)
    (inner : outward w*x<3*U.δ/4) (far : 3*(h*r^2)<outward w*x) :
    let f := fun z => gluedHeight T J φ U w d r h S a N (outward w*z,L)
    ∃ v∈collar U.δ w ∪ bridge U.δ w,
      branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h (x,f x) (v,f v) ∧
      w.sign*(v-x)∈Icc (h*r^2/8) (3*(h*r^2)) := by
  let f := fun z => gluedHeight T J φ U w d r h S a N (outward w*z,L)
  have up : 0<outward w*x := (by positivity : 0<3*(h*r^2)).trans far
  obtain ⟨i,hi,t,ht,hit⟩ := g.read_target valid rp curve hl
    ⟨up.le,inner.le.trans (g.family.length_pos L hl).le⟩
  let p := fun j => point T J φ w d r h S j (t,L)
  change radius w (p i)=outward w*x at hit
  have il : i≤N L := by
    by_contra! fail
    have eq : i=N L+1 := by omega
    rw [eq] at hit
    have cap := g.last_radius rp hl ht
    change radius w (p (N L+1))≤3*(h*r^2) at cap
    rw [hit] at cap
    exact (not_lt_of_ge cap) far
  obtain ⟨m,live,keep⟩ := g.retained L hl t ht
  have mesh := (keep.edge i (il.trans live)).2
  change radius w (p i)/r-radius w (p (i+1))/r ∈ _ at mesh
  rw [← sub_div] at mesh
  have drop : radius w (p i)-radius w (p (i+1))∈Icc (h*r^2/8) (3*(h*r^2)) :=
    ⟨by nlinarith only [(le_div_iff₀ rp).mp mesh.1],by nlinarith only [(div_le_iff₀ rp).mp mesh.2]⟩
  have xeq : (p i).1=x := by
    rw [← signed_distance w (p i),hit]
    cases w <;> simp [outward]
  have before : p i=(x,f x) := by
    have law := g.family.glued_point g.collarChoice valid rp small hl hi ht
    change p i=(outward w*radius w (p i),gluedHeight T J φ U w d r h S a N (radius w (p i),L)) at law
    rw [hit] at law
    exact law.trans (Prod.ext (by cases w <;> simp [outward]) rfl)
  have after : p (i+1)=((p (i+1)).1,f (p (i+1)).1) := by
    have law := g.family.glued_point g.collarChoice valid rp small hl (show i+1≤N L+1 by omega) ht
    exact law.trans (Prod.ext (signed_distance w _) rfl)
  have br := ((g.family.arc L hl).edge i il t ht _).mpr rfl
  change branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h (p i) (p (i+1)) at br
  refine ⟨(p (i+1)).1,?_,?_,?_⟩
  · rw [outward_mem_paste valid.1]
    change radius w (p (i+1))∈Icc 0 (2*U.δ)
    rw [← hit] at far inner
    exact ⟨by linarith only [drop.2,far],by linarith only [drop.1,inner,valid.1,mul_pos hp (sq_pos_of_pos rp)]⟩
  · rw [← before,← after]
    exact br
  · have same : w.sign*((p (i+1)).1-x)=radius w (p i)-radius w (p (i+1)) := by
      rw [← xeq]
      cases w <;> simp [Wing.sign,OverlapOrbit.radius,outward]; ring
    rw [same]
    exact drop

/-- On the strictly interior collar, its original positive branch
stays on that very collar for small enough positive steps. -/
theorem HighBridgeSeed.outer_step (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (_valid : U.valid) (lo : U.driftLo=1/16) (hi : U.driftHi=1) (rp : 0<r) (hp : 0<h)
    {x L : ℝ} (hl : L∈Icc U.Llo U.Lhi)
    (lower : U.δ/2+h*r^2<outward w*x) (upper : outward w*x+h*r^2<2*U.δ) :
    let f := fun z => gluedHeight T J φ U w d r h S a N (outward w*z,L)
    ∃ v∈collar U.δ w ∪ bridge U.δ w,
      branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h (x,f x) (v,f v) ∧
      v-x∈Icc (h*r^2/16) (h*r^2) := by
  let f := fun z => gluedHeight T J φ U w d r h S a N (outward w*z,L)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩ := g.collarChoice
  let z : Plane := (x,L)
  let b := forwardCollarBase w e z
  have hx : x∈collar U.δ w := by
    have hn := mul_pos hp (sq_pos_of_pos rp)
    cases w <;> simp only [outward,collar,mem_Icc,neg_one_mul,one_mul] at lower upper ⊢ <;>
      constructor <;> linarith only [lower,upper,hn]
  have hz : z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi := ⟨hx,hl⟩
  have law := c.location.physical_branches hz
  have drift := c.drift z hz
  change U.driftLo*h*r^2≤b.1-x ∧ b.1-x≤U.driftHi*h*r^2 at drift
  rw [lo,hi,one_mul] at drift
  have det : b.2=L := law.2.2.1
  have hb : b.1∈collar U.δ w := by
    have pos := mul_pos hp (sq_pos_of_pos rp)
    cases w <;> simp only [outward,collar,mem_Icc,neg_one_mul,one_mul] at lower upper ⊢ <;>
      constructor <;> linarith only [lower,upper,drift.1,drift.2,pos]
  have value {v : ℝ} (hv : v∈collar U.δ w) : f v=φ v+r^2*S (v,L) := by
    have cut : U.δ/2≤outward w*v := by
      cases w <;> simp only [collar,mem_Icc,outward,neg_one_mul,one_mul] at hv ⊢ <;>
        linarith only [hv.1,hv.2]
    have eq : outward w*(outward w*v)=v := by cases w <;> simp [outward]
    simp only [f,gluedHeight,ite_eq_right (not_lt_of_ge cut),collarHeight,base,eq]
  refine ⟨b.1,Or.inl hb,?_,⟨by linarith only [drift.1],drift.2⟩⟩
  change branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h (x,f x) (b.1,f b.1)
  rw [value hx,value hb]
  have br := (law.2.2.2.2.1 _).mpr rfl
  change branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h (x,φ x+r^2*S (x,L))
    (b.1,φ b.1+r^2*S (b.1,b.2)) at br
  rw [det] at br
  exact br

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

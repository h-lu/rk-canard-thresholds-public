module
public import RKPilot.GeneralTableau.DotMatchedShiftedPhysical
import all RKPilot.GeneralTableau.OverlapOrbit

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ν h A κ C ℓ K Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {w : Wing} {d M F₀ : ℝ} {a1 : 1 ≤ A} {χ g : Plane → ℝ}
  {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
variable {S₀ : Plane → ℝ} {e₀ : Plane ≃ₜ Plane} {ℓ₀ : ℝ}

variable {r σ L : ℝ}

theorem shifted_band_inside {U : Uniform} {w : Wing} {σ L u : ℝ}
    (valid : U.valid) (narrow : σ ≤ U.δ/256) (hL : L ∈ Icc U.Llo U.Lhi)
    (hu : u ∈ Icc (U.δ/2-σ) U.δ) : base w L u ∈ collarCore U w := by
  obtain ⟨ul,ur⟩ := hu
  obtain ⟨ll,lr⟩ := hL
  have dp := valid.1
  constructor
  · change |outward w*u-(-w.sign*(5*U.δ/4))| < 97*U.δ/128
    cases w <;> simp only [outward,Wing.sign,one_mul,neg_one_mul] <;> apply abs_lt.mpr <;> constructor <;> linarith
  · change |L-(U.Llo+U.Lhi)/2| < (U.Lhi-U.Llo)/2+1/8
    apply abs_lt.mpr
    constructor <;> linarith

private theorem ShiftedGraph.inward_increment
    (sh : ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e) (L u v : ℝ) :
    |(inward w e L u-u)-(inward w e L v-v)| ≤ (C+1)*(1+ℓ)*(h*ν)*|u-v| := by
  let b := base w L
  have iden (t) : inward w e L t-t = outward w*((e (b t)).1-(b t).1) := by
    simp only [b,inward,OverlapOrbit.radius,base,mul_sub,← mul_assoc,sign_sq,one_mul]
  rw [iden,iden,← mul_sub,abs_mul,sign_abs,one_mul]
  have col := (norm_fst_le ((e (b u)-b u)-(e (b v)-b v))).trans (sh.step.inverse.increment (b u) (b v))
  rw [base_dist] at col
  exact col.trans_eq (by ring)

private theorem ShiftedGraph.inward_drop
    (sh : ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e)
    (num : NumericCollarData J T U φ w d r h B S (forwardCollarBase w e))
    (νeq : ν = r^2) {L u : ℝ} (hu : base w L u ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi)
    (flo : U.driftLo = 1/16) (fhi : U.driftHi = 1)
    (small : (C+1)*(1+ℓ)*(h*ν) ≤ 1/2) (pos : 0 < h*ν) :
    h*ν/32 ≤ u-inward w e L u ∧ u-inward w e L u ≤ 2*(h*ν) := by
  obtain ⟨det₀,lo,hi,_⟩ := num.forward _ hu
  rw [← νeq] at lo hi
  rw [flo] at lo
  rw [fhi,one_mul] at hi
  cases w with
  | attracting =>
    simp only [inward,OverlapOrbit.radius,base,outward,forwardCollarBase,neg_one_mul] at lo hi ⊢
    constructor <;> linarith only [lo,hi,pos]
  | repelling =>
    let y := e.symm (base .repelling L u)
    have det : y.2 = L := det₀
    let v := OverlapOrbit.radius .repelling y
    have ret : inward .repelling e L v = u := by
      unfold inward
      rw [show base .repelling L v = y from rebase det,e.apply_symm_apply,radius_base]
    change 1/16*h*ν ≤ y.1-(base .repelling L u).1 at lo
    change y.1-(base .repelling L u).1 ≤ h*ν at hi
    have low : h*ν/16 ≤ v-u := by simpa [v,OverlapOrbit.radius,base,outward,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using lo
    have high : v-u ≤ h*ν := by simpa [v,OverlapOrbit.radius,base,outward] using hi
    have dv : 0 ≤ v-u := by linarith only [low,pos]
    have a := sh.inward_increment (w:=.repelling) L v u
    rw [ret,abs_of_nonneg dv] at a
    have err := abs_le.mp (a.trans (mul_le_mul_of_nonneg_right small dv))
    constructor <;> linarith only [err.1,err.2,low,high,pos]

/-- The selected inward branch on a fixed physical strip crossing the inner collar face.
Every edge has its exact opposite branch in the original stage region. -/
private theorem ShiftedGraph.overlap_band
    (sh : ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e)
    (num : NumericCollarData J T U φ w d r h B S (forwardCollarBase w e)) (νeq : ν = r^2)
    (edges : ∀ z ∈ collarCore U w, collarEndpoint T J φ U w ν h S e z)
    (valid : U.valid) (flo : U.driftLo = 1/16) (fhi : U.driftHi = 1)
    (pos : 0 < h*ν) (kp : 0 ≤ (C+1)*(1+ℓ)) (small : (C+1)*(1+ℓ)*(h*ν) ≤ 1/2)
    (narrow : σ ≤ U.δ/256) (width : (C+1)*(1+ℓ)*σ ≤ 1/64) (hL : L ∈ Icc U.Llo U.Lhi) :
    let f := inward w e L
    StrictMono f ∧ ∀ u ∈ Icc (U.δ/2-σ) U.δ,
      u-f u ∈ Icc (h*ν/64) (3*(h*ν)) ∧
      e (base w L u) = base w L (f u) ∧
      collarEndpoint T J φ U w ν h S e (base w L u) := by
  let f := inward w e L
  have inc := sh.inward_increment (w:=w) L
  refine ⟨?_,?_⟩
  · intro u v huv
    have b := inc v u
    rw [abs_of_pos (sub_pos.mpr huv)] at b
    have err := (abs_le.mp (b.trans (mul_le_mul_of_nonneg_right small (sub_nonneg.mpr huv.le)))).1
    change inward w e L u < inward w e L v
    linarith only [err,huv]
  intro u hu
  have eq := edges _ (shifted_band_inside valid narrow hL hu)
  have fixed := rebase (w := w) eq.1
  refine ⟨?_,fixed.symm,eq⟩
  let face := U.δ/2
  have drop (t) (ht : t ∈ Icc face U.δ) := sh.inward_drop num νeq (in_collar w valid.1 ht hL) flo fhi small pos
  by_cases ins : face ≤ u
  · obtain ⟨lo,hi⟩ := drop u ⟨ins,hu.2⟩
    constructor <;> linarith only [lo,hi,pos]
  · have b := inc face u
    rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge ins))] at b
    have span : face-u ≤ σ := by change U.δ/2-u ≤ σ; linarith only [hu.1]
    have err := b.trans (calc
      _ ≤ (C+1)*(1+ℓ)*(h*ν)*σ := mul_le_mul_of_nonneg_left span (mul_nonneg kp pos.le)
      _ = ((C+1)*(1+ℓ)*σ)*(h*ν) := by ring
      _ ≤ 1/64*(h*ν) := mul_le_mul_of_nonneg_right width pos.le)
    have faceDrop := drop face ⟨le_rfl,by dsimp [face]; linarith only [valid.1]⟩
    obtain ⟨lo,hi⟩ := abs_le.mp err
    constructor <;> linarith only [lo,hi,faceDrop.1,faceDrop.2,pos]

/-- The perturbed completion has the physical first-entry dynamics through the
inner collar face on a band of fixed width. This version of OverlapOrbit.physical_overlap
only uses the actual endpoint on the open core and the shifted base estimate. -/
theorem ShiftedGraph.overlap
    (sh : ShiftedGraph U E P g S₀ (r^2) h A κ C ℓ Q M S e)
    (num : NumericCollarData J T U φ w d r h B S (forwardCollarBase w e))
    (edges : ∀ z ∈ collarCore U w, collarEndpoint T J φ U w (r^2) h S e z)
    (valid : U.valid) (flo : U.driftLo = 1/16) (fhi : U.driftHi = 1)
    (pos : 0 < h*r^2) (kp : 0 ≤ (C+1)*(1+ℓ))
    (sp : 0 < σ) (narrow : σ ≤ U.δ/256) (width : (C+1)*(1+ℓ)*σ ≤ 1/64)
    (room : 3*(h*r^2) ≤ U.δ/4) (hL : L ∈ Icc U.Llo U.Lhi) :
    PhysicalOverlap T J φ U w (r^2) h σ L S e := by
  have small : (C+1)*(1+ℓ)*(h*r^2) ≤ 1/2 := by linarith only [sh.rates.small]
  obtain ⟨mono,law⟩ := sh.overlap_band num rfl edges valid flo fhi pos kp small narrow width hL
  obtain ⟨a,ha,edge,stop⟩ := stop_on_interval (lo := U.δ/2-σ) (hi := U.δ) (cut := 3*U.δ/4)
    (by linarith) (by linarith) (by linarith : 0 < h*r^2/64) (by linarith : h*r^2/64 ≤ 3*(h*r^2))
    mono (fun u hu => ⟨(law u hu).1,(law u hu).2.1⟩)
  refine ⟨mono,law,a,ha,edge,?_,stop⟩
  intro u hu
  have uLo : U.δ/2 ≤ u := by linarith only [hu.1,valid.1]
  have uHi : u ≤ U.δ := by linarith only [hu.2,ha.2,room]
  refine ⟨(in_collar w valid.1 ⟨uLo,uHi⟩ hL).1,?_⟩
  cases w <;> simp only [base,outward,bridge,mem_Icc,one_mul,neg_one_mul] <;> constructor <;>
    linarith only [uLo,uHi,valid.1]

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

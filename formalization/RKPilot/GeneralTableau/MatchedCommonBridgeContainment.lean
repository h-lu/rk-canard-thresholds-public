module
public import RKPilot.GeneralTableau.MatchedCommonBridgeGlueRoom
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Both physical branch containment laws, including the outer
face (whose outward image may leave the collar) and the last
cell at zero. Reversal is the original adjoint-tableau branch,
not the exterior completed inverse. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
  {d r h K C Csection η D F ℓ : ℝ} {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
  {a : ℝ→ℝ} {N : ℝ→ℕ} {L : ℝ}

def bridgePointSafe (φ : ℝ→ℝ) (U : Uniform) (r : ℝ) (p : Plane) : Prop :=
  |p.1|≤2*U.δ ∧ |dividedHeight φ (r^2) p+1/2|≤1/64 ∧ p∈U.graphRegion

theorem same_completed_inward_containment (rp : 0<r) (hp : 0<h) (δp : 0<U.δ) (η0 : 0≤η)
    (room : 3*(h*r^2)≤U.δ/8) (D0 : 0≤D) (C0 : 0≤Csection)
    (small : D*h*r^2*max 1 Csection≤1/2)
    (band : CanonicalAdmissionBand (ρ:=ρ) T φ U d r h D F)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    (hl : L∈Icc U.Llo U.Lhi)
    (arcSafe : ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
      bridgePointSafe φ U r (arcPoint T (canonicalDatum ρ) φ w d r h L S i t))
    {u : ℝ} (hu : u∈Icc 0 (2*U.δ)) :
    let p := sameGluedPoint (ρ:=ρ) T φ U w d r h S a N L
    let y := advance T (canonicalDatum ρ) d (r^2) h L w (p u)
    radius w y∈Icc 0 (2*U.δ) → y=p (radius w y) := by
  let p := sameGluedPoint (ρ:=ρ) T φ U w d r h S a N L
  let y := advance T (canonicalDatum ρ) d (r^2) h L w (p u)
  let point := arcPoint T (canonicalDatum ρ) φ w d r h L S
  let c := 3*U.δ/4
  have read (i : ℕ) (hi : i≤N L+1) (t : ℝ) (ht : t∈Icc c (a L)) :
      point i t=p (radius w (point i t)) :=
    same_completed_glued_point rp hp δp η0 room g collarLaw hl hi ht
  have succ (i : ℕ) (t : ℝ) : point (i+1) t=advance T (canonicalDatum ρ) d (r^2) h L w (point i t) :=
    Function.iterate_succ_apply' ..
  change radius w y∈Icc 0 (2*U.δ) → y=p (radius w y)
  intro yin
  by_cases outer : c≤u
  · let v := completedInwardRadius P S w L u
    have cu : U.δ/2≤u := by dsimp [c] at outer; linarith only [outer,δp]
    have law := collarLaw L hl u ⟨by linarith only [cu,η0],hu.2⟩
    have pp : p u=collarGraphPoint φ (r^2) S (base w L u) := same_glued_collar_point cu
    have eq : y=collarGraphPoint φ (r^2) S (base w L v) := by unfold y; rw [pp]; exact law.2.2.1
    have rad : radius w y=v := (congrArg (radius w) eq).trans (radius_base w L v)
    have drop : u-v∈Icc (h*r^2/8) (3*(h*r^2)) := law.2.1
    have cv : U.δ/2≤v := by dsimp [c] at outer; linarith only [drop.2,outer,room,δp]
    rw [rad,show p v=collarGraphPoint φ (r^2) S (base w L v) from same_glued_collar_point cv]
    exact eq
  · obtain ⟨i,hi,t,ht,hit⟩ := same_completed_stack_cover rp hp g u
      ⟨hu.1,by dsimp [c] at outer; linarith only [not_le.mp outer,g.range.1,mul_pos hp (sq_pos_of_pos rp)]⟩
    change radius w (point i t)=u at hit
    have src := read i hi t ht
    rw [hit] at src
    by_cases early : i≤N L
    · have eq : y=point (i+1) t := by rw [succ,src]
      rw [eq]
      exact read (i+1) (by omega) t ht
    · have ie : i=N L+1 := by omega
      subst i
      let q := point (N L+1) (a L)
      let z := point (N L+1) c
      have next : advance T (canonicalDatum ρ) d (r^2) h L w q=z := by
        unfold q z
        have seam : point (N L+1) (a L)=point (N L) c := g.arc.seam (N L) le_rfl
        rw [seam,←succ]
      rcases eq_or_lt_of_le ht.2 with te|ta
      · subst t
        have eq : y=z := by unfold y; rw [←src]; exact next
        rw [eq]
        exact read (N L+1) le_rfl c ⟨le_rfl,(same_completed_stack rp hp g).length.le⟩
      · have aa : a L∈Icc c (a L) := (same_completed_stack rp hp g).right_mem
        have ord := g.arc.ordered (N L+1) le_rfl ht aa ta
        have ru : radius w (point (N L+1) t)<radius w q := (div_lt_div_iff_of_pos_right rp).mp ord
        have b := arcSafe t ht (N L+1) le_rfl
        have b' := arcSafe (a L) aa (N L+1) le_rfl
        have sl := g.arc.divided (N L+1) le_rfl (a L) aa t ht
        change |dividedHeight φ (r^2) (point (N L+1) t)-dividedHeight φ (r^2) q|≤
          Csection*r*|radius w (point (N L+1) t)/r-radius w q/r| at sl
        rw [←sub_div,abs_div,abs_of_pos rp,mul_assoc,mul_div_cancel₀ _ rp.ne',abs_of_neg (sub_neg.mpr ru)] at sl
        have sl' : |dividedHeight φ (r^2) (point (N L+1) t)-dividedHeight φ (r^2) q|≤
            Csection*(radius w q-radius w (point (N L+1) t)) := sl.trans_eq (by ring)
        have inc := canonical_band_radius_strict (dir:=w) (w:=w) band rp hp D0 C0 small hl b.1 b'.1
          (bridge_center_implies_band b.2.1) (bridge_center_implies_band b'.2.1) ru sl'
        change radius w (advance T (canonicalDatum ρ) d (r^2) h L w (point (N L+1) t))<
          radius w (advance T (canonicalDatum ρ) d (r^2) h L w q) at inc
        rw [src,next] at inc
        have low := g.arc.cover.2.1
        change radius w z/r≤0 at low
        have nonpos : radius w z≤0 := by simpa using (div_le_iff₀ rp).mp low
        change radius w y<radius w z at inc
        linarith only [yin.1,inc,nonpos]

theorem same_completed_outward_containment (rp : 0<r) (hp : 0<h) (δp : 0<U.δ) (η0 : 0≤η)
    (room : 3*(h*r^2)≤U.δ/8) (D0 : 0≤D) (ℓ0 : 0≤ℓ)
    (small : D*h*r^2*max 1 ℓ≤1/2)
    (band : CanonicalAdmissionBand (ρ:=ρ) T φ U d r h D F)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    (hl : L∈Icc U.Llo U.Lhi)
    (_left : Function.LeftInverse (completedOutwardRadius σ w L) (completedInwardRadius P S w L))
    (right : Function.RightInverse (completedOutwardRadius σ w L) (completedInwardRadius P S w L))
    (mono : StrictMono (completedInwardRadius P S w L))
    (slope : ∀ z u, |S z-S u|≤ℓ*‖z-u‖)
    (safe : ∀ u∈Icc 0 (2*U.δ), bridgePointSafe φ U r (sameGluedPoint (ρ:=ρ) T φ U w d r h S a N L u))
    (arcSafe : ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
      bridgePointSafe φ U r (arcPoint T (canonicalDatum ρ) φ w d r h L S i t))
    {u : ℝ} (hu : u∈Icc 0 (2*U.δ)) :
    let p := sameGluedPoint (ρ:=ρ) T φ U w d r h S a N L
    let y := advance T (canonicalDatum ρ) d (r^2) h L (bridgeOpposite w) (p u)
    radius w y∈Icc 0 (2*U.δ) → y=p (radius w y) := by
  let p := sameGluedPoint (ρ:=ρ) T φ U w d r h S a N L
  let y := advance T (canonicalDatum ρ) d (r^2) h L (bridgeOpposite w) (p u)
  let point := arcPoint T (canonicalDatum ρ) φ w d r h L S
  let c := 3*U.δ/4
  let f := completedInwardRadius P S w L
  let inv := completedOutwardRadius σ w L
  have read (i : ℕ) (hi : i≤N L+1) (t : ℝ) (ht : t∈Icc c (a L)) :
      point i t=p (radius w (point i t)) :=
    same_completed_glued_point rp hp δp η0 room g collarLaw hl hi ht
  have p_rad (v : ℝ) : radius w (p v)=v := same_glued_radius L v
  have coll (v : ℝ) (hv : c≤v) : p v=collarGraphPoint φ (r^2) S (base w L v) :=
    same_glued_collar_point (by dsimp [c] at hv; linarith only [hv,δp])
  have law (v : ℝ) (hv : v∈Icc c (2*U.δ)) :
      v-f v∈Icc (h*r^2/8) (3*(h*r^2)) :=
    (collarLaw L hl v ⟨by dsimp [c] at hv; linarith only [hv.1,η0,δp],hv.2⟩).2.1
  have flip (v s : ℝ) (hv : v∈Icc c (2*U.δ)) (hs : s∈Icc c (2*U.δ)) (eq : f v=s) :
      advance T (canonicalDatum ρ) d (r^2) h L (bridgeOpposite w) (p s)=p v := by
    have vs : v∈Icc 0 (2*U.δ) := ⟨by dsimp [c] at hv; linarith only [hv.1,δp], hv.2⟩
    have ss : s∈Icc 0 (2*U.δ) := ⟨by dsimp [c] at hs; linarith only [hs.1,δp], hs.2⟩
    have edge := (collarLaw L hl v ⟨by dsimp [c] at hv; linarith only [hv.1,η0,δp],hv.2⟩).2.2.2
    have step : branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L))
        U.stageRegion w.sign h (p v) (p s) := by
      rw [coll v hv.1,coll s hs.1]
      apply (edge _).mpr
      change _=collarGraphPoint φ (r^2) S (base w L (f v))
      rw [eq]
    have rev := band.reverse w L hl (p v) (p s) (safe v vs).2.2 (safe s ss).2.2 step
    have br := band.branchLaw (bridgeOpposite w) L hl (p s) (safe s ss).1 (bridge_center_implies_band (safe s ss).2.1)
    exact (rev _).mp ((br _).mpr rfl)
  change radius w y∈Icc 0 (2*U.δ) → y=p (radius w y)
  intro yin
  by_cases outer : c≤u
  · have fu : f u<u := by linarith only [(law u ⟨outer,hu.2⟩).1,mul_pos hp (sq_pos_of_pos rp)]
    have invu : f (inv u)=u := right u
    have ug : u < inv u := (mono.lt_iff_lt).mp (fu.trans_eq invu.symm)
    by_cases inside : inv u≤2*U.δ
    · have eq : y=p (inv u) := flip (inv u) u ⟨outer.trans ug.le,inside⟩ ⟨outer,hu.2⟩ invu
      rw [eq,p_rad]
    · let v := f (2*U.δ)
      have box : 2*U.δ∈Icc c (2*U.δ) := ⟨by dsimp [c]; linarith,le_rfl⟩
      have dr := law _ box
      have vb : v∈Icc c (2*U.δ) := by
        unfold v
        refine ⟨?_,?_⟩
        · dsimp [c]; linarith only [dr.2,room,δp]
        · linarith only [dr.1,mul_pos hp (sq_pos_of_pos rp)]
      have vu : v<u := (mono (not_le.mp inside)).trans_eq invu
      have vs : v∈Icc 0 (2*U.δ) := ⟨by dsimp [c] at vb; linarith only [vb.1,δp],vb.2⟩
      have edge : advance T (canonicalDatum ρ) d (r^2) h L (bridgeOpposite w) (p v)=p (2*U.δ) :=
        flip _ _ box vb rfl
      have rr : radius w (p v)<radius w (p u) := by rw [p_rad,p_rad]; exact vu
      have sl : |dividedHeight φ (r^2) (p v)-dividedHeight φ (r^2) (p u)|≤ℓ*(radius w (p u)-radius w (p v)) := by
        rw [p_rad,p_rad,coll v vb.1,coll u outer,bridge_collar_divided_height rp,bridge_collar_divided_height rp]
        have b := slope (base w L v) (base w L u)
        rw [base_dist,abs_of_neg (sub_neg.mpr vu)] at b
        exact b.trans_eq (by ring)
      have inc := canonical_band_radius_strict (dir:=bridgeOpposite w) (w:=w) band rp hp D0 ℓ0 small hl
        (safe v vs).1 (safe u hu).1 (bridge_center_implies_band (safe v vs).2.1)
        (bridge_center_implies_band (safe u hu).2.1) rr sl
      rw [edge,p_rad] at inc
      change 2*U.δ<radius w y at inc
      exact (not_lt_of_ge yin.2 inc).elim
  · obtain ⟨i,hi,t,ht,hit⟩ := same_completed_stack_cover rp hp g u
      ⟨hu.1,by dsimp [c] at outer; linarith only [not_le.mp outer,g.range.1,mul_pos hp (sq_pos_of_pos rp)]⟩
    change radius w (point i t)=u at hit
    have src := read i hi t ht
    rw [hit] at src
    cases i with
    | zero =>
      have eq : radius w (point 0 t)=t := radius_base w L t
      rw [eq] at hit
      exact False.elim (outer (hit ▸ ht.1))
    | succ j =>
      have br := (g.arc.edge j (by omega) t ht _).mpr rfl
      have qsafe := arcSafe t ht j (by omega)
      have psafe := arcSafe t ht (j+1) hi
      have rev := band.reverse w L hl (point j t) (point (j+1) t) qsafe.2.2 psafe.2.2 br
      have out := band.branchLaw (bridgeOpposite w) L hl (p u) (safe u hu).1 (bridge_center_implies_band (safe u hu).2.1)
      rw [src] at rev
      have eq : y=point j t := (rev _).mp ((out _).mpr rfl)
      rw [eq]
      exact read j (by omega) t ht

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

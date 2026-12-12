module
public import RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.BridgeGlueGerm

/-! Strict room of the actual ordered stack, including its entire
last cell, and agreement germs of the original glued height. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
  {d r h K C Csection η D F : ℝ} {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
  {a : ℝ→ℝ} {N : ℕ} {L : ℝ}

theorem bridge_abs_radius (w : Wing) (p : Plane) : |p.1|=|radius w p| := by
  cases w <;> simp [OverlapOrbit.radius,outward]

theorem bridge_collar_divided_height (rp : 0<r) (z : Plane) :
    dividedHeight φ (r^2) (collarGraphPoint φ (r^2) S z)=S z := by
  dsimp [collarGraphPoint,chartInput,liftHeight,dividedHeight]
  field_simp [rp.ne']; ring

theorem bridge_center_implies_band {v : ℝ} (h : |v+1/2|≤1/64) : |v|≤1 :=
  abs_le.mpr ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩

/-- Bounds remain true through the complete last cell, including
its nonpositive-radius portion. The center here is the polynomial
canonical divided height plus 1/2, which makes sense at zero. -/
theorem same_completed_stack_room (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (δp : 0<U.δ) (_K0 : 0≤K) (F0 : 0≤F) (room : 3*(h*r^2)≤U.δ/8)
    (small : (K+F)*r≤1/64) (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (band : CanonicalAdmissionBand (ρ:=ρ) T φ U d r h D F)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) N)
    (hl : L∈Icc U.Llo U.Lhi) {t : ℝ} (ht : t∈Icc (3*U.δ/4) (a L)) :
    ∀ i≤N+1, let p := arcPoint T (canonicalDatum ρ) φ w d r h L S i t
      |p.1|≤2*U.δ ∧ |dividedHeight φ (r^2) p+1/2|≤(K+F)*r ∧
      |dividedHeight φ (r^2) p+1/2|≤1/64 ∧ p∈U.graphRegion := by
  let p := fun i=>arcPoint T (canonicalDatum ρ) φ w d r h L S i t
  let u := fun i=>radius w (p i)
  obtain ⟨M,live,kept⟩ := g.retained t ht
  have st : ArcStack (fun i t=>phaseImage T (canonicalDatum ρ) φ w d r h S i (t,L)) (3*U.δ/4) (a L) N := by
    refine ⟨by linarith only [g.range.1,mul_pos hp (sq_pos_of_pos rp)],?_,?_⟩
    · intro i hi s hs v hv sv
      exact (div_lt_div_iff_of_pos_right rp).mp (g.arc.ordered i hi hs hv sv)
    · intro i hi
      exact congrArg (fun p : Plane=>(radius w p,p.2)) (g.arc.seam i hi)
  have up (i : ℕ) (hi : i≤N+1) : u i≤U.δ := by
    have b := st.earlier (i:=0) (j:=i) (Nat.zero_le _) hi ht
    change u i≤u 0 at b
    have start : u 0=t := radius_base w L t
    rw [start] at b
    linarith only [b,ht.2,g.range.2,room,δp]
  have early (i : ℕ) (hi : i≤N) : |(p i).1|≤2*U.δ ∧
      |dividedHeight φ (r^2) (p i)+1/2|≤K*r ∧
      |dividedHeight φ (r^2) (p i)+1/2|≤1/64 := by
    have pos : 0<u i := g.arc.positive i hi t ht
    have x := (bridge_abs_radius w (p i)).trans (abs_of_pos pos)
    have xb : |(p i).1|≤2*U.δ := by rw [x]; linarith only [up i (by omega),δp]
    have nz : (p i).1≠0 := by intro z; rw [z,abs_zero] at x; linarith only [pos,x]
    have gam := canonical_bridge_gamma (ρ:=ρ) (φ:=φ) (δ:=U.δ) (L:=L) curve
      (xb.trans_lt (by linarith only [δp])) nz
    have e := kept.height i (hi.trans live)
    change |ActualInnerTube.excess (canonicalDatum ρ) φ (r^2) L (p i)|≤min (1/64) (K*r) at e
    unfold ActualInnerTube.excess at e
    rw [gam,sub_neg_eq_add] at e
    exact ⟨xb,e.trans (min_le_right ..),e.trans (min_le_left ..)⟩
  intro i hi
  have size : |(p i).1|≤2*U.δ ∧ |dividedHeight φ (r^2) (p i)+1/2|≤(K+F)*r := by
    by_cases before : i≤N
    · have b := early i before
      exact ⟨b.1,b.2.1.trans (by nlinarith only [mul_nonneg F0 rp.le])⟩
    · have eq : i=N+1 := by omega
      subst i
      have j := early N le_rfl
      have pos : 0<u N := g.arc.positive N le_rfl t ht
      have step : p (N+1)=advance T (canonicalDatum ρ) d (r^2) h L w (p N) := Function.iterate_succ_apply' ..
      have drop := band.drift w L hl (p N) j.1 j.2.2
      change u N-radius w (advance T (canonicalDatum ρ) d (r^2) h L w (p N))∈Icc _ _ at drop
      rw [←step] at drop
      change u N-u (N+1)∈Icc _ _ at drop
      have v := band.growth w L hl (p N) j.1 j.2.2 pos
      change |dividedHeight φ (r^2) (advance T (canonicalDatum ρ) d (r^2) h L w (p N))+1/2|≤_ at v
      rw [←step] at v
      have e : F*h*r^2≤F*r := by
        have b := mul_le_of_le_one_left (sq_nonneg r) h1
        have c : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
        nlinarith only [mul_le_mul_of_nonneg_left (b.trans c) F0]
      refine ⟨?_,v.trans (by nlinarith only [j.2.1,e])⟩
      rw [bridge_abs_radius]
      apply abs_le.mpr
      constructor
      · linarith only [drop.2,pos,room,δp]
      · linarith only [up (N+1) le_rfl,δp]
  exact ⟨size.1,size.2,size.2.trans small,band.room _ size.1 (bridge_center_implies_band (size.2.trans small))⟩

variable {Nf : ℝ→ℕ}

/-- Point on the original glue, in physical coordinates. -/
def sameGluedPoint {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ) (U : Uniform) (w : Wing)
    (d r h : ℝ) (S : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) (L u : ℝ) : Plane :=
  (outward w*u,gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (u,L))

theorem same_glued_radius (L u : ℝ) :
    radius w (sameGluedPoint (ρ:=ρ) T φ U w d r h S a Nf L u)=u := by
  cases w <;> simp [sameGluedPoint,OverlapOrbit.radius,outward]

theorem same_glued_collar_point {u : ℝ} (hu : U.δ/2≤u) :
    sameGluedPoint (ρ:=ρ) T φ U w d r h S a Nf L u=
      collarGraphPoint φ (r^2) S (base w L u) := by
  unfold sameGluedPoint gluedHeight
  rw [ite_eq_right (not_lt_of_ge hu)]
  rfl

/-- Strict graph room and the centered value on every admitted
radius, with both original closed faces included. -/
theorem same_completed_glued_room (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (δp : 0<U.δ) (η0 : 0≤η) (K0 : 0≤K) (F0 : 0≤F)
    (room : 3*(h*r^2)≤U.δ/8) (small : (K+F)*r≤1/64)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (band : CanonicalAdmissionBand (ρ:=ρ) T φ U d r h D F)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (Nf L))
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    (hl : L∈Icc U.Llo U.Lhi) {u : ℝ} (hu : u∈Icc 0 (2*U.δ)) :
    let p := sameGluedPoint (ρ:=ρ) T φ U w d r h S a Nf L u
    |p.1|≤2*U.δ ∧ |dividedHeight φ (r^2) p+1/2|≤1/64 ∧ p∈U.graphRegion := by
  let p := sameGluedPoint (ρ:=ρ) T φ U w d r h S a Nf L u
  have xb : |p.1|≤2*U.δ := by
    rw [bridge_abs_radius,same_glued_radius,abs_of_nonneg hu.1]; exact hu.2
  by_cases outer : U.δ/2≤u
  · have eq : p=collarGraphPoint φ (r^2) S (base w L u) := same_glued_collar_point outer
    have cen := (collarLaw L hl u ⟨by linarith only [outer,η0],hu.2⟩).1
    have hgt : |dividedHeight φ (r^2) p+1/2|≤1/64 := by rw [eq,bridge_collar_divided_height rp]; exact cen
    exact ⟨xb,hgt,band.room p xb (bridge_center_implies_band hgt)⟩
  · obtain ⟨i,hi,t,ht,hit⟩ := same_completed_stack_cover rp hp g u
      ⟨hu.1,by linarith only [not_le.mp outer,g.range.1,mul_pos hp (sq_pos_of_pos rp),δp]⟩
    have eq := same_completed_glued_point rp hp δp η0 room g collarLaw hl hi ht
    change arcPoint T (canonicalDatum ρ) φ w d r h L S i t=
      sameGluedPoint (ρ:=ρ) T φ U w d r h S a Nf L
        (radius w (arcPoint T (canonicalDatum ρ) φ w d r h L S i t)) at eq
    rw [hit] at eq
    have b := same_completed_stack_room rp hp r1 h1 δp K0 F0 room small curve band g hl ht i hi
    change |(arcPoint T (canonicalDatum ρ) φ w d r h L S i t).1|≤2*U.δ ∧ _ at b
    rw [eq] at b
    exact ⟨b.1,b.2.2⟩

/-- The exact R20 glued height is the actual outer fixed graph
on a whole relative germ of the closed physical rectangle, even
at its inner collar face. The glue cutoff itself is unchanged. -/
theorem same_completed_overlap_germ (rp : 0<r) (hp : 0<h) (δp : 0<U.δ)
    (ηp : 0<η) (ηδ : η≤U.δ/8) (room : 3*(h*r^2)≤U.δ/8)
    (g : ∀ L∈Icc U.Llo U.Lhi, SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (Nf L))
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    {z : Plane} (hz : z∈(collar U.δ w∩bridge U.δ w)×ˢ Icc U.Llo U.Lhi) :
    (fun b : Plane=>gluedHeight T (canonicalDatum ρ) φ U w d r h S a Nf (outward w*b.1,b.2))
      =ᶠ[𝓝[((collar U.δ w∪bridge U.δ w)×ˢ Icc U.Llo U.Lhi)] z]
        fun b=>φ b.1+r^2*S b := by
  have seed : U.δ/2≤outward w*z.1 := by
    cases w <;> have b := hz.1.1 <;> simp only [collar,mem_Icc,outward,neg_one_mul,one_mul] at b ⊢ <;>
      linarith only [b.1,b.2]
  have lower : U.δ/2-η<outward w*z.1 := by linarith only [seed,ηp]
  have con : ContinuousAt (fun b : Plane=>outward w*b.1) z := by fun_prop
  filter_upwards [self_mem_nhdsWithin,(continuousAt_const.eventually_lt con lower).filter_mono nhdsWithin_le_nhds] with b hb smallb
  have ub : outward w*b.1≤2*U.δ := by
    rcases hb.1 with hc|hc <;> cases w <;> simp only [collar,bridge,mem_Icc,outward,neg_one_mul,one_mul] at hc ⊢ <;>
      linarith only [hc.1,hc.2,δp]
  rw [same_completed_glued_inner_margin rp hp δp ηδ room (g b.2 hb.2) collarLaw hb.2 ⟨smallb.le,ub⟩]
  have sq : outward w*(outward w*b.1)=b.1 := by cases w <;> simp [outward]
  simp [collarHeight,base,sq]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

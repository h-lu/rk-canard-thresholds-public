module
public import RKPilot.GeneralTableau.MatchedCommonBridgeAdmissionBand
import all RKPilot.GeneralTableau.MatchedCommonCompletionBuffer
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.OverlapOrbit

/-! R21. Use the open *same* completion core to read the actual
collar law on a slightly wider proof band. The original closed
collar, glue face, detuning interval and launch section do not move. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem completion_core_inner_margin {U : Uniform} {m : ℝ} (valid : U.valid)
    (buf : ∀ w, CompletionBuffer U w m) :
    ∃ η>0, η≤U.δ/8 ∧ ∀ w L, L∈Icc U.Llo U.Lhi →
      ∀ u∈Icc (U.δ/2-η) (2*U.δ), base w L u∈(buf w).core := by
  have margin (w : Wing) : ∃ t>0, thickening t (collar U.δ w×ˢ Icc U.Llo U.Lhi)⊆(buf w).core := by
    have compact : IsCompact (collar U.δ w) := by cases w <;> exact isCompact_Icc
    exact (compact.prod isCompact_Icc).exists_thickening_subset_open (buf w).core_open (buf w).core_collar
  choose t tp near using margin
  let η := min (U.δ/8) (min (t .attracting/2) (t .repelling/2))
  have δp := valid.1
  have ηp : 0<η := lt_min (by positivity) (lt_min (half_pos (tp _)) (half_pos (tp _)))
  have ηδ : η≤U.δ/8 := min_le_left ..
  have ηt (w : Wing) : η≤t w/2 := by cases w <;> exact (min_le_right ..).trans (by first | exact min_le_left .. | exact min_le_right ..)
  refine ⟨η,ηp,ηδ,?_⟩
  intro w L hl u hu
  have collarMem (v : ℝ) (hv : v∈Icc (U.δ/2) (2*U.δ)) : base w L v∈collar U.δ w×ˢ Icc U.Llo U.Lhi := by
    refine ⟨?_,hl⟩
    cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;> constructor <;> linarith only [hv.1,hv.2]
  by_cases o : U.δ/2≤u
  · exact (buf w).core_collar (collarMem u ⟨o,hu.2⟩)
  · apply near w
    apply mem_thickening_iff.mpr
    refine ⟨base w L (U.δ/2),collarMem _ ⟨le_rfl,by linarith⟩,?_⟩
    rw [dist_eq_norm,base_dist,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge o))]
    linarith only [hu.1,ηt w,tp w]

/-- Exact collar graph law in the original core, also on an
inner proof buffer of uniform positive width. -/
def SameCompletedCollarBand {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h η : ℝ)
    (P : State→State) (S : Plane→ℝ) : Prop :=
  ∀ L∈Icc U.Llo U.Lhi, ∀ u∈Icc (U.δ/2-η) (2*U.δ),
    let p := collarGraphPoint φ (r^2) S (base w L u)
    let v := completedInwardRadius P S w L u
    |S (base w L u)+1/2|≤1/64 ∧
    u-v∈Icc (h*r^2/8) (3*(h*r^2)) ∧
    advance T (canonicalDatum ρ) d (r^2) h L w p=collarGraphPoint φ (r^2) S (base w L v) ∧
    ∀ y, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L))
      U.stageRegion w.sign h p y↔y=collarGraphPoint φ (r^2) S (base w L v)

theorem canonical_completed_collar_band {ρ : Radii} {F : Family} {θ : F.Param}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {d r h cap η m B Av W D Kforce : ℝ}
    {old : TransitionCompletion U} {Sf S : Plane→ℝ} {P : State→State}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (h1 : h≤1) (B0 : 0≤B) (Av0 : 0≤Av)
    (mp : 0<m) (_ηp : 0<η) (ηδ : η≤U.δ/8) (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B old Sf)
    (buf : CompletionBuffer U w m)
    (core : ∀ L∈Icc U.Llo U.Lhi, ∀ u∈Icc (U.δ/2-η) (2*U.δ), base w L u∈buf.core)
    (width : ∀ L∈Icc U.Llo U.Lhi, |L|≤W)
    (small : ((W+old.strip*B)/(U.δ/2)+Av)*r^2≤1/64)
    (value : ∀ z, |S z-Sf z|≤Av*h^2*r^2)
    (strip : ∀ z, (z,S z)∈normalStrip Sf)
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (frozen : ∀ z, (numericalGraphBase P S z).2=z.2)
    (agree : ∀ p∈normalStrip Sf, p.1∈buf.core → P p=originalMap (F.atParam θ) (canonicalDatum ρ) φ w d (r^2) h p)
    (band : CanonicalAdmissionBand (ρ:=ρ) (F.atParam θ) φ (bridgeAdmissionGeometry U cap) d r h D Kforce) :
    SameCompletedCollarBand (ρ:=ρ) (F.atParam θ) φ (bridgeAdmissionGeometry U cap) w d r h η P S := by
  intro L hl u hu
  change u∈Icc (U.δ/2-η) (2*U.δ) at hu
  have δp := valid.1
  let T := F.atParam θ
  let z := base w L u
  let q : State := (z,S z)
  let p := collarGraphPoint φ (r^2) S z
  let v := completedInwardRadius P S w L u
  have zp : z∈buf.core := core L hl u hu
  have up : 0<u := by linarith only [hu.1,ηδ,δp]
  have ax : |z.1|=u := by cases w <;> simp [z,base,outward,abs_of_pos up]
  have dx : (U.δ/2)/2≤|z.1| := by rw [ax]; linarith only [hu.1,ηδ,δp]
  have chi := buf.core_one z zp
  have one := buf.buffer z (by rw [chi]; norm_num) z (by rw [sub_self,norm_zero]; exact le_min mp.le (by norm_num))
  have tang := canonical_reference_buffer_tangent valid rp curve ref
    ((old.cut w).plateau z (buf.support₁ z (by rw [one]; norm_num)).1)
  have sx : |axisPartial (1,0) Sf z|≤B := by
    have j := (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref.joint).2 z 0 (by decide)
    simpa [norm_iteratedFDeriv_zero] using j
  have b := canonical_bridge_reference_center (sq_nonneg r) (half_pos δp) (zero_le_one.trans old.strip_one)
    B0 dx (width L hl) (ref.strip z) sx tang
  have c := value z
  have a := abs_add_le (S z-Sf z) (Sf z+1/2)
  rw [show S z-Sf z+(Sf z+1/2)=S z+1/2 by ring] at a
  have e := mul_le_mul_of_nonneg_right (show h^2≤1 from pow_le_one₀ hp.le h1) (show 0≤Av*r^2 by positivity)
  have center : |S z+1/2|≤1/64 := a.trans (by nlinarith only [b,c,e,small])
  have xb : |p.1|≤2*U.δ := ax.trans_le hu.2
  have hgt : dividedHeight φ (r^2) p=S z := by
    dsimp [p,collarGraphPoint,chartInput,liftHeight,dividedHeight]; field_simp [rp.ne']; ring
  have cen : |dividedHeight φ (r^2) p+1/2|≤1/64 := by rw [hgt]; exact center
  have vb : |dividedHeight φ (r^2) p|≤1 := abs_le.mpr
    ⟨by linarith only [(abs_le.mp cen).1],by linarith only [(abs_le.mp cen).2]⟩
  let y := advance T (canonicalDatum ρ) d (r^2) h L w p
  have pq : P q=dividedEndpoint φ (r^2) z y := agree q (strip z) zp
  have yd : base w L v=(P q).1 := OverlapOrbit.rebase (frozen z)
  have vv : u-v∈Icc (h*r^2/8) (3*(h*r^2)) := by
    have j := band.drift w L hl p xb cen
    have a : radius w p=u := radius_base w L u
    have b : radius w y=v := by
      change radius w y=radius w (P q).1
      rw [pq]; rfl
    change radius w p-radius w y∈Icc _ _ at j
    rw [a,b] at j
    exact j
  have full : y=collarGraphPoint φ (r^2) S (base w L v) := by
    rw [yd]
    have x : (P q).1.1=y.1 := congrArg (fun s : State=>s.1.1) pq
    have hgt : S (P q).1=dividedHeight φ (r^2) y := by
      rw [←fixed z]
      exact congrArg Prod.snd pq
    refine Prod.ext x.symm ?_
    dsimp [collarGraphPoint,chartInput,liftHeight]
    rw [hgt,x]
    unfold dividedHeight
    field_simp [rp.ne']; ring
  exact ⟨center,vv,full,fun dest=>(band.branchLaw w L hl p xb vb dest).trans (by change dest=y↔dest=collarGraphPoint φ (r^2) S (base w L v); rw [full])⟩

/-- Strict ordered base output for either physical direction on
a pair of bounded divided graph points; the measuring wing and the
step orientation need not be the same. -/
theorem canonical_band_radius_strict {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ}
    {U : Uniform} {d r h D F C L : ℝ} {dir w : Wing} {p q : Plane}
    (band : CanonicalAdmissionBand (ρ:=ρ) T φ U d r h D F)
    (rp : 0<r) (hp : 0<h) (D0 : 0≤D) (_C0 : 0≤C)
    (small : D*h*r^2*max 1 C≤1/2) (hl : L∈Icc U.Llo U.Lhi)
    (xp : |p.1|≤2*U.δ) (xq : |q.1|≤2*U.δ)
    (vp : |dividedHeight φ (r^2) p|≤1) (vq : |dividedHeight φ (r^2) q|≤1)
    (lt : radius w p<radius w q)
    (slope : |dividedHeight φ (r^2) p-dividedHeight φ (r^2) q|≤C*(radius w q-radius w p)) :
    radius w (advance T (canonicalDatum ρ) d (r^2) h L dir p)<
      radius w (advance T (canonicalDatum ρ) d (r^2) h L dir q) := by
  let x := advance T (canonicalDatum ρ) d (r^2) h L dir p
  let y := advance T (canonicalDatum ρ) d (r^2) h L dir q
  let b := radius w q-radius w p
  have bp : 0<b := sub_pos.mpr lt
  have og : |outward w|=1 := by cases w <;> norm_num [outward]
  have xx : |p.1-q.1|=b := by
    rw [←one_mul |p.1-q.1|,←og,←abs_mul]
    change |outward w*(p.1-q.1)|=b
    rw [mul_sub,show outward w*p.1-outward w*q.1= -b by unfold b OverlapOrbit.radius; ring,
      abs_neg,abs_of_pos bp]
  have c := max_le (show |p.1-q.1|≤max 1 C*b by rw [xx]; exact le_mul_of_one_le_left bp.le (le_max_left ..))
    (slope.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) bp.le))
  have raw := (band.baseSecant dir L hl p q xp xq vp vq).trans (mul_le_mul_of_nonneg_left c (show 0≤D*h*r^2 by positivity))
  have cost : |(x.1-p.1)-(y.1-q.1)|≤b/2 := raw.trans (by nlinarith only [mul_le_mul_of_nonneg_right small bp.le])
  have e : (radius w x-radius w p)-(radius w y-radius w q)=outward w*((x.1-p.1)-(y.1-q.1)) := by unfold OverlapOrbit.radius; ring
  have er : |(radius w x-radius w p)-(radius w y-radius w q)|≤b/2 := by rw [e,abs_mul,og,one_mul]; exact cost
  change radius w x<radius w y
  unfold b at er bp
  linarith only [(abs_le.mp er).2,bp]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

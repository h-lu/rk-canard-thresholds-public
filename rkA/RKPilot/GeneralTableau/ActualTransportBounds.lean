module
public import RKPilot.GeneralTableau.BridgeCurvatureBound

/-! Fixed-target detuning and spatial second variation on the actual selected RK wings. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

/-- The selected collar is fixed before L. On every retained chart the
true partial derivative at fixed inner abscissa is O(r), and the physical
section derivative on the closed interval is O(r³). The divided height has
pure spatial second derivative O(r) in the inner variable on the same arc. -/
theorem uniform_actual_transport_bounds {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bzz > (0:ℝ), ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e a N y,
        let T := F.atParam θ
        let I := Icc U.Llo U.Lhi
        let q := phaseImage T J (φ J) w d r h S
        CollarChoice T J (φ J) U w d r h ℓ S e ∧ SectionFamily T J (φ J) U w d r h C S e a N y ∧
        (∀ l, Tendsto (fun x => collarGamma J (φ J) (x,l)) (𝓝[≠] (0:ℝ)) (𝓝 (continuedReference J (φ J) 0 l))) ∧
        ContDiffOn ℝ 2 y I ∧
        (∀ L ∈ I, ∀ z ∈ Icc 0 (a L/r), ∃ i ≤ N L+1, ∃ t ∈ Icc (3*U.δ/4) (a L),
          (q i (t,L)).1/r = z) ∧
        ∀ L ∈ I, |derivWithin y I L| ≤ B*r^3 ∧
          (∀ i ≤ N L, ∀ (g : TargetChart (q i) (3*U.δ/4,L)) (k : TargetChart (q (i+1)) (a L,L)),
            TargetSeam g k) ∧
          ∀ t ∈ Icc (3*U.δ/4) (a L), EntranceJet J (φ J) S (outward w*t) L (r^2) K ∧
            ArcTransport T J (φ J) w d r h S (t,L) (N L) B ∧
            ∀ i ≤ N L+1, Nonempty (TargetChart (q i) (t,L)) ∧
              ∀ g : TargetChart (q i) (t,L), let z := (q i (t,L)).1/r
                let x := outward w*(r*z)
                let γ := fun s => continuedReference J (φ J) s L
                |derivWithin (innerExcess J (φ J) w r g.height z) I L| ≤ B*r ∧
                |secondVariation (fun s => dividedSlice (φ J) w r L g.height (r*s)) z 1 1| ≤ Bzz*r ∧
                (ContDiffAt ℝ 2 γ x → |secondVariation (fun s => innerExcess J (φ J) w r g.height s L) z 1 1|
                  ≤ Bzz*r + r^2*|secondVariation γ x 1 1|) := by
  classical
  obtain ⟨R,Rp,H,Hp,K,kp,C,cp,F₁,fp,P,pp,M,mp,Kt,kt,E₂,ep₂,B₂,bp₂,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,sel⟩ :=
    uniform_transport_data hΩ hn F CW A₀ ℓ₀
  let D := P*(1+C)+20*C
  let B := 144*(K+forcingCost C M F₁ Kt)
  let Bzz := spatialCost C E₂ B₂
  let R' := min R (min 1 (1/(64*D)))
  let H' := min H (min 1 (U.δ/3))
  have Dp : 0 < D := by dsimp [D]; positivity
  have ud := valid.1
  have bp : 0 < B := by dsimp [B,forcingCost]; positivity
  have bpz : 0 < Bzz := by dsimp [Bzz,spatialCost]; positivity
  have rr : 0 < R' := by dsimp [R']; positivity
  have hh : 0 < H' := by dsimp [H']; positivity
  have radius {r} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',rr,H',hh,B,bp,Bzz,bpz,K,kp,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,
    fun J hj r hr => win J hj r (radius hr),fun r hr => dom r (radius hr),?_⟩
  intro J hj w θ r hr h ht
  obtain ⟨_,r1,rs⟩ := (by simpa only [R',le_min_iff] using hr.2 : r ≤ R ∧ r ≤ 1 ∧ r ≤ 1/(64*D))
  obtain ⟨hH,h1,hδ⟩ := (by simpa only [H',le_min_iff] using ht.2 : h ≤ H ∧ h ≤ 1 ∧ h ≤ U.δ/3)
  have budget : D*r ≤ 1/64 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 64*D)).mp rs]
  have travel : 3*(h*r^2) ≤ U.δ := by
    have ν1 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]
    linarith only [hδ,mul_le_of_le_one_right ht.1.le ν1]
  let I := Icc U.Llo U.Lhi
  let lo := 3*U.δ/4
  let T := F.atParam θ
  obtain ⟨S,e,c,hessS,α,allL⟩ := sel J hj w θ r (radius hr) h ⟨ht.1,hH⟩
  have regS : ContDiff ℝ 2 S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,graph⟩ := c
    exact graph.smooth
  let q := phaseImage T J (φ J) w d r h S
  have data (L : ℝ) : ∃ a N y, L ∈ I →
      a ∈ Ioc lo (7*U.δ/8) ∧ inward w e L a = lo ∧ base w L a ∈ normalBase U w ∧
      (∀ t ∈ Icc lo a, EntranceJet J (φ J) S (outward w*t) L (r^2) K ∧ ContDiffAt ℝ 2 (φ J) (outward w*t)) ∧
      SectionArc T J (φ J) U w d r h L C S a N ∧
      (∃ j ≤ N+1, ∃ t ∈ Icc lo a, point T J (φ J) w d r h S j (t,L) = (0,y)) ∧
      ∀ i ≤ N, ∀ t ∈ Icc lo a, EdgeDomain J (φ J) U w (r^2) L
        (point T J (φ J) w d r h S i (t,L)) (point T J (φ J) w d r h S (i+1) (t,L)) ∧
        SpatialSecond (image T J (φ J) w d (r^2) h L) (arcCoordinates T J (φ J) w d r h L S i t) r h E₂ := by
    by_cases hl : L ∈ I
    · obtain ⟨_,_,_,_,_,_,a,ha,ea,inside,seed,N,_,arc,edges⟩ := allL L hl
      obtain ⟨y,hit,_⟩ := arc.sectionValue
      exact ⟨a,N,y,fun _ => ⟨ha,ea,inside,seed,arc,hit,edges⟩⟩
    · exact ⟨0,0,0,fun hin => (hl hin).elim⟩
  choose a N y spec using data
  have family : SectionFamily T J (φ J) U w d r h C S e a N y :=
    ⟨fun L hl => (spec L hl).2.1,fun L hl => (spec L hl).1.1,fun L hl => (allL L hl).2.2.1,
     fun L hl => (spec L hl).2.2.2.2.1,fun L hl => (spec L hl).2.2.2.2.2.1⟩
  have reg {L t i} (hl : L ∈ I) (hs : t ∈ Icc lo (a L)) (hi : i ≤ N L+1) :
      ContDiffAt ℝ 2 (q i) (t,L) := image_regular (allL L hl).1.self_of_nhds c
        ((spec L hl).2.2.2.1 t hs).2 (family.arc L hl) hi hs
  have bounds {L t} (hl : L ∈ I) (hs : t ∈ Icc lo (a L)) :
      ArcTransport T J (φ J) w d r h S (t,L) (N L) B := by
    obtain ⟨stage,force,ord,ret,kr,jets,_⟩ := allL L hl
    obtain ⟨range,ea,_,seed,arc,_,edges⟩ := spec L hl
    exact retained_arc_transport hr.1 r1 ht.1 h1 valid hl cp.le mp.le fp.le kt.le kp.le budget travel c
      stage.self_of_nhds α.2.2 force ord ea range hs ret kr jets arc (fun i hi => (edges i hi t hs).1) (seed t hs).1 (seed t hs).2
  have sectionAt (L) (hl : L ∈ I) : ContDiffWithinAt ℝ 2 y I L ∧ |derivWithin y I L| ≤ B*r^3 := by
    obtain ⟨t,⟨hs,hit⟩,_⟩ := (family.arc L hl).phase
    obtain ⟨g,germ⟩ := selected_section_germ hr.1 hl c family (allL L hl).1
      (fun s hs => ((spec L hl).2.2.2.1 s hs).2) (spec L hl).2.2.1 hs hit
    let j := N L+1
    have sm := reg hl hs (le_refl j)
    have positive := projection_positive (family.arc L hl) (le_refl j) hs sm
    have zero : (q j (t,L)).1 = 0 := by change outward w*_ = 0; rw [hit,mul_zero]
    have sec := section_derivatives g sm positive zero valid.2.1 hl germ
    have est := (bounds hl hs).1 j le_rfl
    change |( _ - phaseSlope (q j) (t,L)*_ )/r^2-referenceSlope J (φ J) (outward w*(q j (t,L)).1)| ≤ B*r at est
    rw [zero,mul_zero,α.1,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos hr.1),div_le_iff₀ (sq_pos_of_pos hr.1)] at est
    refine ⟨sec.1,?_⟩
    rw [sec.2.1]
    exact est.trans_eq (by ring)
  refine ⟨S,e,a,N,y,c,family,α.2.1,fun L hl => (sectionAt L hl).1,?_,?_⟩
  · exact fun L hl => inner_target_cover (family.arc L hl) (family.length_pos L hl).le
      (fun i hi t hs => reg hl hs hi)
  intro L hl
  refine ⟨(sectionAt L hl).2,fun i _ g k => seam_target_jet c (allL L hl).1 (spec L hl).2.2.1
    (family.endpoint L hl) i g k,?_⟩
  intro t hs
  refine ⟨((spec L hl).2.2.2.1 t hs).1,bounds hl hs,?_⟩
  intro i hi
  have smooth := reg hl hs hi
  have pos := projection_positive (family.arc L hl) hi hs smooth
  refine ⟨target_chart smooth pos,fun g => ⟨?_,?_⟩⟩
  · have hd : derivWithin (innerExcess J (φ J) w r g.height ((q i (t,L)).1/r)) I L =
        detuningColumn J (φ J) w r g :=
      (innerExcess_derivative hr.1 g smooth).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
    change |derivWithin (innerExcess J (φ J) w r g.height ((q i (t,L)).1/r)) I L| ≤ B*r
    rw [hd,← phaseDetuning_eq g smooth pos]
    exact (bounds hl hs).1 i hi
  · obtain ⟨range,_,_,seed,arc,_,edges⟩ := spec L hl
    have smoothφ (j) (hj : j ≤ N L+1) : ContDiffAt ℝ 2 (φ J) (point T J (φ J) w d r h S j (t,L)).1 := by
      cases j with
      | zero => exact (seed t hs).2
      | succ j => exact (edges j (by omega) t hs).1.target_curve
    have zz := retained_spatial_curvature hr.1 r1 ht.1.le ep₂.le cp.le bp₂.le regS hessS arc range.1 hs
      (allL L hl).1.self_of_nhds (fun j hj => reg hl hs hj) smoothφ
      (fun j hj => (edges j hj t hs).2) (bounds hl hs) i hi g
    refine ⟨zz,fun gr => ?_⟩
    exact centered_spatial_estimate
      (inner_spatial_curvature hr.1 g smooth (smoothφ i hi) pos).2.2.2 zz gr

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

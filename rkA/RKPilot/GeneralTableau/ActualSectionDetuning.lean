module
public import RKPilot.GeneralTableau.BridgeDetuningSelection
public import RKPilot.GeneralTableau.BridgeDetuningSeam
public import RKPilot.GeneralTableau.BridgeDetuningCentered

/-! Detuning derivatives of the selected physical section ordinate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit InnerProjection CollarDetuning
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

/-- The two derivatives of the selected height on the closed interval,
including either face and either representation of a seam. -/
theorem section_derivatives {q : Plane → Plane} {t L lo hi : ℝ} {y : ℝ → ℝ}
    (g : TargetChart q (t,L)) (reg : ContDiffAt ℝ 2 q (t,L))
    (pos : 0 < (fderiv ℝ q (t,L) (1,0)).1) (zero : (q (t,L)).1 = 0)
    (width : lo < hi) (hl : L ∈ Icc lo hi)
    (eq : y =ᶠ[𝓝[Icc lo hi] L] fun l => g.height (0,l)) :
    let I := Icc lo hi
    let A := fderiv ℝ q (t,L)
    let v := A (1,0)
    let β := A (0,1)
    let u : Plane := (-β.1/v.1,1)
    let s := secondVariation q (t,L) u u
    ContDiffWithinAt ℝ 2 y I L ∧ derivWithin y I L = β.2-(v.2/v.1)*β.1 ∧
      derivWithin (derivWithin y I) I L = s.2-(v.2/v.1)*s.1 := by
  let c := target q (t,L)
  let A := fderiv ℝ q (t,L)
  let v := A (1,0)
  let β := A (0,1)
  let u : Plane := (-β.1/v.1,1)
  let dL : Plane := (0,1)
  let I := Icc lo hi
  let line := fun l : ℝ => ((0,l):Plane)
  let f := fun l => g.height (line l)
  have atC : line L = c := Prod.ext zero.symm rfl
  have rg : ContDiffAt ℝ 2 g.height (line L) := atC ▸ g.height_smooth reg
  have cols := g.columns reg pos
  have dl (l : ℝ) : HasDerivAt line dL l := (hasDerivAt_const l 0).prodMk (hasDerivAt_id' l)
  have regF : ContDiffAt ℝ 2 f L := rg.comp (f := line) L (contDiffAt_const.prodMk contDiffAt_id)
  have uni := uniqueDiffOn_Icc width
  have inc : derivWithin y I =ᶠ[𝓝[I] L] fun l => fderiv ℝ g.height (line l) dL := by
    apply eq.derivWithin.trans
    filter_upwards [self_mem_nhdsWithin,(dl L).continuousAt.tendsto.eventually
      (rg.eventually (by decide)) |>.filter_mono nhdsWithin_le_nhds] with l hI hgl
    exact ((hgl.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt l (dl l)).hasDerivWithinAt.derivWithin (uni l hI)
  have jet := (rg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have second : HasDerivAt (fun l => fderiv ℝ g.height (line l) dL)
      (fderiv ℝ (fderiv ℝ g.height) (line L) dL dL) L :=
    (ContinuousLinearMap.apply ℝ ℝ dL).hasFDerivAt.comp_hasDerivAt L
    (jet.hasFDerivAt.comp_hasDerivAt L (dl L))
  have ordinate : (A u).1 = 0 := by
    have add : u = (-β.1/v.1) • ((1,0):Plane)+(0,1) := by ext <;> simp [u]
    rw [add,map_add,map_smul]
    change (-β.1/v.1)*v.1+β.1 = 0
    rw [div_mul_cancel₀ _ pos.ne',neg_add_cancel]
  have slot : ((A u).1,u.2) = dL := Prod.ext ordinate rfl
  have curv := g.hessian reg u u
  change secondVariation g.height c ((A u).1,u.2) ((A u).1,u.2) = _ at curv
  rw [slot] at curv
  dsimp only
  refine ⟨regF.contDiffWithinAt.congr_of_eventuallyEq_of_mem eq hl,?_,?_⟩
  · rw [inc.eq_of_nhdsWithin hl,atC]
    exact cols.2.trans (by rw [cols.1])
  · rw [inc.derivWithin_eq_of_mem hl,second.hasDerivWithinAt.derivWithin (uni L hl)]
    rw [atC,← SecondVariation.apply_eq,curv,cols.1]

theorem retained_step {n N i : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d r h L ℓ a t C F₁ : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
    (stage : BranchRegular T J U w d (r^2) h L) (c : CollarChoice T J φ U w d r h ℓ S e)
    (curve : ContDiffAt ℝ 2 φ (outward w*t)) (arc : SectionArc T J φ U w d r h L C S a N)
    (hi : i ≤ N) (ht : t ∈ Icc (3*U.δ/4) a)
    (domain : EdgeDomain J φ U w (r^2) L (point T J φ w d r h S i (t,L)) (point T J φ w d r h S (i+1) (t,L)))
    (rp : 0 < r) (width : U.Llo < U.Lhi) (hl : L ∈ Icc U.Llo U.Lhi) (force : ForcingOnTube T J φ U w d r h L F₁)
    (g : TargetChart (phaseImage T J φ w d r h S i) (t,L)) (k : TargetChart (phaseImage T J φ w d r h S (i+1)) (t,L)) :
    CellTransport (cell T J w d (r^2) h) g k ∧ CenteredTransport T J φ w d r h F₁ g k := by
  have tr := actual_fixed_target_step stage c curve arc hi ht g k
  have signed (j) : outward w*(phaseImage T J φ w d r h S j (t,L)).1 = (point T J φ w d r h S j (t,L)).1 := by
    change outward w*(outward w*_) = _
    cases w <;> simp [outward]
  have smooth := cell_smooth (i := i) (b := (t,L)) (stage _ _ ((arc.edge i hi t ht _).mpr rfl)).2
  refine ⟨tr,centered_transport g k (image_succ i (t,L)) tr (smooth.differentiableAt (by decide))
    ?_ rp width hl force domain.source ?_⟩
  · rw [signed]; exact domain.target_curve.differentiableAt (by decide)
  · dsimp only; rw [signed]; exact domain.tube

/-- The physical ordinate has two detuning derivatives on the closed
interval. Its value and derivatives refer to the parent’s unique zero
phase. The entrance bounds concern the same graph. -/
theorem uniform_actual_section_detuning {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∃ F₁ > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e a N y,
        let T := F.atParam θ
        let I := Icc U.Llo U.Lhi
        CollarChoice T J (φ J) U w d r h ℓ S e ∧ SectionFamily T J (φ J) U w d r h C S e a N y ∧
        (∀ L ∈ I, ForcingOnTube T J (φ J) U w d r h L F₁) ∧
        ContDiffOn ℝ 2 y I ∧
        (∀ L ∈ I, ∀ i ≤ N L,
          ∀ (g : TargetChart (phaseImage T J (φ J) w d r h S i) (3*U.δ/4,L))
            (k : TargetChart (phaseImage T J (φ J) w d r h S (i+1)) (a L,L)), TargetSeam g k) ∧
        ∀ L ∈ I, ∀ t ∈ Icc (3*U.δ/4) (a L),
          EntranceJet J (φ J) S (outward w*t) L (r^2) K ∧
          (∀ i ≤ N L+1, let q := phaseImage T J (φ J) w d r h S i
            ContDiffAt ℝ 2 q (t,L) ∧ 0 < (fderiv ℝ q (t,L) (1,0)).1 ∧ Nonempty (TargetChart q (t,L))) ∧
          (∀ i ≤ N L, ∀ (g : TargetChart (phaseImage T J (φ J) w d r h S i) (t,L))
            (k : TargetChart (phaseImage T J (φ J) w d r h S (i+1)) (t,L)),
            CellTransport (cell T J w d (r^2) h) g k ∧ CenteredTransport T J (φ J) w d r h F₁ g k) ∧
          ((arcPoint T J (φ J) w d r h L S (N L+1) t).1 = 0 →
            let q := phaseImage T J (φ J) w d r h S (N L+1)
            let A := fderiv ℝ q (t,L)
            let v := A (1,0)
            let β := A (0,1)
            let u : Plane := (-β.1/v.1,1)
            let s := secondVariation q (t,L) u u
            derivWithin y I L = β.2-(v.2/v.1)*β.1 ∧
              derivWithin (derivWithin y I) I L = s.2-(v.2/v.1)*s.1) := by
  classical
  obtain ⟨R,rp,H,hp,K,kp,C,cp,F₁,fp,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,selection⟩ :=
    uniform_bridge_data hΩ hn F CW A₀ ℓ₀
  refine ⟨R,rp,H,hp,K,kp,C,cp,F₁,fp,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,?_⟩
  intro J hJ w θ r hr h hh
  obtain ⟨S,e,c,sel⟩ := selection J hJ w θ r hr h hh
  let I := Icc U.Llo U.Lhi
  let T := F.atParam θ
  let lo := 3*U.δ/4
  have data (l : ℝ) : ∃ a N y, l ∈ I → inward w e l a = lo ∧ lo < a ∧ base w l a ∈ normalBase U w ∧
      (∀ t ∈ Icc lo a, EntranceJet J (φ J) S (outward w*t) l (r^2) K ∧ ContDiffAt ℝ 2 (φ J) (outward w*t)) ∧
      SectionArc T J (φ J) U w d r h l C S a N ∧
      (∃ i ≤ N+1, ∃ t ∈ Icc lo a, point T J (φ J) w d r h S i (t,l) = (0,y)) ∧
      ∀ i ≤ N, ∀ t ∈ Icc lo a, EdgeDomain J (φ J) U w (r^2) l
        (point T J (φ J) w d r h S i (t,l)) (point T J (φ J) w d r h S (i+1) (t,l)) := by
    by_cases hl : l ∈ I
    · obtain ⟨_,_,_,a,ha,ea,baseA,seed,N,_,arc,tube⟩ := sel l hl
      obtain ⟨y,hy,_⟩ := arc.sectionValue
      exact ⟨a,N,y,fun _ => ⟨ea,ha.1,baseA,seed,arc,hy,tube⟩⟩
    · exact ⟨0,0,0,fun hin => (hl hin).elim⟩
  choose a N y family using data
  have f : SectionFamily T J (φ J) U w d r h C S e a N y :=
    ⟨fun l hl => (family l hl).1,fun l hl => (family l hl).2.1,fun l hl => (sel l hl).2.2.1,
      fun l hl => (family l hl).2.2.2.2.1,fun l hl => (family l hl).2.2.2.2.2.1⟩
  have derivs {L t} (hl : L ∈ I) (ht : t ∈ Icc lo (a L)) (zero : (point T J (φ J) w d r h S (N L+1) (t,L)).1 = 0) :=
    fun (g : TargetChart (phaseImage T J (φ J) w d r h S (N L+1)) (t,L))
      (eq : y =ᶠ[𝓝[I] L] fun l => g.height (0,l)) =>
      let rg := image_regular (sel L hl).1.self_of_nhds c ((family L hl).2.2.2.1 t ht).2 (f.arc L hl) le_rfl ht
      section_derivatives g rg (projection_positive (f.arc L hl) le_rfl ht rg)
        (show (phaseImage T J (φ J) w d r h S (N L+1) (t,L)).1 = 0 by change outward w * _ = 0; rw [zero,mul_zero])
        valid.2.1 hl eq
  have germ {L t} (hl : L ∈ I) (ht : t ∈ Icc lo (a L)) := selected_section_germ hr.1 hl c f (sel L hl).1
    (fun u hu => ((family L hl).2.2.2.1 u hu).2) (family L hl).2.2.1 ht
  refine ⟨S,e,a,N,y,c,f,fun l hl => (sel l hl).2.1,?_,?_,?_⟩
  · intro L hl
    obtain ⟨t,⟨ht,zero⟩,_⟩ := (f.arc L hl).phase
    obtain ⟨g,eq⟩ := germ hl ht zero
    exact (derivs hl ht zero g eq).1
  · intro L hl i _ g k
    exact seam_target_jet c (sel L hl).1 (family L hl).2.2.1 (f.endpoint L hl) i g k
  · intro L hl t ht
    refine ⟨((family L hl).2.2.2.1 t ht).1,?_,?_,?_⟩
    · intro i hi
      have rg := image_regular (sel L hl).1.self_of_nhds c ((family L hl).2.2.2.1 t ht).2 (f.arc L hl) hi ht
      have pos := projection_positive (f.arc L hl) hi ht rg
      exact ⟨rg,pos,target_chart rg pos⟩
    · intro i hi g k
      exact retained_step (sel L hl).1.self_of_nhds c ((family L hl).2.2.2.1 t ht).2 (f.arc L hl)
        hi ht ((family L hl).2.2.2.2.2.2 i hi t ht) hr.1 valid.2.1 hl (sel L hl).2.1 g k
    · intro zero
      obtain ⟨g,eq⟩ := germ hl ht zero
      exact (derivs hl ht zero g eq).2

/-- The two physical heights and their signed difference on one closed
detuning interval, for the same datum, tableau, radius and step. -/
theorem uniform_two_section_heights {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ y : Wing → ℝ → ℝ,
        let I := Icc U.Llo U.Lhi
        let Δ := y .repelling-y .attracting
        (∀ w, (∃ S e a N, CollarChoice (F.atParam θ) J (φ J) U w d r h ℓ S e ∧
          SectionFamily (F.atParam θ) J (φ J) U w d r h C S e a N (y w)) ∧ ContDiffOn ℝ 2 (y w) I) ∧
        ContDiffOn ℝ 2 Δ I ∧ ∀ L ∈ I,
          derivWithin Δ I L = derivWithin (y .repelling) I L-derivWithin (y .attracting) I L ∧
          derivWithin (derivWithin Δ I) I L = derivWithin (derivWithin (y .repelling) I) I L-
            derivWithin (derivWithin (y .attracting) I) I L := by
  classical
  obtain ⟨R,rp,H,hp,_,_,C,cp,_,_,ℓ,lp,U,φ,d,dp,valid,region,crit,win,_,select⟩ :=
    uniform_actual_section_detuning hΩ hn F CW A₀ ℓ₀
  refine ⟨R,rp,H,hp,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,win,?_⟩
  intro J hJ θ r hr h hh
  choose S e a N y spec using fun w => select J hJ w θ r hr h hh
  let I := Icc U.Llo U.Lhi
  have reg (w) : ContDiffOn ℝ 2 (y w) I := (spec w).2.2.2.1
  have first : EqOn (derivWithin (y .repelling-y .attracting) I)
      (derivWithin (y .repelling) I-derivWithin (y .attracting) I) I :=
    fun L hl => derivWithin_sub ((reg _).differentiableOn (by decide) L hl)
      ((reg _).differentiableOn (by decide) L hl)
  have der (w) := (reg w).derivWithin (m := 1) (uniqueDiffOn_Icc valid.2.1) (by decide)
  refine ⟨y,fun w => ⟨⟨S w,e w,a w,N w,(spec w).1,(spec w).2.1⟩,reg w⟩,(reg _).sub (reg _),?_⟩
  intro L hl
  exact ⟨first hl,(derivWithin_congr first (first hl)).trans
    (derivWithin_sub ((der _).differentiableOn (by decide) L hl) ((der _).differentiableOn (by decide) L hl))⟩

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

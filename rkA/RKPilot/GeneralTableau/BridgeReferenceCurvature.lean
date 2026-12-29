module
public import RKPilot.GeneralTableau.ReferenceCriticalJets
public import RKPilot.GeneralTableau.BridgeReferenceRegular
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.InnerReference

/-! Uniform curvature of the continued physical reference in (S2.4).
The bound is in the physical x coordinate, before scaling to the bridge. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Metric Physical ReferenceJets
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ ψ : ℝ → ℝ}

private abbrev ReferenceArgs := (Plane × Plane) × Plane

private def referenceFormula (p : ReferenceArgs) : ℝ :=
  (p.1.1.1/p.1.1.2-p.1.2.1-p.2.2*p.1.2.2)/p.2.1

/-- The fixed rational reference formula has uniformly bounded jets on a
compact set with the stated margins on both denominators. -/
private theorem formula_jets {C : ℝ} :
    ∃ M ≥ (1:ℝ), ∀ p : ReferenceArgs, ‖p‖ ≤ C → 1 ≤ |p.1.1.2| → 1/2 ≤ |p.2.1| →
      JetBound (𝕜 := ℝ) 2 M referenceFormula p := by
  let K := closedBall (0:ReferenceArgs) C ∩
    ({p : ReferenceArgs | 1 ≤ |p.1.1.2|} ∩ {p : ReferenceArgs | 1/2 ≤ |p.2.1|})
  have kc : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const (continuous_snd.comp (continuous_fst.comp continuous_fst)).abs).inter
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd).abs))
  obtain ⟨M,m1,jets⟩ := compact_jet_bound (𝕜 := ℝ) (f := referenceFormula) kc
    (fun p hp => by
      have qn : p.1.1.2 ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hp.2.1)
      have cn : p.2.1 ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hp.2.2)
      unfold referenceFormula
      fun_prop (disch := assumption)) 2
  exact ⟨M,m1,fun p hp hq hc => jets p ⟨mem_closedBall_zero_iff.mpr hp,hq,hc⟩⟩

set_option maxHeartbeats 1000000 in
/-- The uniform critical/reference construction supplies a full physical
C² bound on the entire open double interval, with the detuning in a
fixed bounded window. The reference is the continued one, not the
uncorrected quotient with a default value at the fold. -/
theorem uniform_reference_curvature (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    {a K δ M : ℝ} {ψ : Data ρ → ℝ → ℝ} (box : FieldBox Ω ρ G a K (1/128))
    (δp : 0 < δ) (room : 3*δ < a/2) (mp : 0 ≤ M)
    (curves : ∀ J ∈ G,
      (ψ J 0 = 0 ∧ ∀ x, |x| ≤ 3*δ →
        |ψ J x| ≤ a/4 ∧ (parts J 0 0 (x,ψ J x)).1 = 0 ∧
        ContDiffAt ℝ ω (ψ J) x ∧ |deriv (ψ J) x-2*x| ≤ δ/8) ∧
      InnerReference.Bounds J (ψ J) (2*δ) M)
    (W : ℝ) :
    ∃ KΓ ≥ (1:ℝ), ∀ J ∈ G,
      (∀ l, Tendsto (fun x => collarGamma J (ψ J) (x,l)) (𝓝[≠] (0:ℝ))
        (𝓝 (continuedReference J (ψ J) 0 l))) ∧
      ∀ x L, |x| < 2*δ → |L| ≤ W →
        JetBound (𝕜 := ℝ) 2 KΓ (fun s => continuedReference J (ψ J) s L) x := by
  obtain ⟨D,d1,rate⟩ := uniform_rate_jets hΩ hn box 4
  have ap := box.radius_pos
  have point (J) (hj : J ∈ G) (x) (hx : |x| < 2*δ) :
      ‖criticalPoint (ψ J) x‖ ≤ a/2 :=
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨by change |x| ≤ a/2; linarith only [hx,room,δp],
      ((curves J hj).1.2 x (by linarith only [hx,δp])).1.trans (by linarith)⟩,
      by change ‖(0:Plane)‖ ≤ a/2; rw [norm_zero]; positivity⟩
  have field (J) (hj : J ∈ G) (x) (hx : |x| < 2*δ) := rate J hj _ (point J hj x hx)
  have curve (J) (hj : J ∈ G) (x) (hx : |x| < 2*δ) :
      ContDiffAt ℝ ω (ψ J) x ∧ ‖criticalPoint (ψ J) x‖ ≤ 1 ∧
        (parts J 0 0 (x,ψ J x)).1 = 0 := by
    have g := (curves J hj).1.2 x (by linarith only [hx,δp])
    exact ⟨g.2.2.1,(point J hj x hx).trans (by linarith only [box.radius_le_one]),g.2.1⟩
  have vertical (J) (hj : J ∈ G) (x) (hx : |x| < 2*δ) :
      1/2 ≤ |rateColumn ((0,1),0) (fderiv ℝ (physicalRates J) (criticalPoint (ψ J) x))| := by
    rw [← (reference_columns ((field J hj x hx).regular.differentiableAt (by decide))).2.2]
    have b := ((curves J hj).2.vertical x hx.le).2
    exact (show 1/2 ≤ -InnerReference.transverse J (ψ J) x by linarith only [b]).trans (neg_le_abs _)
  obtain ⟨C,c1,shape⟩ := uniform_critical_jets curve vertical 4 field
  let A := max 1 ((3:ℕ).factorial*D*C^3)
  let B := max A (max C W)
  have b1 : 1 ≤ B := (le_max_left 1 _).trans (le_max_left ..)
  have ab : A ≤ B := le_max_left ..
  have cb : C ≤ B := (le_max_left ..).trans (le_max_right ..)
  have wb : W ≤ B := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨P,p1,op⟩ := formula_jets (C := B)
  refine ⟨max 1 ((2:ℕ).factorial*P*B^2),le_max_left ..,?_⟩
  intro J hj
  let φ := ψ J
  let q := fun t => (parts J 0 0 (t,φ t)).2
  let m := deriv φ
  let jac := fderiv ℝ (physicalRates J) ∘ criticalPoint φ
  let col := fun v : RateArgs => rateColumn v ∘ jac
  let args := fun (l : ℝ) (s : ℝ) =>
    (((dslope q 0 s,dslope m 0 s),(col (0,(1,0)) s,col (0,(0,1)) s)),(col ((0,1),0) s,l))
  have cq (s : ℝ) (hs : |s| < 2*δ) : JetBound (𝕜 := ℝ) 3 C (criticalPoint φ) s :=
    critical_point_jet c1 ((norm_fst_le ((s,φ s):Plane)).trans
      ((norm_fst_le (criticalPoint φ s)).trans ((curve J hj s hs).2.1.trans c1)))
      ((shape J hj s hs).mono (by decide) le_rfl)
  have slowJet (s) (hs : |s| < 2*δ) : JetBound (𝕜 := ℝ) 3 B q s := by
    have b := ((field J hj s hs).mono (m := 3) (by decide) le_rfl).comp (cq s hs) c1
    exact (b.map (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro p; simpa using norm_snd_le p))).mono le_rfl
      ((le_max_right ..).trans ab)
  have mJet (s) (hs : |s| < 2*δ) : JetBound (𝕜 := ℝ) 3 B m s :=
    ((shape J hj s hs).deriv).mono le_rfl cb
  have columnJet (v : RateArgs) (hv : ‖v‖ ≤ 1) (s) (hs : |s| < 2*δ) :
      JetBound (𝕜 := ℝ) 2 B (col v) s :=
    (((field J hj s hs).fderiv.comp (cq s hs) c1).map (rateColumn v) (rateColumn_norm hv)).mono
      (by decide) ((le_max_right ..).trans ab)
  have zeroInside : |(0:ℝ)| < 2*δ := by simp [δp]
  have pzero : criticalPoint φ 0 = 0 := by simp [criticalPoint,φ,(curves J hj).1.1]
  have reg0 : DifferentiableAt ℝ (physicalRates J) 0 := pzero ▸ (field J hj 0 zeroInside).regular.differentiableAt (by decide)
  have q0 : q 0 = 0 := by
    change (parts J 0 0 (0,ψ J 0)).2 = 0
    rw [(curves J hj).1.1]
    exact (slow_axis_jet hn hj (fun i => by simpa using (hΩ i).1.trans (hΩ i).2) reg0).1
  have m0 : m 0 = 0 := by
    have law := critical_deriv_formula (J := J) (φ := φ) (x := 0)
      ((curve J hj 0 zeroInside).1.differentiableAt (by decide))
      ((field J hj 0 zeroInside).regular.differentiableAt (by decide))
      (by filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds zeroInside] with s hs
          using (curve J hj s hs).2.2)
      (abs_pos.mp (by linarith only [vertical J hj 0 zeroInside]))
    change deriv φ 0 = 0
    rw [law,pzero,rateColumn_apply,
      InnerReference.horizontal_jet hΩ hn hj reg0,neg_zero,zero_div]
  have limit (l : ℝ) : Tendsto (fun s => collarGamma J φ (s,l)) (𝓝[≠] (0:ℝ))
      (𝓝 (continuedReference J φ 0 l)) :=
    continuedReference_limit (curves J hj).2 (by positivity) mp
      ((curve J hj 0 zeroInside).1.continuousAt) ((field J hj 0 zeroInside).regular.of_le (by decide)) l
  have denominator (s) (hs : |s| < 2*δ) : 1 ≤ dslope m 0 s := by
    have punct (t) (ht : |t| < 2*δ) (nt : t ≠ 0) : 1 ≤ dslope m 0 t := by
      rw [dslope_of_ne _ nt,slope_def_field,m0,sub_zero,sub_zero]
      exact ((curves J hj).2.slope t ht.le nt).1
    by_cases nz : s = 0
    · subst s
      apply ge_of_tendsto (x := 𝓝[≠] (0:ℝ))
        (((mJet 0 hs).regular.analyticAt.dslope 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have near : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), |t| < 2*δ :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const hs
      filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds]
        with t nt ht using punct t ht nt
    · exact punct s hs nz
  have formulaJet (l) (hl : |l| ≤ W) (s) (hs : |s| < 2*δ) :
      JetBound (𝕜 := ℝ) 2 (max 1 ((2:ℕ).factorial*P*B^2)) (referenceFormula ∘ args l) s := by
    have qj := divided_jet hs slowJet
    have mj := divided_jet hs mJet
    have aj := columnJet (0,(1,0)) (by norm_num [Prod.norm_def]) s hs
    have bj := columnJet (0,(0,1)) (by norm_num [Prod.norm_def]) s hs
    have cj := columnJet ((0,1),0) (by norm_num [Prod.norm_def]) s hs
    have lj := JetBound.const (𝕜 := ℝ) (E := ℝ) l (by simpa using hl.trans wb) 2 s
    have jargs : JetBound (𝕜 := ℝ) 2 B (args l) s :=
      ((qj.prodMk mj).prodMk (aj.prodMk bj)).prodMk (cj.prodMk lj)
    have oj := op (args l s) jargs.value
      ((denominator s hs).trans (le_abs_self _)) (vertical J hj s hs)
    exact ((oj.comp (f := args l) (x := s) jargs b1)).mono le_rfl (le_max_right ..)
  have punct (s l : ℝ) (hs : |s| < 2*δ) (nz : s ≠ 0) :
      collarGamma J φ (s,l) = (referenceFormula ∘ args l) s := by
    have Q : dslope q 0 s / dslope m 0 s = q s/m s := by
      rw [dslope_of_ne _ nz,dslope_of_ne _ nz,slope_def_field,slope_def_field,q0,m0,sub_zero,sub_zero,sub_zero,
        div_div_div_cancel_right₀ nz]
    obtain ⟨ha,hb,hc⟩ := reference_columns ((field J hj s hs).regular.differentiableAt (by decide))
    change (q s/m s - _ - l*_)/InnerReference.transverse J φ s =
      (dslope q 0 s / dslope m 0 s-col (0,(1,0)) s-l*col (0,(0,1)) s)/col ((0,1),0) s
    rw [Q,ha,hb,hc]
    rfl
  refine ⟨limit,?_⟩
  intro x l hx hl
  have agree (s : ℝ) (hs : |s| < 2*δ) :
      continuedReference J φ s l = (referenceFormula ∘ args l) s := by
    by_cases nz : s = 0
    · subst s
      apply tendsto_nhds_unique (limit l)
      apply ((formulaJet l hl 0 hs).regular.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      have near : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), |t| < 2*δ :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const hs
      filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds]
        with t nt ht using (punct t l ht nt).symm
    · exact (continuedReference_off_zero nz l).trans (punct s l hs nz)
  apply (formulaJet l hl x hx).congr
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with s hs using agree s hs

/-- The reference on the selected critical curve is the same germ of the
uniform reference, including its unique value obtained by continuation at
zero. Transfer of a physical jet does not change the curve or the graph. -/
theorem continued_reference_germ {δ x L : ℝ} (dp : 0 < δ) (hx : |x| < δ)
    (eq : ∀ s, |s| < δ → φ s = ψ s)
    (limitφ : Tendsto (fun s => collarGamma J φ (s,L)) (𝓝[≠] (0:ℝ))
      (𝓝 (continuedReference J φ 0 L)))
    (limitψ : Tendsto (fun s => collarGamma J ψ (s,L)) (𝓝[≠] (0:ℝ))
      (𝓝 (continuedReference J ψ 0 L))) :
    (fun s => continuedReference J φ s L) =ᶠ[𝓝 x] fun s => continuedReference J ψ s L := by
  have punct (s) (hs : |s| < δ) :
      collarGamma J φ (s,L) = collarGamma J ψ (s,L) := by
    have germ : φ =ᶠ[𝓝 s] ψ := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with t ht using eq t ht
    simp only [collarGamma,eq s hs,germ.deriv_eq]
  have atZero : continuedReference J φ 0 L = continuedReference J ψ 0 L := by
    apply tendsto_nhds_unique limitφ
    apply limitψ.congr'
    have near : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), |t| < δ :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using dp)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds] with s hs using (punct s hs).symm
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with s hs
  by_cases nz : s = 0
  · simpa only [nz] using atZero
  · rw [continuedReference_off_zero nz,continuedReference_off_zero nz,punct s hs]

/-- The ordinary physical second derivative of the continued reference
has a uniform bound, with no radius or step in the estimate. -/
theorem reference_physical_curvature {x L M : ℝ}
    (j : JetBound (𝕜 := ℝ) 2 M (fun s => continuedReference J φ s L) x) :
    |deriv (deriv (fun s => continuedReference J φ s L)) x| ≤ M := by
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,Real.norm_eq_abs] using j.bound 2 le_rfl

/-- Read the same scalar derivative as a second variation. -/
theorem reference_curvature_bound {x L M : ℝ}
    (j : JetBound (𝕜 := ℝ) 2 M (fun s => continuedReference J φ s L) x) :
    |secondVariation (fun s => continuedReference J φ s L) x 1 1| ≤ M := by
  simpa [secondVariation,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Fin.prod_univ_two,iteratedDeriv_succ]
    using reference_physical_curvature j

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

module
public import RKPilot.GeneralTableau.DotUniformShortVariationTower
import all RKPilot.GeneralTableau.MatchedCommonTimeSecondJet
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Metric Filter Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

universe u
/-- An affine slice and a linear readback do not increase positive jets
when their linear parts are contractions. -/
theorem affine_slice_positive_jet {X Y Z W : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Y → Z} {S : Set Y} (op : IsOpen S) {a : Y} {L : X→L[ℝ] Y} {P : Z→L[ℝ] W}
    (l : ‖L‖≤1) (p : ‖P‖≤1) {x : X} (hx : L x+a∈S) {n : ℕ}
    (reg : ContDiffOn ℝ (↑n:ℕ∞ω) f S) {k : ℕ} (hk : k≤n) :
    ‖iteratedFDeriv ℝ k (fun z=>P (f (L z+a))) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x+a)‖ := by
  let f' := fun y : Y=> P (f (y+a))
  let S' := (fun y : Y=>y+a) ⁻¹' S
  have op' : IsOpen S' := op.preimage (continuous_id.add continuous_const)
  have opL : IsOpen (L ⁻¹' S') := op'.preimage L.continuous
  have hx' : L x∈S' := hx
  have smooth : ContDiffOn ℝ (↑n:ℕ∞ω) f' S' :=
    (P.contDiff.contDiffOn.comp reg (mapsTo_univ ..)).comp
      (contDiff_id.add contDiff_const).contDiffOn (fun _ h=>h)
  have hi : (k:ℕ∞ω)≤(n:ℕ∞ω) := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (f' ∘ L) x‖≤_
  rw [←iteratedFDerivWithin_of_isOpen k opL hx',
    L.iteratedFDerivWithin_comp_right smooth op'.uniqueDiffOn opL.uniqueDiffOn hx' hi,
    iteratedFDerivWithin_of_isOpen k op' hx']
  have b := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k f' (L x)) (fun _=>L)
  have ps : (∏ _ : Fin k, ‖L‖)≤1 := by
    simpa using (pow_le_one₀ (norm_nonneg L) l : ‖L‖^k≤1)
  refine (b.trans (mul_le_of_le_one_right (norm_nonneg _) ps)).trans ?_
  change ‖iteratedFDeriv ℝ k (fun z=> (P ∘ f) (z+a)) (L x)‖≤_
  rw [iteratedFDeriv_comp_add_right]
  exact (P.norm_iteratedFDeriv_comp_left ((reg _ hx).contDiffAt (op.mem_nhds hx)) hi).trans
    (mul_le_of_le_one_left (norm_nonneg _) p)

/-- Read one extra derivative from the same actual variational path.
Induction changes the state space but never replaces the physical
time map. The horizon is fixed by the finite budget before the
fields, paths, radii, or initial points are quantified. -/
theorem uniform_short_time_positive_jets (n : ℕ) :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      (K : ℝ), 1≤K → ∃ H>0, ∃ C≥1,
      ∀ {G : X→X} {g : X→ℝ→X} {O : Set X} {h : ℝ},
      0<h → h≤H → IsOpen O → ContDiff ℝ (↑(n+1):ℕ∞ω) G →
      (∀ p∈O,g p 0=p) →
      (∀ p∈O, ∀ t∈Icc (-h) h, HasDerivWithinAt (g p) (G (g p t)) (Icc (-h) h) t) →
      (∀ p∈O, ∀ t∈Icc (-h) h, FiniteJetBound (n+1) K G (g p t)) →
      (∀ p∈O, ∃ L≥0, ∀ᶠ q in 𝓝 p, ∀ t∈Icc (-h) h, ‖g q t-g p t‖≤L*‖q-p‖) →
      ContDiffOn ℝ (↑n:ℕ∞ω) (fun q=>g q h) O ∧
        (∀ p∈O, ∀ k, 1≤k → k≤n → ‖iteratedFDeriv ℝ k (fun q=>g q h) p‖≤C) := by
  induction n with
  | zero =>
    intro X _ _ _ K K1
    refine ⟨1,zero_lt_one,1,le_rfl,?_⟩
    intro G g O h hp hH op reg initial rate jet lip
    refine ⟨?_,fun _ _ _ a b=>False.elim (by omega)⟩
    rw [Nat.cast_zero,contDiffOn_zero]
    intro p ps
    obtain ⟨L,L0,near⟩ := lip p ps
    have ht : h∈Icc (-h) h := ⟨by linarith,le_rfl⟩
    apply ContinuousAt.continuousWithinAt
    apply Metric.continuousAt_iff'.mpr
    intro ε ep
    have ct : ContinuousAt (fun q : X=>L*‖q-p‖) p := by fun_prop
    have le := ct.eventually_lt (continuousAt_const (y:=ε)) (show L*‖p-p‖<ε by simpa using ep)
    filter_upwards [near,le] with q hq l
    simpa only [dist_eq_norm] using (hq h ht).trans_lt l
  | succ n IH =>
    intro X _ _ _ K K1
    let E := X→L[ℝ] X
    let Y := VariationState X
    let _ : ProperSpace X := FiniteDimensional.proper ℝ X
    obtain ⟨J,J1,jets⟩ := variationLift_jet_budget X (n+1) K K1
    obtain ⟨T,Tp,C,C1,boot⟩ := IH Y J J1
    let H := min T (1/(2*K))
    have Kp : 0<K := zero_lt_one.trans_le K1
    refine ⟨H,lt_min Tp (by positivity),max 2 C,by norm_num [le_max_iff],?_⟩
    intro G g O h hp hH op reg initial rate jet lip
    have hT : h≤T := hH.trans (min_le_left ..)
    have small : 2*h*K≤1 := by
      have hh := (le_div_iff₀ (show 0<2*K by positivity)).mp (hH.trans (min_le_right ..))
      linarith only [hh]
    have G2 : ContDiff ℝ 2 G := reg.of_le (by exact_mod_cast (show 2≤n+1+1 by omega))
    obtain ⟨v,v0,vd,vbd,vread,vlip⟩ := short_actual_variations hp K1 small op G2 initial rate
      (fun p ps t ht=>by rw [←norm_iteratedFDeriv_one]; exact (jet p ps t ht).bound 1 (by omega)) lip
    let I := Icc (-h) h
    let O' := O ×ˢ ball (0:E) 2
    let g' := fun q : Y=>fun t=>(g q.1 t,(v q.1 t).comp q.2)
    let D := ContinuousLinearMap.id ℝ X
    have op' : IsOpen O' := op.prod isOpen_ball
    have ini (q : Y) (qs : q∈O') : g' q 0=q := by
      change (g q.1 0,(v q.1 0).comp q.2)=q
      rw [initial q.1 qs.1,v0 q.1 qs.1,ContinuousLinearMap.id_comp]
    have ode (q : Y) (qs : q∈O') (t : ℝ) (ht : t∈I) :
        HasDerivWithinAt (g' q) (variationLift G (g' q t)) I t := by
      have a := (vd q.1 qs.1 t ht).clm_comp (hasDerivWithinAt_const t I q.2)
      rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_zero,add_zero] at a
      exact (rate q.1 qs.1 t ht).prodMk a
    have reg' : ContDiff ℝ (↑(n+1):ℕ∞ω) (variationLift G) :=
      variationLift_contDiff reg
    have je (q : Y) (qs : q∈O') (t : ℝ) (ht : t∈I) :
        FiniteJetBound (n+1) J (variationLift G) (g' q t) := by
      have V4 : ‖(g' q t).2‖≤4 := (ContinuousLinearMap.opNorm_comp_le ..).trans
        ((mul_le_mul (vbd q.1 qs.1 t ht) (mem_ball_zero_iff.mp qs.2).le
          (norm_nonneg _) zero_le_two).trans_eq (by norm_num))
      exact jets reg (jet q.1 qs.1 t ht) V4
    have li (q : Y) (qs : q∈O') :
        ∃ C≥0, ∀ᶠ p in 𝓝 q, ∀ t∈I, ‖g' p t-g' q t‖≤C*‖p-q‖ := by
      obtain ⟨L,L0,nearG⟩ := lip q.1 qs.1
      obtain ⟨C,C0,nearV⟩ := vlip q.1 qs.1
      refine ⟨max L (2*C+2),by positivity,?_⟩
      filter_upwards [op'.mem_nhds qs,
        (continuous_fst.continuousAt (x:=q)).tendsto.eventually nearG,
        (continuous_fst.continuousAt (x:=q)).tendsto.eventually nearV] with p ps hg hv
      intro t ht
      change ‖(g p.1 t-g q.1 t,(v p.1 t).comp p.2-(v q.1 t).comp q.2)‖≤_
      rw [norm_prod_le_iff]
      have hP := norm_fst_le (p-q)
      have hQ := norm_snd_le (p-q)
      refine ⟨(hg t ht).trans (mul_le_mul (le_max_left ..) hP (norm_nonneg _) (by positivity)),?_⟩
      have eq : (v p.1 t).comp p.2-(v q.1 t).comp q.2=
          (v p.1 t-v q.1 t).comp q.2+(v p.1 t).comp (p.2-q.2) := by
        rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
        abel
      rw [eq]
      have b := (ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_mul ((hv t ht).trans (mul_le_mul_of_nonneg_left hP C0))
          (mem_ball_zero_iff.mp qs.2).le (norm_nonneg _) (by positivity))
      have e := (ContinuousLinearMap.opNorm_comp_le (v p.1 t) (p.2-q.2)).trans
        (mul_le_mul (vbd p.1 ps.1 t ht) hQ (norm_nonneg _) zero_le_two)
      exact (norm_add_le ..).trans ((add_le_add b e).trans
        ((show C*‖p-q‖*2+2*‖p-q‖=(2*C+2)*‖p-q‖ by ring).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))))
    have ⟨allReg, allBound⟩ := boot hp hT op' reg' ini ode je li
    have tmap := allReg.snd
    have hD : D∈ball (0:E) 2 :=
      mem_ball_zero_iff.mpr (ContinuousLinearMap.norm_id_le.trans_lt (by norm_num))
    have ht : h∈I := ⟨by linarith,le_rfl⟩
    have read : ContDiffOn ℝ (↑n:ℕ∞ω) (fderiv ℝ (fun q=>g q h)) O := by
      have l : ContDiff ℝ (↑n:ℕ∞ω) (fun p : X=>(p,D)) := contDiff_id.prodMk contDiff_const
      apply (tmap.comp l.contDiffOn (show MapsTo (fun p : X=>(p,D)) O O' from fun p ps=>⟨ps,hD⟩)).congr
      intro p ps
      change fderiv ℝ (fun q=>g q h) p=(v p h).comp D
      rw [(vread p ps h ht).fderiv,ContinuousLinearMap.comp_id]
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
      exact ⟨fun p ps=>(vread p ps h ht).differentiableAt.differentiableWithinAt,by simp,read⟩
    · intro p ps k k1 kn
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      rw [←norm_iteratedFDeriv_fderiv]
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, (vread p ps h ht).fderiv]
        exact (vbd p ps h ht).trans (le_max_left ..)
      | succ j =>
        let L : X→L[ℝ] Y := (ContinuousLinearMap.id ℝ X).prod 0
        let P : Y→L[ℝ] E := ContinuousLinearMap.snd ℝ X E
        let a : Y := (0,D)
        have l : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q=>by
          rw [one_mul]
          change ‖(q,(0:E))‖≤‖q‖
          exact norm_prod_le_iff.mpr ⟨le_rfl,by simp⟩
        have p' : ‖P‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q=>by
          rw [one_mul]
          change ‖q.2‖≤‖q‖
          exact norm_snd_le q
        have eq (q : X) : L q+a=(q,D) := by
          change (q,(0:E))+(0,D)=(q,D)
          rw [Prod.add_def,add_zero,zero_add]
        have mem : L p+a∈O' := by rw [eq]; exact ⟨ps,hD⟩
        have close : fderiv ℝ (fun q=>g q h) =ᶠ[𝓝 p] (fun q=>P (g' (L q+a) h)) := by
          filter_upwards [op.mem_nhds ps] with q qs
          rw [(vread q qs h ht).fderiv,eq]
          change v q h=(v q h).comp D
          rw [ContinuousLinearMap.comp_id]
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ close (j+1)).eq_of_nhds]
        exact (affine_slice_positive_jet op' l p' mem allReg (by omega)).trans
          ((allBound _ mem _ (by omega) (by omega)).trans (le_max_right ..))



/-- The actual selected time map in transverse coordinates is C⁵ on
the whole strict initial normal strip, on one common short time
window. The proof uses the same initial lift, ambient trajectories
and reference graph selected by the retained construction. -/
theorem actual_selected_ambient_time_positive_jets
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B K : ℝ) (B0 : 0≤B) (K0 : 0≤K) (valid : U.valid) :
    ∃ R∈Ioc (0:ℝ) 1, ∃ T>0, ∃ C≥1,
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      r∈Ioc 0 R → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      ∀ {H γ h : ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane},
      0<h → h≤min H T →
      AmbientTimeData w (r^2) c.κ H K γ buf.χ₁ Sf sat g refg →
      let endpoint := fun p : State =>
        let y := g (p.1,p.2+Sf p.1) h
        (y.1,y.2-Sf y.1)
      ContDiffOn ℝ 5 endpoint {p : State | |p.2|<1} ∧
        ∀ p : State, |p.2|<1 → ∀ k, 1≤k → k≤5 → ‖iteratedFDeriv ℝ k endpoint p‖≤C := by
  obtain ⟨R,rR,neg⟩ := actual_retained_reference_negative c buf B B0 valid
  obtain ⟨Q,Q1,data⟩ := actual_retained_transverse_field_uniform_jet c buf B (3/8) 2
    (by norm_num) (by norm_num)
  obtain ⟨T,Tp,C,C1,law⟩ := uniform_short_time_positive_jets 5 State Q Q1
  let T' := min T (1/((1+B)*K+1))
  refine ⟨R,rR,T',lt_min Tp (by positivity),C,C1,?_⟩
  intro ρ F φ r d Sf hr curve ref H γ h sat g refg hp hh flow
  have hH := hh.trans (min_le_left H T')
  have hT := hh.trans ((min_le_right H T').trans (min_le_left ..))
  have small : (1+B)*K*h≤1 := by
    have q := hh.trans ((min_le_right H T').trans (min_le_right T (1/((1+B)*K+1))))
    have e := (le_div_iff₀ (show 0 < (1+B)*K+1 by positivity)).mp q
    nlinarith only [e,hp]
  let V := {p : State | |p.2|<1}
  let I := Icc (-h) h
  let P := fun p : State=>(p.1,p.2+Sf p.1)
  let W := fun p : State=>(p.1,p.2-Sf p.1)
  let q := fun p t=>W (g (P p) t)
  have op : IsOpen V := isOpen_lt continuous_snd.abs continuous_const
  have sr := ref.joint
  have nz := neg hr curve ref
  have h1 : r∈Ioc 0 1 := ⟨hr.1,hr.2.trans rR.2⟩
  have reg := actual_retained_transverse_rate_c6 valid hr.1 curve ref buf (by norm_num) nz
  have budget := data valid h1 curve ref nz
  have stay := retained_ambient_transverse_stay K0 B0 sr flow hp hH small
  have sub (t : ℝ) (ht : t∈I) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,hH,hp],by linarith only [ht.2,hH,hp]⟩
  have tang : ∀ u, buf.χ₁ u≠0 →
       u.1-r^2*u.2+2*u.1*Sf u+r^2*Sf u*axisPartial (1,0) Sf u=0 := by
    intro u hu
    have old : c.χ w u=1 := (c.cut w).plateau u (buf.support₁ u hu).1
    have e := canonical_tapered_reference_axial_formula valid hr.1 curve ref (old.trans_ne one_ne_zero)
    rw [old] at e
    cases w <;> simp only [Wing.sign] at e ⊢
    · linear_combination e
    · linear_combination -e
  refine law (g:=q) hp hT op reg (fun p _=>?_) (fun p ps t ht=>?_)
    (fun p ps t ht=>(budget _ (stay p (show |p.2|<1 from ps).le t ht)).2.2) (fun p _=>?_)
  · dsimp [q]
    rw [flow.short.initial]
    simp [P,W]
  · have ini : P p∈normalStrip Sf := by
      change |p.2+Sf p.1-Sf p.1|≤1
      rw [add_sub_cancel_right]
      exact (show |p.2|<1 from ps).le
    exact (completed_transverse_path tang (sr.1.differentiable (by decide) _)
      (flow.exactRate (P p) ini t (sub t ht))).hasDerivWithinAt
  · refine ⟨2*(1+B)^2,by positivity,Eventually.of_forall fun v t ht=>?_⟩
    have ep (x y : State) : ‖P x-P y‖≤(1+B)*‖x-y‖ := by
      simpa [P] using reference_height_coordinate_lip B0 sr (a:=1) (by norm_num) x y
    have ew (x y : State) : ‖W x-W y‖≤(1+B)*‖x-y‖ := by
      simpa [W,sub_eq_add_neg] using reference_height_coordinate_lip B0 sr (a:=-1) (by norm_num) x y
    have e := ew (g (P v) t) (g (P p) t)
    exact e.trans ((mul_le_mul_of_nonneg_left
      ((flow.short.lip (P v) (P p) t (sub t ht)).trans
        (mul_le_mul_of_nonneg_left (ep v p) zero_le_two)) (by positivity)).trans_eq (by ring))

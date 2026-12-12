module
public import RKPilot.GeneralTableau.DotUniformSelectedAmbientTime
import all RKPilot.GeneralTableau.MatchedCommonTimeSecondJet
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Metric Filter Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

universe u
abbrev VariationState (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X × (X→L[ℝ] X)

/-- The autonomous lift whose second component is the literal first
variational equation, not another choice of the original time path. -/
def variationLift {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : X→X) (q : VariationState X) : VariationState X :=
  (G q.1,(fderiv ℝ G q.1).comp q.2)

theorem variationLift_contDiff {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X→X} {n : ℕ} (r : ContDiff ℝ (↑(n+1):ℕ∞ω) G) :
    ContDiff ℝ (↑n:ℕ∞ω) (variationLift G) := by
  have h : ContDiff ℝ (↑n:ℕ∞ω) (fderiv ℝ G) := r.fderiv_right (by exact_mod_cast le_rfl)
  exact ((r.of_le (by exact_mod_cast Nat.le_succ n)).comp contDiff_fst).prodMk
    ((h.comp contDiff_fst).clm_comp contDiff_snd)

/-- Precomposition with the state projection costs no budget, even
when the base point itself is large. -/
private theorem variation_fst_jet {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : X→F} {n : ℕ} {K : ℝ} {q : VariationState X}
    (reg : ContDiff ℝ (↑n:ℕ∞ω) G) (jet : FiniteJetBound n K G q.1) :
    FiniteJetBound n K (fun s : VariationState X=>G s.1) q := by
  let A := ContinuousLinearMap.fst ℝ X (X→L[ℝ] X)
  have A1 : ‖A‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p=>by
    rw [one_mul]; change ‖p.1‖≤‖p‖; exact norm_fst_le p
  refine ⟨(reg.comp A.contDiff).contDiffAt,fun k hk=>?_⟩
  change ‖iteratedFDeriv ℝ k (G ∘ A) q‖≤K
  rw [A.iteratedFDeriv_comp_right reg q (by exact_mod_cast hk)]
  have b := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k G (A q)) (fun _=>A)
  have ps : (∏ _ : Fin k, ‖A‖)≤1 := by simpa using (pow_le_one₀ (norm_nonneg A) A1 : ‖A‖^k≤1)
  exact (b.trans (mul_le_of_le_one_right (norm_nonneg _) ps)).trans (jet.bound k hk)

/-- A bounded first variation converts a finite jet budget for the
field into a fixed budget for its lifted field. -/
theorem variationLift_jet_budget (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (n : ℕ) (K : ℝ) (K1 : 1≤K) :
    ∃ J≥1, ∀ {G : X→X} {q : VariationState X},
      ContDiff ℝ (↑(n+1):ℕ∞ω) G → FiniteJetBound (n+1) K G q.1 → ‖q.2‖≤4 →
      FiniteJetBound n J (variationLift G) q := by
  let E := X→L[ℝ] X
  let Y := E×E
  let C := max K 4
  have C1 : 1≤C := K1.trans (le_max_left ..)
  let eval := fun y : Y=>y.1.comp y.2
  have ev : ContDiff ℝ ∞ eval := contDiff_fst.clm_comp contDiff_snd
  let _ : ProperSpace Y := FiniteDimensional.proper ℝ Y
  obtain ⟨M,M1,mj⟩ := compact_finite_jet_bound
    (isCompact_closedBall (0:Y) C) (fun y _=>ev.contDiffAt (x:=y)) n
  let D := (n.factorial:ℝ)*M*C^n
  let J := max K D
  refine ⟨J,K1.trans (le_max_left ..),?_⟩
  intro G q Gs Sq hn
  have gjet := variation_fst_jet (G:=G) (n:=n) (q:=q) (Gs.of_le (by exact_mod_cast Nat.le_succ n))
    (Sq.mono (Nat.le_succ n) le_rfl)
  have ds : ContDiff ℝ (↑n:ℕ∞ω) (fderiv ℝ G) := Gs.fderiv_right (by exact_mod_cast le_rfl)
  have dj := (variation_fst_jet (G:=fderiv ℝ G) (q:=q) ds Sq.fderiv_jet).mono le_rfl
    (le_max_left K 4)
  let sn := ContinuousLinearMap.snd ℝ X E
  have sn1 : ‖sn‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z=>by
    rw [one_mul]; change ‖z.2‖≤‖z‖; exact norm_snd_le z
  have sj : FiniteJetBound n C (fun s : VariationState X=>s.2) q :=
    FiniteJetBound.linear sn (sn1.trans C1) (hn.trans (le_max_right ..)) n
  have jj := dj.prodMk sj
  have room : ((fderiv ℝ G q.1),q.2)∈closedBall (0:Y) C := by
    rw [mem_closedBall_zero_iff]
    exact jj.value
  have right := FiniteJetBound.comp (f:=fun s : VariationState X => (fderiv ℝ G s.1,s.2)) (mj _ room) jj C1
  exact (gjet.mono le_rfl (le_max_left K D)).prodMk (right.mono le_rfl (le_max_right K D))

/-- Read one extra derivative from the same actual variational path.
Induction changes the state space but never replaces the physical
time map. The horizon is fixed by the finite budget before the
fields, paths, radii, or initial points are quantified. -/
theorem uniform_short_time_contDiff_from_finite_jets (n : ℕ) :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      (K : ℝ), 1≤K → ∃ H>0,
      ∀ {G : X→X} {g : X→ℝ→X} {O : Set X} {h : ℝ},
      0<h → h≤H → IsOpen O → ContDiff ℝ (↑(n+1):ℕ∞ω) G →
      (∀ p∈O,g p 0=p) →
      (∀ p∈O, ∀ t∈Icc (-h) h, HasDerivWithinAt (g p) (G (g p t)) (Icc (-h) h) t) →
      (∀ p∈O, ∀ t∈Icc (-h) h, FiniteJetBound (n+1) K G (g p t)) →
      (∀ p∈O, ∃ L≥0, ∀ᶠ q in 𝓝 p, ∀ t∈Icc (-h) h, ‖g q t-g p t‖≤L*‖q-p‖) →
      ContDiffOn ℝ (↑n:ℕ∞ω) (fun q=>g q h) O := by
  induction n with
  | zero =>
    intro X _ _ _ K K1
    refine ⟨1,zero_lt_one,?_⟩
    intro G g O h hp hH op reg initial rate jet lip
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
    obtain ⟨T,Tp,boot⟩ := IH Y J J1
    let H := min T (1/(2*K))
    have Kp : 0<K := zero_lt_one.trans_le K1
    refine ⟨H,lt_min Tp (by positivity),?_⟩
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
    have tmap := (boot hp hT op' reg' ini ode je li).snd
    have hD : D∈ball (0:E) 2 :=
      mem_ball_zero_iff.mpr (ContinuousLinearMap.norm_id_le.trans_lt (by norm_num))
    have ht : h∈I := ⟨by linarith,le_rfl⟩
    have read : ContDiffOn ℝ (↑n:ℕ∞ω) (fderiv ℝ (fun q=>g q h)) O := by
      have l : ContDiff ℝ (↑n:ℕ∞ω) (fun p : X=>(p,D)) := contDiff_id.prodMk contDiff_const
      apply (tmap.comp l.contDiffOn (show MapsTo (fun p : X=>(p,D)) O O' from fun p ps=>⟨ps,hD⟩)).congr
      intro p ps
      change fderiv ℝ (fun q=>g q h) p=(v p h).comp D
      rw [(vread p ps h ht).fderiv,ContinuousLinearMap.comp_id]
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
    exact ⟨fun p ps=>(vread p ps h ht).differentiableAt.differentiableWithinAt,by simp,read⟩


/-- Both coordinate changes are globally Lipschitz with the same
bound. The sign only chooses between writing and reading n=v-Sf(z). -/
theorem reference_height_coordinate_lip
    {Sf : Plane→ℝ} {B : ℝ} (B0 : 0≤B) (reg : boundedJointJet 6 B Sf)
    {a : ℝ} (ha : |a|≤1) (p q : State) :
    ‖((p.1,p.2+a*Sf p.1):State)-(q.1,q.2+a*Sf q.1)‖≤(1+B)*‖p-q‖ := by
  have lip : |Sf p.1-Sf q.1|≤B*‖p.1-q.1‖ :=
    (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _=>reg.1.differentiable (by decide) u)
      (fun u _=>by rw [←norm_iteratedFDeriv_one]; exact reg.2 u 1 (by decide))
      (mem_univ _) (mem_univ _)
  rw [Prod.sub_def,norm_prod_le_iff]
  have h1 := norm_fst_le (p-q)
  have h2 := norm_snd_le (p-q)
  refine ⟨h1.trans ?_,?_⟩
  · nlinarith only [mul_nonneg B0 (norm_nonneg (p-q))]
  · change |p.2+a*Sf p.1-(q.2+a*Sf q.1)|≤_
    rw [show p.2+a*Sf p.1-(q.2+a*Sf q.1)=
      (p.2-q.2)+a*(Sf p.1-Sf q.1) by ring]
    have h := abs_add_le (p.2-q.2) (a*(Sf p.1-Sf q.1))
    rw [abs_mul] at h
    exact h.trans ((add_le_add h2
      ((mul_le_of_le_one_left (abs_nonneg _) ha).trans
        (lip.trans (mul_le_mul_of_nonneg_left h1 B0)))).trans_eq (by ring))

/-- The actual selected time map in transverse coordinates is C⁵ on
the whole strict initial normal strip, on one common short time
window. The proof uses the same initial lift, ambient trajectories
and reference graph selected by the retained construction. -/
theorem actual_selected_ambient_time_c5
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B K : ℝ) (B0 : 0≤B) (K0 : 0≤K) (valid : U.valid) :
    ∃ R∈Ioc (0:ℝ) 1, ∃ T>0,
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      r∈Ioc 0 R → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      ∀ {H γ h : ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane},
      0<h → h≤min H T →
      AmbientTimeData w (r^2) c.κ H K γ buf.χ₁ Sf sat g refg →
      ContDiffOn ℝ 5 (fun p : State =>
        let y := g (p.1,p.2+Sf p.1) h
        (y.1,y.2-Sf y.1)) {p : State | |p.2|<1} := by
  obtain ⟨R,rR,neg⟩ := actual_retained_reference_negative c buf B B0 valid
  obtain ⟨Q,Q1,data⟩ := actual_retained_transverse_field_uniform_jet c buf B (3/8) 2
    (by norm_num) (by norm_num)
  obtain ⟨T,Tp,law⟩ := uniform_short_time_contDiff_from_finite_jets 5 State Q Q1
  let T' := min T (1/((1+B)*K+1))
  refine ⟨R,rR,T',lt_min Tp (by positivity),?_⟩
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

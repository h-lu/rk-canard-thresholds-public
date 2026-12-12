module
public import RKPilot.GeneralTableau.MatchedCommonFirstJetCone
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Close the actual R13 first-jet cone in the uniform metric, not
in a fictitiously complete C¹ space. Retain its value and relative
Lipschitz bounds and extend the actual numerical graph transform
to this closure. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators NNReal BoundedContinuousFunction
noncomputable section

def relativeFirstJetConeSet (Sf : Plane→ℝ) (ν h Av Aj : ℝ) : Set (Plane →ᵇ ℝ) :=
  {S | RelativeFirstJetCone Sf ν h Av Aj S}

def closedRelativeFirstJetCone (Sf : Plane→ℝ) (ν h Av Aj : ℝ) : Set (Plane →ᵇ ℝ) :=
  closure (relativeFirstJetConeSet Sf ν h Av Aj)

theorem closed_relative_first_jet_cone_complete (Sf : Plane→ℝ) (ν h Av Aj : ℝ) :
    IsComplete (closedRelativeFirstJetCone Sf ν h Av Aj) :=
  isClosed_closure.isComplete

def RelativeClosedConeBounds (Sf : Plane→ℝ) (ν h Av Aj B : ℝ) (S : Plane→ℝ) : Prop :=
  (∀ z, |S z-Sf z|≤Av*h^2*ν) ∧
  (∀ z u, |(S z-Sf z)-(S u-Sf u)|≤Aj*h^2*‖z-u‖) ∧
  (∀ z, (z,S z)∈normalStrip Sf) ∧
  ∀ z u, |S z-S u|≤(B+1)*‖z-u‖

theorem closed_relative_first_jet_cone_nonempty {P : State→State} {Sf : Plane→ℝ}
    {ν h Av Aj B D A : ℝ} (sfReg : ContDiff ℝ 1 Sf) (sfBound : ∀ z, |Sf z|≤A)
    (cone : NumericalFirstJetConeInvariance P Sf ν h Av Aj B D) :
    (closedRelativeFirstJetCone Sf ν h Av Aj).Nonempty := by
  let s : Plane →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨Sf,sfReg.continuous⟩ (A+A)
    (fun z u=>by rw [Real.dist_eq]; exact (abs_sub ..).trans (add_le_add (sfBound z) (sfBound u)))
  exact ⟨s,subset_closure cone.1⟩

set_option maxHeartbeats 1800000 in
/-- All endpoint bounds are closed conditions for point evaluations.
The relative derivative bound is retained as the relative Lipschitz
bound; C¹ regularity itself is deliberately not asserted here. -/
theorem closed_relative_first_jet_cone_bounds {P : State→State} {Sf : Plane→ℝ}
    {ν h Av Aj B D : ℝ} (sfReg : ContDiff ℝ 1 Sf)
    (cone : NumericalFirstJetConeInvariance P Sf ν h Av Aj B D)
    {S : Plane →ᵇ ℝ} (hs : S∈closedRelativeFirstJetCone Sf ν h Av Aj) :
    RelativeClosedConeBounds Sf ν h Av Aj B S := by
  let raw := relativeFirstJetConeSet Sf ν h Av Aj
  have ev (z : Plane) := (BoundedContinuousFunction.lipschitz_eval_const (β:=ℝ) z).continuous
  have cv : IsClosed {s : Plane →ᵇ ℝ | ∀ z, |s z-Sf z|≤Av*h^2*ν} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z=>isClosed_le ((ev z).sub continuous_const).abs continuous_const
  have cj : IsClosed {s : Plane →ᵇ ℝ | ∀ z u, |(s z-Sf z)-(s u-Sf u)|≤Aj*h^2*‖z-u‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z=>isClosed_iInter fun u=>
      isClosed_le (((ev z).sub continuous_const).sub ((ev u).sub continuous_const)).abs continuous_const
  have cs : IsClosed {s : Plane →ᵇ ℝ | ∀ z, |s z-Sf z|≤1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z=>isClosed_le ((ev z).sub continuous_const).abs continuous_const
  have cl : IsClosed {s : Plane →ᵇ ℝ | ∀ z u, |s z-s u|≤(B+1)*‖z-u‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z=>isClosed_iInter fun u=>isClosed_le ((ev z).sub (ev u)).abs continuous_const
  have vsub : raw ⊆ {s : Plane →ᵇ ℝ | ∀ z, |s z-Sf z|≤Av*h^2*ν} :=
    fun s hs=>hs.2.1
  have jsub : raw ⊆ {s : Plane →ᵇ ℝ | ∀ z u, |(s z-Sf z)-(s u-Sf u)|≤Aj*h^2*‖z-u‖} := by
    intro s hs
    have h : RelativeFirstJetCone Sf ν h Av Aj s := hs
    have reg := h.1.sub sfReg
    intro z u
    exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _=>reg.differentiable (by decide) p) (fun p _=>h.2.2 p) (mem_univ u) (mem_univ z)
  have ssub : raw ⊆ {s : Plane →ᵇ ℝ | ∀ z, |s z-Sf z|≤1} :=
    fun s hs=>(cone.2 s hs).1
  have lsub : raw ⊆ {s : Plane →ᵇ ℝ | ∀ z u, |s z-s u|≤(B+1)*‖z-u‖} :=
    fun s hs=>(cone.2 s hs).2.1
  exact ⟨closure_minimal vsub cv hs,closure_minimal jsub cj hs,
    closure_minimal ssub cs hs,closure_minimal lsub cl hs⟩

/-- The full actual ambient increment is Lipschitz on the larger
absolute-height strip. Only the already proved first jets enter. -/
theorem ambient_full_map_lip {P : State→State} {A Cv : ℝ}
    (jet : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 Cv (fun q=>P q-q) p) :
    ∀ p q : State, |p.2|≤A+1 → |q.2|≤A+1 → ‖P p-P q‖≤(1+Cv)*‖p-q‖ := by
  let S : Set State := univ ×ˢ Icc (-(A+1)) (A+1)
  have cv : Convex ℝ S := (convex_univ : Convex ℝ (univ:Set Plane)).prod (convex_Icc ..)
  have sub (z : State) (hz : z∈S) : |z.2|<A+2 := (abs_le.mpr hz.2).trans_lt (by linarith)
  intro p q hp hq
  have b := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(jet z (sub z hz)).regular.differentiableAt (by decide))
    (fun z hz=>by rw [←norm_iteratedFDeriv_one]; exact (jet z (sub z hz)).bound 1 le_rfl)
    (show q∈S from ⟨mem_univ _,abs_le.mp hq⟩) (show p∈S from ⟨mem_univ _,abs_le.mp hp⟩)
  rw [show P p-P q=(P p-p-(P q-q))+(p-q) by abel]
  exact (norm_add_le ..).trans ((add_le_add b le_rfl).trans_eq (by ring))

theorem numerical_inverse_unique {T σ τ : Plane→Plane}
    (left : Function.LeftInverse σ T) (right : Function.RightInverse τ T) : σ=τ :=
  funext fun z=>calc σ z=σ (T (τ z)) := by rw [right z]
    _=τ z := left _

set_option maxHeartbeats 1600000 in
/-- Coarse uniform continuity on the whole Lipschitz test class.
This bound is used only to extend the sharper R12 contraction to
the closure. It compares the *actual* inverse sources. -/
theorem numerical_graph_height_coarse_secant {P : State→State} {S Y : Plane→ℝ} {σ τ : Plane→Plane}
    {A C Cv L E : ℝ} (C0 : 0≤C) (Cv0 : 0≤Cv) (L1 : 1≤L) (small : C*L≤1/2)
    (capS : ∀ z, |S z|≤A+1) (capY : ∀ z, |Y z|≤A+1)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖) (yl : ∀ z u, |Y z-Y u|≤L*‖z-u‖)
    (diff : ∀ z, |S z-Y z|≤E)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (leftY : Function.LeftInverse τ (numericalGraphBase P Y))
    (jets : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 Cv (fun q=>P q-q) p ∧ FiniteJetBound 1 C (fun q=>(P q).1-q.1) p) :
    ∀ z, |numericalGraphHeight P S σ z-numericalGraphHeight P Y τ z|≤(1+Cv)*(1+2*C*L)*E := by
  obtain ⟨s,t,_,sr,_,tr,_,_,align⟩ := numerical_aligned_source_secant C0 L1 small capS capY sl yl diff
    (fun p hv=>(jets p hv).2)
  have es := numerical_inverse_unique left sr
  have et := numerical_inverse_unique leftY tr
  rw [←es,←et] at align
  intro z
  let p : State := (σ z,S (σ z))
  let q : State := (τ z,Y (τ z))
  let mid : State := (τ z,S (τ z))
  have midq : ‖mid-q‖=|S (τ z)-Y (τ z)| := by
    change max ‖τ z-τ z‖ |S (τ z)-Y (τ z)|=_
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)]
  have bd : ‖p-q‖≤(1+2*C*L)*E := by
    calc _=‖(p-mid)+(mid-q)‖ := by rw [sub_add_sub_cancel]
      _≤‖p-mid‖+‖mid-q‖ := norm_add_le ..
      _≤L*‖σ z-τ z‖+|S (τ z)-Y (τ z)| :=
        add_le_add (numerical_graph_lift_lip L1 sl (σ z) (τ z)) midq.le
      _≤L*(2*C*E)+E := add_le_add (mul_le_mul_of_nonneg_left (align z) (zero_le_one.trans L1)) (diff _)
      _=_ := by ring
  have e := ambient_full_map_lip (fun p hv=>(jets p hv).1) p q (capS (σ z)) (capY (τ z))
  exact ((norm_snd_le (P p-P q)).trans (e.trans (mul_le_mul_of_nonneg_left bd (by positivity)))).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
/-- The actual graph transform extends to the genuinely complete
uniform closure of the R13 cone. Prove closure invariance by
approximation and pass the exact R12 rate to the closure. -/
theorem numerical_closed_cone_transform {P : State→State} {Sf : Plane→ℝ}
    {ν h Av Aj B D A Q : ℝ} (ν0 : 0≤ν) (h0 : 0≤h) (D0 : 0≤D) (B0 : 0≤B)
    (Q0 : 0≤Q) (Q1 : Q<1) (small : ν*D*h*(B+1)≤1/2)
    (sfReg : ContDiff ℝ 1 Sf) (sfBound : ∀ z, |Sf z|≤A)
    (cone : NumericalFirstJetConeInvariance P Sf ν h Av Aj B D)
    (sec : NumericalInterpolationSecant P Sf (B+1) (ν*D*h) Q)
    (jets : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧ FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p) :
    let space := ↥(closedRelativeFirstJetCone Sf ν h Av Aj)
    ∃ (transform : space→space) (σ : space→Plane→Plane),
      ContractingWith ⟨Q,Q0⟩ transform ∧
      (∀ S, Function.LeftInverse (σ S) (numericalGraphBase P S.val) ∧
        Function.RightInverse (σ S) (numericalGraphBase P S.val) ∧
        ∀ z u, ‖σ S z-σ S u‖≤2*‖z-u‖) ∧
      ∀ S z, (transform S).val z=numericalGraphHeight P S.val (σ S) z := by
  classical
  let space := ↥(closedRelativeFirstJetCone Sf ν h Av Aj)
  let raw := relativeFirstJetConeSet Sf ν h Av Aj
  let C := ν*D*h
  let Cv := D*h
  let L := B+1
  let K := (1+Cv)*(1+2*C*L)
  have C0 : 0≤C := by positivity
  have Cv0 : 0≤Cv := by positivity
  have L1 : 1≤L := by dsimp [L]; linarith only [B0]
  have K0 : 0≤K := by unfold K; positivity
  have bounds (S : space) := closed_relative_first_jet_cone_bounds sfReg cone S.property
  have cap (S : space) (z : Plane) : |S.val z|≤A+1 := by
    have b := abs_add_le (S.val z-Sf z) (Sf z)
    rw [sub_add_cancel] at b
    have c : |S.val z-Sf z|≤1 := (bounds S).2.2.1 z
    linarith only [b,c,sfBound z]
  have existsInv (S : space) := numerical_graph_base_inverse C0 L1 small (cap S)
    (bounds S).2.2.2 (fun p hv=>(jets p hv).2)
  choose σ sl sr lower si using existsInv
  let H := fun (S : space) => numericalGraphHeight P S.val (σ S)
  have imgLip (S : space) (z u : Plane) : |H S z-H S u|≤2*(1+Cv)*L*‖z-u‖ := by
    let p : State := (σ S z,S.val (σ S z))
    let q : State := (σ S u,S.val (σ S u))
    have e := ambient_full_map_lip (fun p hv=>(jets p hv).1) p q (cap S _) (cap S _)
    have d := (numerical_graph_lift_lip L1 (bounds S).2.2.2 (σ S z) (σ S u)).trans
      (mul_le_mul_of_nonneg_left (si S z u) (zero_le_one.trans L1))
    exact ((norm_snd_le (P p-P q)).trans (e.trans (mul_le_mul_of_nonneg_left d (by positivity)))).trans_eq (by ring)
  have imgBd (S : space) (z : Plane) : |H S z|≤A+1+Cv := by
    let p : State := (σ S z,S.val (σ S z))
    have hv : |p.2|<A+2 := (cap S _).trans_lt (by linarith)
    have a := abs_add_le ((P p).2-p.2) p.2
    rw [sub_add_cancel] at a
    have b : |(P p).2-p.2|≤Cv := (norm_snd_le (P p-p)).trans (jets p hv).1.value
    have c : |p.2|≤A+1 := cap S (σ S z)
    exact a.trans ((add_le_add b c).trans_eq (by ring))
  let image (S : space) : Plane →ᵇ ℝ := by
    have l : LipschitzWith ⟨2*(1+Cv)*L,by positivity⟩ (H S) :=
      LipschitzWith.of_dist_le_mul fun z u=>by rw [Real.dist_eq,dist_eq_norm]; exact imgLip S z u
    exact BoundedContinuousFunction.mkOfBound ⟨H S,l.continuous⟩ ((A+1+Cv)+(A+1+Cv))
      (fun z u=>by rw [Real.dist_eq]; exact (abs_sub ..).trans (add_le_add (imgBd S z) (imgBd S u)))
  have coarse (S Y : space) : dist (image S) (image Y)≤K*dist S.val Y.val := by
    apply (BoundedContinuousFunction.dist_le (mul_nonneg K0 dist_nonneg)).mpr
    intro z
    rw [Real.dist_eq]
    exact numerical_graph_height_coarse_secant C0 Cv0 L1 small (cap S) (cap Y)
      (bounds S).2.2.2 (bounds Y).2.2.2 (fun u=>by
        rw [←Real.dist_eq]; exact dist_coe_le_dist (f:=S.val) (g:=Y.val) u)
      (sl S) (sl Y) jets z
  have rawImage (S : space) (hs : S.val∈raw) : image S∈raw := by
    obtain ⟨_,_,s,sl',sr',_,_,hv⟩ := cone.2 S.val hs
    have e := numerical_inverse_unique (sl S) sr'
    change RelativeFirstJetCone Sf ν h Av Aj (H S)
    dsimp [H]
    rw [e]
    exact hv
  have imageMem (S : space) : image S∈closedRelativeFirstJetCone Sf ν h Av Aj := by
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    let δ := ε/(K+1)
    have δp : 0<δ := by positivity
    obtain ⟨Y,hy,dy⟩ := Metric.mem_closure_iff.mp S.property δ δp
    let y : space := ⟨Y,subset_closure hy⟩
    refine ⟨image y,rawImage y hy,?_⟩
    have b : K*δ<ε := by
      have e : (K+1)*δ=ε := by unfold δ; field_simp [show K+1≠0 by positivity]
      linarith only [e,δp]
    exact (coarse S y).trans_lt ((mul_le_mul_of_nonneg_left dy.le K0).trans_lt b)
  let transform : space→space := fun S=>⟨image S,imageMem S⟩
  have rawCon (S Y : space) (hs : S.val∈raw) (hy : Y.val∈raw) :
      dist (image S) (image Y)≤Q*dist S.val Y.val := by
    have sReg : RelativeFirstJetCone Sf ν h Av Aj S.val := hs
    have yReg : RelativeFirstJetCone Sf ν h Av Aj Y.val := hy
    apply (BoundedContinuousFunction.dist_le (mul_nonneg Q0 dist_nonneg)).mpr
    intro z
    rw [Real.dist_eq,abs_sub_comm]
    exact numerical_secant_endpoint_contraction sec sReg.1 yReg.1
      (bounds S).2.2.1 (bounds Y).2.2.1 (bounds S).2.2.2 (bounds Y).2.2.2
      (fun u=>by rw [←Real.dist_eq,dist_comm]; exact dist_coe_le_dist (f:=S.val) (g:=Y.val) u)
      (sl S) (sl Y) z
  have con (S Y : space) : dist (image S) (image Y)≤Q*dist S.val Y.val := by
    apply le_of_forall_pos_le_add
    intro ε ep
    let δ := ε/(2*(K+Q+1))
    have δp : 0<δ := by positivity
    obtain ⟨s,hrs,ds⟩ := Metric.mem_closure_iff.mp S.property δ δp
    obtain ⟨y,hry,dy⟩ := Metric.mem_closure_iff.mp Y.property δ δp
    let S' : space := ⟨s,subset_closure hrs⟩
    let Y' : space := ⟨y,subset_closure hry⟩
    have sDist : dist S.val S'.val≤δ := ds.le
    have yDist : dist Y'.val Y.val≤δ := by rw [dist_comm]; exact dy.le
    have d : dist S'.val Y'.val≤δ+dist S.val Y.val+δ := by
      have e := dist_triangle S'.val S.val Y'.val
      have f := dist_triangle S.val Y.val Y'.val
      have eS : dist S'.val S.val≤δ := by rw [dist_comm]; exact sDist
      have eY : dist Y.val Y'.val≤δ := by rw [dist_comm]; exact yDist
      linarith only [e,f,eS,eY]
    have e1 := (coarse S S').trans (mul_le_mul_of_nonneg_left sDist K0)
    have e2 := (rawCon S' Y' hrs hry).trans (mul_le_mul_of_nonneg_left d Q0)
    have e3 := (coarse Y' Y).trans (mul_le_mul_of_nonneg_left yDist K0)
    have t1 := dist_triangle (image S) (image S') (image Y)
    have t2 := dist_triangle (image S') (image Y') (image Y)
    have e : 2*(K+Q+1)*δ=ε := by unfold δ; field_simp [show 2*(K+Q+1)≠0 by positivity]
    have z : 0≤δ := δp.le
    nlinarith only [e1,e2,e3,t1,t2,e,z]
  have contract : ContractingWith ⟨Q,Q0⟩ transform :=
    ⟨Q1,LipschitzWith.of_dist_le_mul fun S Y=>con S Y⟩
  exact ⟨transform,σ,contract,fun S=>⟨sl S,sr S,si S⟩,fun S z=>rfl⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

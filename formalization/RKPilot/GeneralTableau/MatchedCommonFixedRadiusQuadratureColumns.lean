module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMeshRetained
public import Mathlib.Analysis.Normed.Operator.Prod

/-! R36. Joint columns for the *continuous* integrands on the closed
inner comparator rectangle. Only their spatial Lipschitz constants
are required; no second detuning derivative is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Closed-domain first differential with uniform spatial bounds, including
the spatial difference of the *whole* differential at fixed detuning. -/
structure QuadratureSpatialJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set Plane) (F : Plane→E) (A : Plane→Plane→L[ℝ] E) (K : ℝ) : Prop where
  regular : ∀ p∈D, HasFDerivWithinAt F (A p) D p
  continuous : ContinuousOn A D
  value : ∀ p∈D, ‖F p‖≤K
  column : ∀ p∈D, ‖A p‖≤K
  spatial : ∀ p∈D, ∀ q∈D, p.2=q.2 → ‖F p-F q‖≤K*‖p-q‖
  spatialColumn : ∀ p∈D, ∀ q∈D, p.2=q.2 → ‖A p-A q‖≤K*‖p-q‖

theorem QuadratureSpatialJet.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D D' : Set Plane} {F : Plane→E} {A : Plane→Plane→L[ℝ] E} {K K' : ℝ}
    (j : QuadratureSpatialJet D F A K) (sub : D'⊆D) (b : K≤K') :
    QuadratureSpatialJet D' F A K' :=
  ⟨fun p hp=>(j.regular p (sub hp)).mono sub,j.continuous.mono sub,
    fun p hp=>(j.value p (sub hp)).trans b,fun p hp=>(j.column p (sub hp)).trans b,
    fun p hp q hq e=>(j.spatial p (sub hp) q (sub hq) e).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)),
    fun p hp q hq e=>(j.spatialColumn p (sub hp) q (sub hq) e).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))⟩

theorem QuadratureSpatialJet.congr {D : Set Plane} {F G : Plane→ℝ} {A : Plane→Plane→L[ℝ] ℝ} {K : ℝ}
    (j : QuadratureSpatialJet D F A K) (eq : EqOn G F D) :
    QuadratureSpatialJet D G A K := by
  refine ⟨fun p hp=>(j.regular p hp).congr eq (eq hp),j.continuous,?_,j.column,?_,j.spatialColumn⟩
  · intro p hp; rw [eq hp]; exact j.value p hp
  · intro p hp q hq h; rw [eq hp,eq hq]; exact j.spatial p hp q hq h

theorem quadrature_columns_norm (a b : ℝ) : ‖comparatorColumns a b‖≤|a|+|b| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [comparatorColumns_apply,Real.norm_eq_abs]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _))

theorem quadrature_columns_sub (a b c d : ℝ) :
    comparatorColumns a b-comparatorColumns c d=comparatorColumns (a-c) (b-d) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply,comparatorColumns_apply]
  ring

theorem quadrature_columns_continuous {D : Set Plane} {a b : Plane→ℝ}
    (ac : ContinuousOn a D) (bc : ContinuousOn b D) :
    ContinuousOn (fun p=>comparatorColumns (a p) (b p)) D := by
  unfold comparatorColumns
  exact (ac.smul continuousOn_const).add (bc.smul continuousOn_const)

theorem QuadratureSpatialJet.prod {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set Plane} {F : Plane→E} {F' : Plane→Plane→L[ℝ] E}
    {g : Plane→G} {g' : Plane→Plane→L[ℝ] G} {K : ℝ}
    (a : QuadratureSpatialJet D F F' K) (b : QuadratureSpatialJet D g g' K) :
    QuadratureSpatialJet D (fun p=>(F p,g p)) (fun p=>(F' p).prod (g' p)) K := by
  refine ⟨fun p hp=>(a.regular p hp).prodMk (b.regular p hp),?_,?_,?_,?_,?_⟩
  · have c := a.continuous.prodMk b.continuous
    exact (ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=Plane) (F:=E) (G:=G) ℝ).continuous.comp_continuousOn c
  · intro p hp
    exact norm_prod_le_iff.mpr ⟨a.value p hp,b.value p hp⟩
  · intro p hp
    rw [ContinuousLinearMap.opNorm_prod]
    exact norm_prod_le_iff.mpr ⟨a.column p hp,b.column p hp⟩
  · intro p hp q hq e
    exact norm_prod_le_iff.mpr ⟨a.spatial p hp q hq e,b.spatial p hp q hq e⟩
  · intro p hp q hq e
    have eq : (F' p).prod (g' p)-(F' q).prod (g' q)=(F' p-F' q).prod (g' p-g' q) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [eq,ContinuousLinearMap.opNorm_prod]
    exact norm_prod_le_iff.mpr ⟨a.spatialColumn p hp q hq e,b.spatialColumn p hp q hq e⟩

/-- Uniform pullback of a regular finite-dimensional expression. The
compact box and its derivative bounds are fixed *before* the input
comparator; the actual input differential remains in the chain rule. -/
theorem quadrature_spatial_pullback {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    {box : Set E} {f : E→G} (cp : IsCompact box) (cv : Convex ℝ box)
    (reg : ∀ p∈box, ContDiffAt ℝ ∞ f p) {K : ℝ} (K1 : 1≤K) :
    ∃ C≥1, ∀ {D : Set Plane} {v : Plane→E} {A : Plane→Plane→L[ℝ] E},
      MapsTo v D box → QuadratureSpatialJet D v A K →
      QuadratureSpatialJet D (fun p=>f (v p)) (fun p=>(fderiv ℝ f (v p)).comp (A p)) C := by
  obtain ⟨B,B1,j⟩ := compact_finite_jet_bound cp reg 2
  have B0 := zero_le_one.trans B1
  have K0 := zero_le_one.trans K1
  let C := B*(K^2+K+1)
  have C1 : 1≤C := by unfold C; nlinarith only [B1,K0,mul_nonneg B0 (sq_nonneg K),mul_nonneg B0 K0]
  have fB (p : E) (hp : p∈box) : ‖f p‖≤B := by
    simpa using (j p hp).bound 0 (by decide)
  have dB (p : E) (hp : p∈box) : ‖fderiv ℝ f p‖≤B := by
    rw [←norm_iteratedFDeriv_one]; exact (j p hp).bound 1 (by decide)
  have fl (p : E) (hp : p∈box) (q : E) (hq : q∈box) : ‖f p-f q‖≤B*‖p-q‖ :=
    cv.norm_image_sub_le_of_norm_fderiv_le (fun x hx=>(reg x hx).differentiableAt (by simp)) dB hq hp
  have dl (p : E) (hp : p∈box) (q : E) (hq : q∈box) :
      ‖fderiv ℝ f p-fderiv ℝ f q‖≤B*‖p-q‖ :=
    cv.norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ f)
      (fun x hx=>((j x hx).regular.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (j x hx).bound 2 le_rfl) hq hp
  refine ⟨C,C1,?_⟩
  intro D v A maps a
  have vc : ContinuousOn v D := fun p hp=>(a.regular p hp).continuousWithinAt
  have dfc : ContinuousOn (fderiv ℝ f) box := fun p hp=>(reg p hp).continuousAt_fderiv (by simp) |>.continuousWithinAt
  refine ⟨fun p hp=>((reg _ (maps hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt p (a.regular p hp),
    (dfc.comp vc maps).clm_comp a.continuous,?_,?_,?_,?_⟩
  · intro p hp
    exact (fB _ (maps hp)).trans (by unfold C; nlinarith only [mul_nonneg B0 (sq_nonneg K),mul_nonneg B0 K0])
  · intro p hp
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (dB _ (maps hp))
      (a.column p hp) (norm_nonneg _) B0)).trans (by unfold C; nlinarith only [mul_nonneg B0 (sq_nonneg K),B0])
  · intro p hp q hq eq
    refine (fl _ (maps hp) _ (maps hq)).trans ?_
    calc
      _≤B*(K*‖p-q‖) := mul_le_mul_of_nonneg_left (a.spatial p hp q hq eq) B0
      _≤C*‖p-q‖ := by
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold C
        nlinarith only [mul_nonneg B0 (sq_nonneg K),B0]
  · intro p hp q hq eq
    let Dp := fderiv ℝ f (v p)
    let Dq := fderiv ℝ f (v q)
    have e : Dp.comp (A p)-Dq.comp (A q) =
        (Dp-Dq).comp (A p)+Dq.comp (A p-A q) := by
      apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]
      abel
    change ‖Dp.comp (A p)-Dq.comp (A q)‖≤_
    rw [e]
    refine (norm_add_le ..).trans ?_
    have e₁ := (ContinuousLinearMap.opNorm_comp_le (Dp-Dq) (A p)).trans
      (mul_le_mul ((dl _ (maps hp) _ (maps hq)).trans (mul_le_mul_of_nonneg_left (a.spatial p hp q hq eq) B0))
        (a.column p hp) (norm_nonneg _) (by positivity))
    have e₂ := (ContinuousLinearMap.opNorm_comp_le Dq (A p-A q)).trans
      (mul_le_mul (dB _ (maps hq)) (a.spatialColumn p hp q hq eq) (norm_nonneg _) B0)
    calc
      _≤B*(K*‖p-q‖)*K+B*(K*‖p-q‖) := add_le_add e₁ e₂
      _≤C*‖p-q‖ := by unfold C; nlinarith only [mul_nonneg B0 (norm_nonneg (p-q))]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusNormalSource

/-! R36. The continuous primitive and normal kernel carry the genuine
detuning column and the spatial endpoint derivative. All integration
takes place in the same closed comparator rectangle. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit A06 FoldResidual NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

theorem quadrature_chord_integral (F : Plane→ℝ) (x y L : ℝ) :
    (∫ z in y..x,F (z,L))=(x-y)*(∫ s in (0:ℝ)..1,F (finiteChord (x,L) (y,L) s)) := by
  by_cases e : x=y
  · simp [e]
  have nz : x-y≠0 := sub_ne_zero.mpr e
  have affine : (fun s=>F (finiteChord (x,L) (y,L) s))=fun s=>F ((x-y)*s+y,L) := by
    funext s
    rw [finiteChord_real_same_parameter]
    congr 1
    apply Prod.ext
    · dsimp only; ring
    · rfl
  rw [affine,intervalIntegral.integral_comp_mul_add (fun z=>F (z,L)) nz y]
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul]
  rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul]

theorem quadrature_column_slice_continuous {Z lo hi : ℝ} {F : Plane→ℝ}
    (c : ContinuousOn F (Icc 0 Z×ˢ Icc lo hi)) {L : ℝ} (hl : L∈Icc lo hi) :
    ContinuousOn (fun z=>F (z,L)) (Icc 0 Z) :=
  c.comp (by fun_prop) (fun _ hz=>⟨hz,hl⟩)

def quadraturePrimitive (F : Plane→ℝ) (p : Plane) : ℝ :=
  ∫ z in (0:ℝ)..p.1,F (z,p.2)

def quadraturePrimitiveColumn (F : Plane→ℝ) (A : Plane→Plane→L[ℝ] ℝ) (p : Plane) :
    Plane→L[ℝ] ℝ :=
  comparatorColumns (F p) (quadraturePrimitive (fun q=>(A q) (0,1)) p)

/-- Uniform continuity on the compact physical rectangle suffices
for the moving-endpoint primitive's continuity. -/
theorem quadrature_primitive_continuous {Z lo hi : ℝ} (Z0 : 0≤Z) {F : Plane→ℝ}
    (c : ContinuousOn F (Icc 0 Z×ˢ Icc lo hi)) :
    ContinuousOn (quadraturePrimitive F) (Icc 0 Z×ˢ Icc lo hi) := by
  let D := Icc 0 Z×ˢ Icc lo hi
  let u := fun p : Plane=>finiteChord p (0,p.2)
  let avg := fun p : Plane=>∫ s in (0:ℝ)..1,F (u p s)
  have cp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have cv : Convex ℝ D := (convex_Icc ..).prod (convex_Icc ..)
  have um (p : Plane) (hp : p∈D) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : u p s∈D :=
    finiteChord_mem cv hp (show ((0:ℝ),p.2)∈D from ⟨⟨le_rfl,Z0⟩,hp.2⟩) hs
  have uc (p : Plane) (hp : p∈D) : ContinuousOn (F ∘ u p) (Icc 0 1) :=
    c.comp (finiteChord_continuous _ _).continuousOn (um p hp)
  have ucI (p : Plane) (hp : p∈D) : IntervalIntegrable (F ∘ u p) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact uc p hp
  have ac : ContinuousOn avg D := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε ep
    obtain ⟨δ,dp,unif⟩ := Metric.uniformContinuousOn_iff.mp (cp.uniformContinuousOn_of_continuous c) (ε/2) (half_pos ep)
    refine ⟨δ,dp,?_⟩
    intro q hq close
    rw [Real.dist_eq]
    change |(∫ s in (0:ℝ)..1,(F ∘ u q) s)-(∫ s in (0:ℝ)..1,(F ∘ u p) s)|<ε
    rw [←intervalIntegral.integral_sub (ucI q hq) (ucI p hp)]
    apply (chord_average_abs_bound ((uc q hq).sub (uc p hp)) ?_).trans_lt (half_lt_self ep)
    intro s hs
    have close' : dist (u q s) (u p s)<δ := by
      rcases p with ⟨x,L⟩
      rcases q with ⟨y,l⟩
      dsimp [u]
      rw [finiteChord_real_same_parameter,finiteChord_real_same_parameter,Prod.dist_eq] at *
      simp only [mul_zero,zero_add,Real.dist_eq,max_lt_iff] at close ⊢
      rw [←mul_sub,abs_mul,abs_of_nonneg hs.1]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt close.1,close.2⟩
    exact (unif _ (um q hq s hs) _ (um p hp s hs) close').le
  have eq : EqOn (quadraturePrimitive F) (fun p=>p.1*avg p) D := by
    intro p hp
    rcases p with ⟨z,L⟩
    simpa only [quadraturePrimitive,sub_zero,avg,u] using quadrature_chord_integral F z 0 L
  exact (continuousOn_fst.mul ac).congr eq

theorem quadrature_slice_integrable {Z lo hi : ℝ} {F : Plane→ℝ}
    (c : ContinuousOn F (Icc 0 Z×ˢ Icc lo hi)) {L x y : ℝ}
    (hl : L∈Icc lo hi) (hx : x∈Icc 0 Z) (hy : y∈Icc 0 Z) :
    IntervalIntegrable (fun z=>F (z,L)) volume x y :=
  ((quadrature_column_slice_continuous c hl).mono (uIcc_subset_Icc hx hy)).intervalIntegrable

/-- Joint derivative of the continuous primitive. The L column is
the integral of the true fixed-abscissa column, not of a bound.
At a moving endpoint its first column contributes F(Z,L) Z'. -/
theorem quadrature_primitive_regular {Z lo hi : ℝ} (Z0 : 0≤Z)
    {F : Plane→ℝ} {A : Plane→Plane→L[ℝ] ℝ} {K : ℝ}
    (j : QuadratureSpatialJet (Icc 0 Z×ˢ Icc lo hi) F A K) :
    let D := Icc 0 Z×ˢ Icc lo hi
    (∀ p∈D,HasFDerivWithinAt (quadraturePrimitive F) (quadraturePrimitiveColumn F A p) D p) ∧
    ContinuousOn (quadraturePrimitiveColumn F A) D := by
  let I := Icc lo hi
  let D := Icc 0 Z×ˢ I
  let B := fun p=>A p (0,1)
  let J := quadraturePrimitive F
  let P := quadraturePrimitive B
  have fc : ContinuousOn F D := fun p hp=>(j.regular p hp).continuousWithinAt
  have bc : ContinuousOn B D := j.continuous.clm_apply continuousOn_const
  have pc : ContinuousOn P D := quadrature_primitive_continuous Z0 bc
  refine ⟨?_,quadrature_columns_continuous fc pc⟩
  intro p hp
  apply rectangle_joint_columns hp ?_ ?_ fc pc
  · intro q hq
    let _ : Fact (q.1∈Icc 0 Z) := ⟨hq.1⟩
    have c := quadrature_column_slice_continuous fc hq.2
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (quadrature_slice_integrable fc hq.2 ⟨le_rfl,Z0⟩ hq.1)
      (c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc q.1) (c q.1 hq.1)
  · intro q hq
    let a := fun l : ℝ=>(q.1,l)
    let b := fun l : ℝ=>((0:ℝ),l)
    have da : HasDerivWithinAt a (0,1) I q.2 :=
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)).hasDerivWithinAt
    have db : HasDerivWithinAt b (0,1) I q.2 :=
      ((hasDerivAt_const q.2 (0:ℝ)).prodMk (hasDerivAt_id' q.2)).hasDerivWithinAt
    have near : ∀ᶠ l in 𝓝[I] q.2, a l∈D ∧ b l∈D := by
      filter_upwards [self_mem_nhdsWithin] with l hl
      exact ⟨⟨hq.1,hl⟩,⟨⟨le_rfl,Z0⟩,hl⟩⟩
    have avg := finite_chord_average_derivative (isCompact_Icc.prod isCompact_Icc)
      ((convex_Icc ..).prod (convex_Icc ..)) j.regular j.continuous hq ⟨⟨le_rfl,Z0⟩,hq.2⟩ near da db
    have e := avg.const_mul q.1
    have eq (l : ℝ) : J (q.1,l)=q.1*(∫ s in (0:ℝ)..1,F (finiteChord (a l) (b l) s)) := by
      simpa only [J,quadraturePrimitive,sub_zero,a,b] using quadrature_chord_integral F q.1 0 l
    have vel (s : ℝ) : finiteChord ((0,1):Plane) (0,1) s=(0,1) := by
      rw [finiteChord_real_same_parameter]
      simp
    rw [show P q=q.1*(∫ s in (0:ℝ)..1,B (finiteChord (a q.2) (b q.2) s)) by
      simpa only [P,quadraturePrimitive,sub_zero,a,b] using quadrature_chord_integral B q.1 0 q.2]
    simpa only [B,vel,←eq] using e

theorem quadrature_primitive_spatial_jet {Z lo hi : ℝ} (Z0 : 0≤Z)
    {F : Plane→ℝ} {A : Plane→Plane→L[ℝ] ℝ} {K : ℝ} (K1 : 1≤K)
    (j : QuadratureSpatialJet (Icc 0 Z×ˢ Icc lo hi) F A K) :
    QuadratureSpatialJet (Icc 0 Z×ˢ Icc lo hi) (quadraturePrimitive F)
      (quadraturePrimitiveColumn F A) (K*(2+Z)) := by
  let D := Icc 0 Z×ˢ Icc lo hi
  let B := fun p=>A p (0,1)
  have K0 := zero_le_one.trans K1
  have fc : ContinuousOn F D := fun p hp=>(j.regular p hp).continuousWithinAt
  have bc : ContinuousOn B D := j.continuous.clm_apply continuousOn_const
  have bB (p : Plane) (hp : p∈D) : |B p|≤K := by
    have e := (A p).le_of_opNorm_le (j.column p hp) ((0,1):Plane)
    simpa [B,Prod.norm_def,Real.norm_eq_abs] using e
  have integralB {g : Plane→ℝ} (gb : ∀ p∈D, |g p|≤K)
      {x y l : ℝ} (hl : l∈Icc lo hi) (hx : x∈Icc 0 Z) (hy : y∈Icc 0 Z) :
      |∫ z in x..y,g (z,l)|≤K*|y-x| := by
    have sub := uIcc_subset_Icc hx hy
    exact intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun z=>g (z,l)) (C:=K)
      (fun z hz=>gb (z,l) ⟨sub (uIoc_subset_uIcc hz),hl⟩)
  have val {g : Plane→ℝ} (gb : ∀ p∈D, |g p|≤K) (p : Plane) (hp : p∈D) :
      |quadraturePrimitive g p|≤K*Z := by
    have e := integralB gb hp.2 ⟨le_rfl,Z0⟩ hp.1
    rw [sub_zero,abs_of_nonneg hp.1.1] at e
    exact e.trans (mul_le_mul_of_nonneg_left hp.1.2 K0)
  have lip {g : Plane→ℝ} (gc : ContinuousOn g D) (gb : ∀ p∈D, |g p|≤K)
      (p : Plane) (hp : p∈D) (q : Plane) (hq : q∈D) (eq : p.2=q.2) :
      |quadraturePrimitive g p-quadraturePrimitive g q|≤K*‖p-q‖ := by
    have i := intervalIntegral.integral_add_adjacent_intervals (quadrature_slice_integrable gc hp.2 ⟨le_rfl,Z0⟩ hq.1)
      (quadrature_slice_integrable gc hp.2 hq.1 hp.1)
    unfold quadraturePrimitive
    rw [←eq,←i,add_sub_cancel_left]
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,eq,sub_self,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
    exact integralB gb hq.2 hq.1 hp.1
  obtain ⟨reg,cont⟩ := quadrature_primitive_regular Z0 j
  refine ⟨reg,cont,?_,?_,?_,?_⟩
  · intro p hp
    exact (val j.value p hp).trans (by nlinarith only [K0])
  · intro p hp
    refine (quadrature_columns_norm _ _).trans ?_
    have e := val bB p hp
    change |F p|+|quadraturePrimitive B p|≤K*(2+Z)
    nlinarith only [e,show |F p|≤K from j.value p hp,K0]
  · intro p hp q hq eq
    exact (lip fc j.value p hp q hq eq).trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg K0 Z0,K0]) (norm_nonneg _))
  · intro p hp q hq eq
    rw [quadraturePrimitiveColumn,quadraturePrimitiveColumn,quadrature_columns_sub]
    refine (quadrature_columns_norm _ _).trans ?_
    have e := lip bc bB p hp q hq eq
    have s := j.spatial p hp q hq eq
    change |F p-F q|+|quadraturePrimitive B p-quadraturePrimitive B q|≤K*(2+Z)*‖p-q‖
    rw [Real.norm_eq_abs] at s
    nlinarith only [e,s,mul_nonneg (mul_nonneg K0 Z0) (norm_nonneg (p-q))]

def quadratureProductColumn (F G : Plane→ℝ) (A B : Plane→Plane→L[ℝ] ℝ) (p : Plane) :
    Plane→L[ℝ] ℝ := F p • B p+G p • A p

theorem QuadratureSpatialJet.mul {D : Set Plane} {F G : Plane→ℝ} {A B : Plane→Plane→L[ℝ] ℝ}
    {K : ℝ} (K1 : 1≤K) (f : QuadratureSpatialJet D F A K) (g : QuadratureSpatialJet D G B K) :
    QuadratureSpatialJet D (fun p=>F p*G p) (quadratureProductColumn F G A B) (4*K^2) := by
  have K0 := zero_le_one.trans K1
  have fc : ContinuousOn F D := fun p hp=>(f.regular p hp).continuousWithinAt
  have gc : ContinuousOn G D := fun p hp=>(g.regular p hp).continuousWithinAt
  have sB {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {x y : ℝ} {u v : E} {s : ℝ} (s0 : 0≤s)
      (xb : ‖x‖≤K) (vb : ‖v‖≤K) (dx : ‖x-y‖≤K*s) (du : ‖u-v‖≤K*s) :
      ‖x • u-y • v‖≤2*K^2*s := by
    rw [show x • u-y • v=x • (u-v)+(x-y) • v by rw [smul_sub,sub_smul]; abel]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul]
    calc
      _≤K*(K*s)+(K*s)*K := add_le_add (mul_le_mul xb du (norm_nonneg _) K0)
        (mul_le_mul dx vb (norm_nonneg _) (mul_nonneg K0 s0))
      _=_ := by ring
  refine ⟨fun p hp=>(f.regular p hp).mul (g.regular p hp),
    (fc.smul g.continuous).add (gc.smul f.continuous),?_,?_,?_,?_⟩
  · intro p hp
    rw [norm_mul]
    exact (mul_le_mul (f.value p hp) (g.value p hp) (norm_nonneg _) K0).trans (by nlinarith only [sq_nonneg K])
  · intro p hp
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul]
    have e := mul_le_mul (f.value p hp) (g.column p hp) (norm_nonneg _) K0
    have f' := mul_le_mul (g.value p hp) (f.column p hp) (norm_nonneg _) K0
    nlinarith only [e,f',sq_nonneg K]
  · intro p hp q hq eq
    exact (sB (norm_nonneg (p-q)) (f.value p hp) (g.value q hq)
      (f.spatial p hp q hq eq) (g.spatial p hp q hq eq)).trans
      (by nlinarith only [mul_nonneg (sq_nonneg K) (norm_nonneg (p-q))])
  · intro p hp q hq eq
    unfold quadratureProductColumn
    rw [show F p • B p+G p • A p-(F q • B q+G q • A q)=
      (F p • B p-F q • B q)+(G p • A p-G q • A q) by abel]
    refine (norm_add_le ..).trans ?_
    exact (add_le_add
      (sB (norm_nonneg (p-q)) (f.value p hp) (g.column q hq) (f.spatial p hp q hq eq) (g.spatialColumn p hp q hq eq))
      (sB (norm_nonneg (p-q)) (g.value p hp) (f.column q hq) (g.spatial p hp q hq eq) (f.spatialColumn p hp q hq eq))).trans_eq (by ring)

def quadratureKernelColumn (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) :
    Plane→L[ℝ] ℝ :=
  -(fixedRadiusNormalKernel U f w r p) •
    quadraturePrimitiveColumn (fixedRadiusNormalRate U f w r) (quadratureRateColumn U f w r) p

/-- Literal two endpoint/parameter slots of the canonical normal
kernel differential. Here v.1 is the true velocity of the endpoint;
the integral contains the fixed-abscissa L column. -/
theorem fixed_radius_normal_kernel_column_apply (U : Uniform) (f : Selection) (w : Wing)
    (r : ℝ) (p v : Plane) :
    quadratureKernelColumn U f w r p v=
      -(fixedRadiusNormalKernel U f w r p)*
      (fixedRadiusNormalRate U f w r p*v.1+
        (∫ z in (0:ℝ)..p.1,quadratureRateColumn U f w r (z,p.2) (0,1))*v.2) := by
  simp [quadratureKernelColumn,quadraturePrimitiveColumn,quadraturePrimitive]

theorem quadrature_kernel_jet_uniform (U : Uniform) {r K : ℝ} (valid : U.valid) (rp : 0<r) (K1 : 1≤K) :
    ∃ C≥1, ∀ (f : Selection) (w : Wing),
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
        (quadratureRateColumn U f w r) K →
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalKernel U f w r)
        (quadratureKernelColumn U f w r) C := by
  let Z := fixedRadiusQuadratureEnd U r
  let D := fixedRadiusQuadratureRect U r
  let B := K*(2+Z)
  have Z0 : 0≤Z := by
    unfold Z fixedRadiusQuadratureEnd
    have := valid.1
    positivity
  have B1 : 1≤B := by unfold B; nlinarith only [K1,mul_nonneg (zero_le_one.trans K1) Z0]
  let E := fun x : ℝ=>Real.exp (-x)
  obtain ⟨C,C1,ctl⟩ := quadrature_spatial_pullback (box:=Icc (-B) B) isCompact_Icc (convex_Icc ..)
    (f:=E) (fun p hp=>by unfold E; fun_prop) B1
  refine ⟨C,C1,?_⟩
  intro f w j
  let F := fixedRadiusNormalRate U f w r
  let A := quadratureRateColumn U f w r
  let P := quadraturePrimitive F
  let AP := quadraturePrimitiveColumn F A
  have prim : QuadratureSpatialJet D P AP B := quadrature_primitive_spatial_jet Z0 K1 j
  have maps : MapsTo P D (Icc (-B) B) := fun p hp=>abs_le.mp (prim.value p hp)
  have e := ctl maps prim
  have col : (fun p=>(fderiv ℝ E (P p)).comp (AP p))=quadratureKernelColumn U f w r := by
    funext p
    have d := ((hasDerivAt_id' (P p)).neg.exp)
    have h := d.hasFDerivAt.fderiv
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply,show fderiv ℝ E (P p)=_ from h]
    simp [quadratureKernelColumn,AP,P,fixedRadiusNormalKernel,responseKernel,quadraturePrimitive,F]
    ring
  rw [col] at e
  exact e

def fixedRadiusWeightedSource {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  fixedRadiusNormalKernel U f w r p * fixedRadiusSourceDensity T U f w r p

def quadratureWeightedSourceColumn {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) :=
  quadratureProductColumn (fixedRadiusNormalKernel U f w r) (fixedRadiusSourceDensity T U f w r)
    (quadratureKernelColumn U f w r) (quadratureSourceColumn T U f w r)

/-- Both cell densities and the kernel itself have uniform joint
columns and spatial Lipschitz differentials, on the entire retained
buffer. This includes the full signed cubic contraction. -/
theorem actual_fixed_radius_quadrature_integrands {n : ℕ} {T : Table n} {U : Uniform}
    {d r h0 B Kflow : ℝ} (valid : U.valid) (B1 : 1≤B) (ord : orderTwo T)
    (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (faces : HermiteMixedFaces T U d r h0 B) (Kf0 : 0≤Kflow) :
    ∃ K≥1, ∀ (f : Selection) (w : Wing),
      ActualFlowComparatorGeometry U f w r →
      (∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) →
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
        (quadratureRateColumn U f w r) K ∧
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalKernel U f w r)
        (quadratureKernelColumn U f w r) K ∧
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusWeightedSource T U f w r)
        (quadratureWeightedSourceColumn T U f w r) K ∧
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2)
        (quadratureSpeedColumn U f w r) K := by
  obtain ⟨K,K1,j⟩ := actual_fixed_radius_normal_source_jets valid B1 ord rows inv faces Kf0
  obtain ⟨E,E1,g⟩ := quadrature_kernel_jet_uniform U valid faces.radius.1 K1
  let M := max (max K E) (quadratureSpeedBudget U r Kflow)
  have M1 : 1≤M := K1.trans ((le_max_left K E).trans (le_max_left ..))
  let C := 4*M^2
  have MC : M≤C := by
    unfold C
    nlinarith only [mul_le_mul_of_nonneg_right M1 (zero_le_one.trans M1),M1]
  refine ⟨C,M1.trans MC,?_⟩
  intro f w geom param
  obtain ⟨a,b⟩ := j f w geom param
  have k := g f w a
  have aM := a.mono Subset.rfl ((le_max_left K E).trans (le_max_left (max K E) (quadratureSpeedBudget U r Kflow)))
  have kM := k.mono Subset.rfl ((le_max_right K E).trans (le_max_left (max K E) (quadratureSpeedBudget U r Kflow)))
  have bM := b.mono Subset.rfl ((le_max_left K E).trans (le_max_left (max K E) (quadratureSpeedBudget U r Kflow)))
  have d := actual_fixed_radius_quadrature_speed valid faces.radius.1 faces.radius.2 Kf0 geom param
  exact ⟨aM.mono Subset.rfl MC,kM.mono Subset.rfl MC,kM.mul M1 bM,d.mono Subset.rfl ((le_max_right ..).trans MC)⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

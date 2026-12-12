module
public import RKPilot.GeneralTableau.AdmissionPhysicalJets
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.StageMap

/-! Two exact zero faces remove the apparent singular factor in all
finite jets of the actual divided RK increments. The estimate uses
the mixed radius-squared / signed-step derivative of the continuous
jet of the original stage output, not an order condition or a
finite-difference substitute for a graph derivative. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets
open scoped ContDiff Topology BigOperators
noncomputable section

section MixedFace
variable {E Y P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem slice_jet {f : E × P → Y} {x : E} {p : P}
    (reg : ContDiffAt ℝ ω f (x,p)) (k : ℕ) :
    iteratedFDeriv ℝ k (fun a => f (a,p)) x =
      (iteratedFDeriv ℝ k f (x,p)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ E P) := by
  let L := ContinuousLinearMap.inl ℝ E P
  let g := fun a : E × P => f (a+(0,p))
  have ep : L x+(0,p)=(x,p) := by simp [L]
  have gp : ContDiffAt ℝ ω g (L x) :=
    (ep.symm ▸ reg).comp (L x) (by fun_prop)
  let O := {a | ContDiffAt ℝ ω g a}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun a ha => ha.eventually (by simp)
  have regO : ContDiffOn ℝ ω g O := fun a ha => ha.contDiffWithinAt
  have hL := op.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right regO op.uniqueDiffOn hL.uniqueDiffOn gp
    (show (↑k : ℕ∞ω) ≤ ω by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hL (show x ∈ L ⁻¹' O from gp),
    iteratedFDerivWithin_of_isOpen _ op (show L x ∈ O from gp)] at e
  change iteratedFDeriv ℝ k (g ∘ L) x =
    (iteratedFDeriv ℝ k g (L x)).compContinuousLinearMap (fun _ => L) at e
  have eq : (g ∘ L) = fun a => f (a,p) := by funext a; simp [g,L]
  rw [eq,show iteratedFDeriv ℝ k g (L x) = iteratedFDeriv ℝ k f (x,p) by
    unfold g; rw [iteratedFDeriv_comp_add_right]; simp [L]] at e
  exact e

/-- A bound on D^(k+2) of the genuine joint function pays both small
factors in the k-th base jet. The zero conditions are equalities of
functions on neighbourhoods of the base point, including when that
point is on a closed face of the buffered collar. -/
theorem mixed_face_jet {f : E × Plane → Y} {x : E} {a h C : ℝ}
    (a0 : 0≤a) (h0 : 0≤h) (C0 : 0≤C) (k : ℕ)
    (reg : ∀ v∈Icc 0 a, ∀ t∈Icc (-h) h, ContDiffAt ℝ ω f (x,(v,t)))
    (bound : ∀ v∈Icc 0 a, ∀ t∈Icc (-h) h, ‖iteratedFDeriv ℝ (k+2) f (x,(v,t))‖≤C)
    (faceV : ∀ t∈Icc (-h) h, (fun q => f (q,(0,t))) =ᶠ[𝓝 x] fun _ => 0)
    (faceT : ∀ v∈Icc 0 a, (fun q => f (q,(v,0))) =ᶠ[𝓝 x] fun _ => 0)
    {ν τ : ℝ} (hv : ν∈Icc 0 a) (ht : τ∈Icc (-h) h) :
    ‖iteratedFDeriv ℝ k (fun q => f (q,(ν,τ))) x‖≤C*ν*|τ| := by
  let I := Icc (0:ℝ) a
  let J := Icc (-h) h
  let D := ({x}:Set E) ×ˢ (I ×ˢ J)
  let g := iteratedFDeriv ℝ k f
  let d := fderiv ℝ g
  have zI : (0:ℝ)∈I := ⟨le_rfl,a0⟩
  have zJ : (0:ℝ)∈J := ⟨by linarith only [h0],h0⟩
  have conv : Convex ℝ D := (convex_singleton x).prod ((convex_Icc ..).prod (convex_Icc ..))
  have regular (p : E × Plane) (hp : p∈D) : ContDiffAt ℝ ω f p := by
    have eq : p.1=x := hp.1
    rw [show p=(x,(p.2.1,p.2.2)) by ext <;> simp [eq]]
    exact reg _ hp.2.1 _ hp.2.2
  have bd (p : E × Plane) (hp : p∈D) : ‖iteratedFDeriv ℝ (k+2) f p‖≤C := by
    have eq : p.1=x := hp.1
    rw [show p=(x,(p.2.1,p.2.2)) by ext <;> simp [eq]]
    exact bound _ hp.2.1 _ hp.2.2
  have lip (p q : E × Plane) (hp : p∈D) (hq : q∈D) : ‖d p-d q‖≤C*‖p-q‖ := by
    have e := conv.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (regular u hu).differentiableAt_iteratedFDeriv (m := k+1) (by simp))
      (fun u hu => by rw [norm_fderiv_iteratedFDeriv]; exact bd u hu) hq hp
    unfold d g
    rw [fderiv_iteratedFDeriv,Function.comp_apply,Function.comp_apply]
    let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E × Plane) Y
    change ‖A (iteratedFDeriv ℝ (k+1) f p)-A (iteratedFDeriv ℝ (k+1) f q)‖≤_
    rw [← A.map_sub,A.norm_map]
    exact e
  let col := ((0,(1,0)):E × Plane)
  have ncol : ‖col‖=1 := by simp [col,Prod.norm_def]
  let G := fun v : ℝ => g (x,(v,τ))-g (x,(v,0))
  have good (v : ℝ) (vl : v∈Icc 0 ν) : v∈I := ⟨vl.1,vl.2.trans hv.2⟩
  have der (v : ℝ) (vl : v∈Icc 0 ν) :
      HasDerivAt G ((d (x,(v,τ))-d (x,(v,0))) col) v := by
    have line (t : ℝ) : HasDerivAt (fun s : ℝ => (x,(s,t))) col v :=
      (hasDerivAt_const v x).prodMk ((hasDerivAt_id' v).prodMk (hasDerivAt_const v t))
    have d1 := ((reg v (good v vl) τ ht).differentiableAt_iteratedFDeriv (m := k) (by simp)).hasFDerivAt
    have d0 := ((reg v (good v vl) 0 zJ).differentiableAt_iteratedFDeriv (m := k) (by simp)).hasFDerivAt
    exact (d1.comp_hasDerivAt v (line τ)).sub (d0.comp_hasDerivAt v (line 0))
  have normDer (v : ℝ) (vl : v∈Icc 0 ν) : ‖(d (x,(v,τ))-d (x,(v,0))) col‖≤C*|τ| := by
    have e := lip (x,(v,τ)) (x,(v,0)) ⟨rfl,good v vl,ht⟩ ⟨rfl,good v vl,zJ⟩
    have n : ‖((x,(v,τ)):E × Plane)-(x,(v,0))‖ = |τ| := by simp [Prod.norm_def,Real.norm_eq_abs]
    rw [n] at e
    simpa only [ncol,mul_one] using (d (x,(v,τ))-d (x,(v,0))).le_of_opNorm_le e col
  have mixed := (convex_Icc (0:ℝ) ν).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (der v hv).hasDerivWithinAt) normDer ⟨le_rfl,hv.1⟩ ⟨hv.1,le_rfl⟩
  have mix : ‖g (x,(ν,τ))-g (x,(ν,0))-(g (x,(0,τ))-g (x,(0,0)))‖≤C*ν*|τ| := by
    change ‖G ν-G 0‖≤_
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hv.1] at mixed
    exact mixed.trans_eq (by ring)
  have zero_jet {v t : ℝ} (hV : v∈I) (hT : t∈J)
      (e : (fun q => f (q,(v,t))) =ᶠ[𝓝 x] fun _ => 0) (dir : Fin k → E) :
      g (x,(v,t)) (fun i => (dir i,0))=0 := by
    have eq := (e.iteratedFDeriv ℝ k).eq_of_nhds
    rw [slice_jet (reg v hV t hT) k] at eq
    have zz : iteratedFDeriv ℝ k (fun _ : E => (0:Y)) x = 0 := by
      by_cases nz : k=0
      · subst k
        apply norm_eq_zero.mp
        rw [norm_iteratedFDeriv_zero,norm_zero]
      · rw [iteratedFDeriv_const_of_ne nz,Pi.zero_apply]
    rw [zz] at eq
    exact congrArg (fun A : E [×k]→L[ℝ] Y => A dir) eq
  rw [slice_jet (reg ν hv τ ht)]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (mul_nonneg C0 hv.1) (abs_nonneg _))
  intro dir
  let dir' := fun i : Fin k => ((dir i,0):E × Plane)
  have z1 := zero_jet hv zJ (faceT ν hv) dir
  have z2 := zero_jet zI ht (faceV τ ht) dir
  have z3 := zero_jet zI zJ (faceT 0 zI) dir
  have e := (g (x,(ν,τ))-g (x,(ν,0))-(g (x,(0,τ))-g (x,(0,0)))).le_of_opNorm_le mix dir'
  change ‖g (x,(ν,τ)) dir'‖≤_
  simpa only [sub_apply,dir',z1,z2,z3,sub_zero,
    show ∀ v : E, ‖(v,(0:Plane))‖=‖v‖ by intro v; simp [Prod.norm_def]] using e

end MixedFace

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
  {φ : Data ρ → ℝ → ℝ} {R H A d K η B W : ℝ}

theorem zero_step_increment {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (d ν : ℝ) (q : BaseInput) :
    rawIncrement T J φ d (q,(ν,0))=0 := by
  unfold rawIncrement jointOutput chartOutput stepOutput chartInput liftHeight
  apply Prod.ext <;> simp

theorem zero_radius_germ (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W) {J : Data ρ} (hj : J∈G)
    (δ8 : U.δ≤1/8) {θ : F.Param} {w : Wing} {τ : ℝ} (ht : |τ|≤H)
    {q : BaseInput} (hx : |q.1.1|<3*U.δ) :
    (fun s : BaseInput => rawIncrement (oriented (F.atParam θ) w) J (φ J) d (s,(0,τ)))
      =ᶠ[𝓝 q] fun _ => 0 := by
  let T := oriented (F.atParam θ) w
  obtain ⟨row,_⟩ := geo.tables θ w
  have dp := geo.field.radius_pos
  have kp := zero_le_one.trans geo.field.bound_one
  have bp := zero_le_one.trans geo.budget
  have small : |τ| * B*K≤1/2 :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht bp) kp).trans geo.steps).trans
      (by linarith only [δ8])
  have slice := field_slice hΩ hn geo.field geo.tolerance.1 hj (ν := 0) (lam := 0)
    (by simp : (0:ℝ)∈Icc 0 1) dp.le (by simpa using dp.le)
  filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const).mem_nhds hx] with s hs
  let p : Plane := (s.1.1,φ J s.1.1)
  have pbd : ‖p‖ < d := by
    rw [Prod.norm_def,max_lt_iff]
    exact ⟨hs.trans (geo.room.trans (by linarith only [dp])),
      ((geo.graph J hj _ hs.le).1).trans_lt (by linarith only [dp])⟩
  have eq : vector J 0 0 p=0 :=
    Prod.ext (geo.graph J hj _ hs.le).2.1 (by simp [vector])
  let ss : Fin (F.stages θ.1) → Plane := fun _ => p
  have ssbd : ‖ss‖ < d := (pi_norm_lt_iff dp).mpr fun _ => pbd
  have rows : Stages T.1 (vector J 0 0) τ p ss := by
    intro i
    simp [ss,eq]
  have uniq (u : Fin (F.stages θ.1) → Plane) (hu : ‖u‖<d)
      (rw : Stages T.1 (vector J 0 0) τ p u) : u=ss := by
    have c := update_contraction (p := (τ,p)) kp row slice.lip small hu.le ssbd.le
    rw [show stageUpdate T.1 (vector J 0 0) (τ,p) u=u from (funext rw).symm,
      show stageUpdate T.1 (vector J 0 0) (τ,p) ss=ss from (funext rows).symm] at c
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [c]))
  have stage : jointStages T J (φ J) d (s,(0,τ))=ss := by
    unfold jointStages chartStages chartInput liftHeight
    simpa [p] using boxStages_eq ssbd rows uniq
  have out : jointOutput T J (φ J) d (s,(0,τ))=p := by
    rw [joint_output_formula,stage]
    simp [jointInput,chartInput,liftHeight,p,ss,signedRate,jointRate,eq]
  change rawIncrement T J (φ J) d (s,(0,τ))=0
  unfold rawIncrement
  rw [out]
  simp [p]

set_option maxHeartbeats 900000 in
/-- Uniform higher raw divided increment estimates in exactly the
coordinates used by StripHessian and the parent completed collar map.
The bound controls all joint derivatives in (x,L,v), including the
mixed derivatives, through any prescribed finite order. -/
theorem uniform_divided_increment_jets (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (δ8 : U.δ≤1/8) (A1 : 1≤A) (Hp : 0<H) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ J∈G, ∀ θ : F.Param, ∀ w, ∀ r∈Ioc 0 R, r≤1/2 →
      ∀ h∈Icc 0 (H/2), ∀ z∈chartRectangle U, ∀ v, |v|≤A+1 →
        let p := fun s : BaseInput => chartOutput (oriented (F.atParam θ) w) J (φ J) d
          (r^2) (w.sign*h) s.2 s.1
        JetBound (𝕜 := ℝ) m (C*h*r^2) (fun s => (p s).1-s.1.1) (z,v) ∧
        JetBound (𝕜 := ℝ) m (C*h) (fun s => dividedHeight (φ J) (r^2) (p s)-s.2) (z,v) := by
  obtain ⟨C,C1,raw⟩ := uniform_raw_increment_jets hΩ hn geo valid δ8 A1 Hp (m+2)
  refine ⟨C,C1,?_⟩
  intro J hj θ w r hr rhalf h hh z hz v hv
  let T := oriented (F.atParam θ) w
  let f := rawIncrement T J (φ J) d
  let τ := w.sign*h
  let g := fun s : BaseInput => f (s,(r^2,τ))
  have τh : |τ|=h := by cases w <;> simp [τ,Wing.sign,abs_of_nonneg hh.1]
  have ht : τ∈Icc (-h) h := abs_le.mp τh.le
  have reg (q : ℝ) (hq : q∈Icc 0 (r^2)) (t : ℝ) (ht : t∈Icc (-h) h) :
      ContDiffAt ℝ ω f ((z,v),(q,t)) :=
    (raw J hj θ w r hr rhalf h hh z hz v hv q hq t ht).regular
  have hH : h≤H := by linarith only [hh.2,Hp]
  have r2 := sq_pos_of_pos hr.1
  have jet : JetBound (𝕜 := ℝ) m (C*h*r^2) g (z,v) := by
    refine ⟨(reg _ ⟨r2.le,le_rfl⟩ _ ht).comp (f := fun s : BaseInput => (s,(r^2,τ))) (z,v) (by fun_prop),?_⟩
    intro k hk
    have mixed := mixed_face_jet (f := f) (x := (z,v)) r2.le hh.1 (zero_le_one.trans C1) k reg
      (fun q hq t ht => (raw J hj θ w r hr rhalf h hh z hz v hv q hq t ht).bound (k+2) (by omega))
      (fun t ht => zero_radius_germ hΩ hn geo hj δ8 (θ := θ) (w := w)
        ((abs_le.mpr ht).trans hH) (by linarith only [abs_le.mpr hz.1,valid.1]))
      (fun q _ => Eventually.of_forall fun s => zero_step_increment T J (φ J) d q s)
      ⟨r2.le,le_rfl⟩ ht
    exact mixed.trans_eq (by rw [τh]; ring)
  let fstp := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndp := ContinuousLinearMap.snd ℝ ℝ ℝ
  have jf := jet.map fstp (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simpa [fstp] using norm_fst_le a))
  have jn := jet.map sndp (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simpa [sndp] using norm_snd_le a))
  refine ⟨jf,?_⟩
  have sc := jet_scale (1/r^2) jn
  have eq : (fun s : BaseInput => (1/r^2) • (sndp ∘ g) s) =
      fun s : BaseInput => dividedHeight (φ J) (r^2) (chartOutput T J (φ J) d (r^2) τ s.2 s.1)-s.2 := by
    funext s
    change (1/r^2)*((chartOutput T J (φ J) d (r^2) τ s.2 s.1).2 - φ J (chartOutput T J (φ J) d (r^2) τ s.2 s.1).1 - r^2*s.2) = _
    unfold dividedHeight
    field_simp [hr.1.ne']
  rw [eq] at sc
  exact sc.mono le_rfl (by rw [abs_of_nonneg (by positivity : 0≤1/r^2)]; field_simp [hr.1.ne']; exact le_rfl)

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

module
public import RKPilot.GeneralTableau.AdmissionBridgeRawJets
public import RKPilot.GeneralTableau.AdmissionGraphChainRule
public import RKPilot.GeneralTableau.BridgeGlueMesh

/-! Scaled high-jet bounds on the actual step before any graph is
transported. The normal coordinate here is the uncentered divided
height (y-φ(x))/r². It avoids differentiating a singular quotient for
the reference at the fold. The pure longitudinal derivatives use the
two zero faces; all other terms pay at least one physical r² direction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets InnerProjection OverlapOrbit CoupledTransport.SelectedWing
open scoped ContDiff Topology BigOperators
noncomputable section

/-- Inward bridge coordinates: outward scaled abscissa, true L,
and uncentered divided height. -/
def bridgeInput (w : Wing) (r : ℝ) : BaseInput →L[ℝ] BaseInput :=
  ((((outward w*r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
    (ContinuousLinearMap.snd ℝ Plane ℝ)

def longitudinalInput (w : Wing) (r : ℝ) : BaseInput →L[ℝ] BaseInput :=
  (((outward w*r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : Plane →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.fst ℝ Plane ℝ) |>.prod (0 : BaseInput →L[ℝ] ℝ)

def offsetInput (ν : ℝ) : BaseInput →L[ℝ] Plane × Plane :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
    (ν • ContinuousLinearMap.snd ℝ Plane ℝ)).prod
    ((0 : BaseInput →L[ℝ] ℝ).prod
      (ν • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ))))

def offsetOrigin (ν : ℝ) : Plane × Plane := ((0,0),(ν,0))

theorem bridgeInput_apply (w : Wing) (r : ℝ) (q : BaseInput) :
    bridgeInput w r q = ((outward w*r*q.1.1,q.1.2),q.2) := rfl

theorem longitudinalInput_apply (w : Wing) (r : ℝ) (q : BaseInput) :
    longitudinalInput w r q = ((outward w*r*q.1.1,0),0) := rfl

theorem offsetInput_apply (ν : ℝ) (q : BaseInput) :
    offsetInput ν q = ((q.1.1,ν*q.2),(0,ν*q.1.2)) := rfl

theorem bridgeInput_norm {r : ℝ} (rp : 0≤r) (r1 : r≤1) (w : Wing) :
    ‖bridgeInput w r‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [bridgeInput_apply,one_mul]
  have h : |outward w*r*q.1.1|≤‖q‖ := by
    rw [abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],
      one_mul,abs_of_nonneg rp]
    exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans ((norm_fst_le _).trans (norm_fst_le q))
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h,(norm_snd_le q.1).trans (norm_fst_le q)⟩,norm_snd_le q⟩

theorem longitudinalInput_norm {r : ℝ} (rp : 0≤r) (w : Wing) :
    ‖longitudinalInput w r‖≤r := by
  apply ContinuousLinearMap.opNorm_le_bound _ rp
  intro q
  rw [longitudinalInput_apply]
  have h : |outward w*r*q.1.1|≤r*‖q‖ := by
    rw [abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,abs_of_nonneg rp]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (norm_fst_le q)) rp
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h,by simp [mul_nonneg rp (norm_nonneg q)]⟩,
    by simp [mul_nonneg rp (norm_nonneg q)]⟩

theorem offset_bridge_norms {r : ℝ} (rp : 0≤r) (r1 : r≤1) (w : Wing) :
    ‖(offsetInput (r^2)).comp (bridgeInput w r)‖≤r ∧
    ‖(offsetInput (r^2)).comp (longitudinalInput w r)‖≤r ∧
    ‖(offsetInput (r^2)).comp (bridgeInput w r)-
      (offsetInput (r^2)).comp (longitudinalInput w r)‖≤r^2 := by
  have rv : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp]
  have first (q : BaseInput) : |outward w*r*q.1.1|≤r*‖q‖ := by
    rw [abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,abs_of_nonneg rp]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (norm_fst_le q)) rp
  have height (q : BaseInput) : |r^2*q.2|≤r^2*‖q‖ := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (norm_snd_le q) (sq_nonneg r)
  have det (q : BaseInput) : |r^2*q.1.2|≤r^2*‖q‖ := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le q.1).trans (norm_fst_le q)) (sq_nonneg r)
  have z (q : BaseInput) : |(0:ℝ)|≤r*‖q‖ := by simp [mul_nonneg rp (norm_nonneg q)]
  have z2 (q : BaseInput) : |(0:ℝ)|≤r^2*‖q‖ := by simp [mul_nonneg (sq_nonneg r) (norm_nonneg q)]
  have vr (q : BaseInput) := mul_le_mul_of_nonneg_right rv (norm_nonneg q)
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ rp
    intro q
    rw [ContinuousLinearMap.comp_apply,bridgeInput_apply,offsetInput_apply]
    exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨first q,(height q).trans (vr q)⟩,
      norm_prod_le_iff.mpr ⟨z q,(det q).trans (vr q)⟩⟩
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ rp
    intro q
    rw [ContinuousLinearMap.comp_apply,longitudinalInput_apply,offsetInput_apply]
    simp only [mul_zero]
    exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨first q,z q⟩,norm_prod_le_iff.mpr ⟨z q,z q⟩⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg r)
    intro q
    rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      bridgeInput_apply,longitudinalInput_apply,offsetInput_apply,offsetInput_apply]
    have eq : (((outward w*r*q.1.1,r^2*q.2),((0:ℝ),r^2*q.1.2)):Plane × Plane)-
        ((outward w*r*q.1.1,r^2*0),(0,r^2*0))=((0,r^2*q.2),(0,r^2*q.1.2)) := by ext <;> simp
    rw [eq]
    exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨z2 q,height q⟩,norm_prod_le_iff.mpr ⟨z2 q,det q⟩⟩

section Multilinear
variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem affine_jet_norm {g : F → Y} {L : E →L[ℝ] F} {c : F} {x : E} {k : ℕ}
    (reg : ContDiffAt ℝ (↑k) g (c+L x)) {B a : ℝ} (B0 : 0≤B)
    (bound : ‖iteratedFDeriv ℝ k g (c+L x)‖≤B) (op : ‖L‖≤a) :
    ‖iteratedFDeriv ℝ k (fun t => g (c+L t)) x‖≤B*a^k := by
  rw [affine_jet L c x k reg]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul bound (pow_le_pow_left₀ (norm_nonneg _) op _) (by positivity) B0

/-- A change of affine direction maps changes a k-linear derivative
by a sum of k terms, each with one difference direction. The bound
retains the product of the k argument norms, not their maximum. -/
theorem multilinear_direction_difference {k : ℕ}
    (M : F [×k]→L[ℝ] Y) (L P : E →L[ℝ] F) {a b C : ℝ}
    (a0 : 0≤a) (b0 : 0≤b) (lm : ‖L‖≤a) (pm : ‖P‖≤a)
    (delta : ‖L-P‖≤b) (bound : ‖M‖≤C) :
    ‖M.compContinuousLinearMap (fun _ => L)-
      M.compContinuousLinearMap (fun _ => P)‖≤C*k*b*a^(k-1) := by
  classical
  have C0 := (norm_nonneg _).trans bound
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  change ‖M (fun i => L (v i))-M (fun i => P (v i))‖≤_
  refine (M.norm_image_sub_le' _ _).trans ?_
  have term (i : Fin k) :
      ∏ j : Fin k, (if j=i then ‖L (v i)-P (v i)‖ else max ‖L (v j)‖ ‖P (v j)‖) ≤
        b*a^(k-1)*∏ j, ‖v j‖ := by
    calc
      _ ≤ ∏ j : Fin k, (if j=i then b else a)*‖v j‖ := by
        apply Finset.prod_le_prod₀
        · intro j _; split_ifs <;> positivity
        · intro j _
          by_cases e : j=i
          · subst j
            simp only [ite_true]
            exact (L-P).le_of_opNorm_le delta (v i)
          · simp only [ite_eq_right e]
            exact max_le (L.le_of_opNorm_le lm _) (P.le_of_opNorm_le pm _)
      _ = _ := by
        rw [Finset.prod_mul_distrib,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true]
        rw [show (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, (if j=i then b else a)) =
            ∏ _j ∈ (Finset.univ : Finset (Fin k)).erase i, a from
          Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)]
        simp [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => term i)
  calc
    _ ≤ C*(∑ _i : Fin k, b*a^(k-1)*∏ j, ‖v j‖) :=
      mul_le_mul bound sum (by positivity) C0
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end Multilinear

/-- The uncentered normal increment as a composition of the undivided
physical increment in the free coordinates. This is a function identity,
so its use in differentiation is valid through all finite orders. -/
theorem normal_increment_free {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r h : ℝ) (rp : 0<r) :
    (fun s : BaseInput => dividedHeight φ (r^2) (rawOutput T J φ w d (r^2) h s)-s.2) =
      fun s => (1/r^2)*(freeIncrement (oriented T w) J φ d
        (offsetOrigin (r^2)+offsetInput (r^2) s,w.sign*h)).2 := by
  funext s
  have id : freeOutput (oriented T w) J φ d
      (offsetOrigin (r^2)+offsetInput (r^2) s,w.sign*h) =
      rawOutput T J φ w d (r^2) h s := by
    unfold freeOutput freeStages rawOutput chartOutput chartStages
    simp [offsetOrigin,offsetInput_apply,freePoint,chartInput,liftHeight]
  unfold freeIncrement
  rw [id]
  simp only [offsetOrigin,offsetInput_apply,Prod.fst_add,Prod.snd_add,zero_add]
  unfold dividedHeight
  field_simp [rp.ne']

def bridgeBase {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (d r h : ℝ) (q : BaseInput) : Plane :=
  (outward w*(rawOutput T J φ w d (r^2) h (bridgeInput w r q)).1/r,q.1.2)

def bridgeNormal {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (d r h : ℝ) (q : BaseInput) : ℝ :=
  dividedHeight φ (r^2) (rawOutput T J φ w d (r^2) h (bridgeInput w r q))

/-- The two higher ambient bounds required before differentiating the
graph identity. The base increment is bounded through every order,
and the higher normal derivatives through all orders ≥2. -/
structure BridgeAmbient {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (d r h C : ℝ) (k : ℕ) (q : BaseInput) : Prop where
  base_increment : JetBound (𝕜 := ℝ) k (C*h*r)
    (fun s => bridgeBase T J φ w d r h s-s.1) q
  normal_regular : ContDiffAt ℝ ω (bridgeNormal T J φ w d r h) q
  normal_high : ∀ j, 2≤j → j≤k →
    ‖iteratedFDeriv ℝ j (bridgeNormal T J φ w d r h) q‖≤C*h*r

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
  {φ : Data ρ → ℝ → ℝ} {R H A d K η B W : ℝ}

set_option maxHeartbeats 5000000 in
theorem uniform_bridge_ambient_jets (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (δ8 : U.δ≤1/8) (A1 : 1≤A) (Hp : 0<H) (m : ℕ) :
    ∃ C≥(1:ℝ), ∀ J∈G, ∀ θ : F.Param, ∀ w, ∀ r∈Ioc 0 R, r≤1/2 →
      ∀ h∈Icc 0 (H/2), ∀ q : BaseInput,
        (bridgeInput w r q).1∈chartRectangle U → |q.2|≤A+1 →
        BridgeAmbient (F.atParam θ) J (φ J) w d r h C m q := by
  obtain ⟨D,D1,divided⟩ := uniform_divided_increment_jets hΩ hn geo valid δ8 A1 Hp m
  obtain ⟨E,E1,free⟩ := uniform_free_increment_jets hΩ hn geo valid δ8 Hp (m+1)
  have D0 := zero_le_one.trans D1
  have E0 := zero_le_one.trans E1
  let C := D+(m:ℝ)*E
  have C1 : 1≤C := D1.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C,C1,?_⟩
  intro J hj θ w r hr rh h hh q hq hv
  let T := F.atParam θ
  let ν := r^2
  let τ := w.sign*h
  let L := bridgeInput w r
  let P := longitudinalInput w r
  let L' := offsetInput ν
  let c := offsetOrigin ν
  let p := L q
  let s := c+L' p
  let X := bridgeBase T J (φ J) w d r h
  let V := bridgeNormal T J (φ J) w d r h
  let f := fun a : BaseInput => dividedHeight (φ J) ν (rawOutput T J (φ J) w d ν h a)-a.2
  let g := fun a : Plane × Plane => (freeIncrement (oriented T w) J (φ J) d (a,τ)).2
  have rp : 0<r := hr.1
  have vp : 0<ν := sq_pos_of_pos rp
  have r1 : r≤1 := rh.trans (by norm_num)
  have Lb := bridgeInput_norm rp.le r1 w
  have Pb := longitudinalInput_norm rp.le w
  obtain ⟨lbound,pbound,difference⟩ := offset_bridge_norms rp.le r1 w
  have ht : |τ|=h := by cases w <;> simp [τ,Wing.sign,abs_of_nonneg hh.1]
  obtain ⟨jx,jv⟩ := divided J hj θ w r hr rh h hh p.1 hq p.2 hv
  have eqf : f=fun a => ν⁻¹*g (c+L' a) := by
    simpa only [one_div] using normal_increment_free T J (φ J) w d r h rp
  have seq : s=((p.1.1,r^2*p.2),(r^2,r^2*p.1.2)) := by
    unfold s c L'
    simp [ν,offsetOrigin,offsetInput_apply]
  have rg : ∀ t∈Icc (-h) h,
      ContDiffAt ℝ ω (freeIncrement (oriented T w) J (φ J) d) (s,t) := by
    intro t ht
    have j := free J hj θ w r hr rh h hh p.1 hq p.2 hv t ht
    rw [seq]
    exact j.regular
  have dg (k : ℕ) (hk : k≤m) : ‖iteratedFDeriv ℝ k g s‖≤E*h := by
    let R₀ := freeIncrement (oriented T w) J (φ J) d
    have j := time_face_jet hh.1 (zero_le_one.trans E1) k rg
      (fun t ht => by
        have j := (free J hj θ w r hr rh h hh p.1 hq p.2 hv t ht).bound (k+1) (by omega)
        rw [seq]
        exact j)
      (Eventually.of_forall fun a => free_increment_zero_step (oriented T w) J (φ J) d a) (abs_le.mp ht.le)
    let pr := ContinuousLinearMap.snd ℝ ℝ ℝ
    have prb : ‖pr‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simpa [pr] using norm_snd_le a)
    let slice := fun a : Plane × Plane => R₀ (a,τ)
    have sr : ContDiffAt ℝ ω slice s := (rg τ (abs_le.mp ht.le)).comp (f := fun a : Plane × Plane => (a,τ)) s
      (by fun_prop)
    have qr := pr.norm_iteratedFDeriv_comp_left (f := slice) (x := s) (n := k) sr (by simp)
    change ‖iteratedFDeriv ℝ k g s‖≤_ at qr
    exact qr.trans ((mul_le_mul prb j (norm_nonneg _) zero_le_one).trans_eq (by rw [ht,one_mul]))
  have greg : ContDiffAt ℝ ω g s :=
    ((rg τ (abs_le.mp ht.le)).comp (f := fun a : Plane × Plane => (a,τ)) s
      (by fun_prop)).snd
  let Out := fun a : BaseInput => (rawOutput T J (φ J) w d ν h a).1-a.1.1
  let pr : ℝ →L[ℝ] Plane := (outward w/r) • ContinuousLinearMap.inl ℝ ℝ ℝ
  have pn : ‖pr‖≤1/r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro t
    simp only [pr,smul_apply,ContinuousLinearMap.inl_apply,norm_smul,
      Real.norm_eq_abs,abs_div,show |outward w|=1 by cases w <;> norm_num [outward],abs_of_pos rp,
      Prod.norm_def,norm_zero,max_eq_left (abs_nonneg t)]
    exact le_rfl
  have baseeq : (fun a => X a-a.1) = fun a => pr (Out (L a)) := by
    funext a
    have sg : outward w*outward w=1 := by cases w <;> norm_num [outward]
    apply Prod.ext
    · change outward w*(rawOutput T J (φ J) w d ν h (L a)).1/r-a.1.1 =
        outward w/r*((rawOutput T J (φ J) w d ν h (L a)).1-(L a).1.1)
      rw [show (L a).1.1=outward w*r*a.1.1 from rfl]
      field_simp [rp.ne']
      linear_combination (r*a.1.1) * sg
    · simp [X,bridgeBase,pr]
  have jOut : JetBound (𝕜 := ℝ) m (D*h*ν) Out p := jx
  have xreg : ContDiffAt ℝ ω (Out ∘ L) q := jOut.regular.comp q L.contDiff.contDiffAt
  have basej : JetBound (𝕜 := ℝ) m (C*h*r) (fun a => X a-a.1) q := by
    rw [baseeq]
    refine ⟨pr.contDiff.contDiffAt.comp q xreg,fun k hk => ?_⟩
    have compb : ‖iteratedFDeriv ℝ k (Out ∘ L) q‖≤D*h*ν := by
      have e := affine_jet_norm (g := Out) (L := L) (c := 0) (x := q) (k := k)
        (by rw [zero_add]; exact jOut.regular.of_le (by simp))
        (B := D*h*ν) (mul_nonneg (mul_nonneg D0 hh.1) vp.le) (by rw [zero_add]; exact jOut.bound k hk) Lb
      rw [show (fun t => Out (0+L t))=Out ∘ L from funext fun t => by rw [zero_add]; rfl,
        show (1:ℝ)^k=1 by simp,mul_one] at e
      exact e
    have e := pr.norm_iteratedFDeriv_comp_left (f := Out ∘ L) xreg (by simp : (↑k:ℕ∞ω)≤ω)
    refine e.trans ((mul_le_mul pn compb (norm_nonneg _) (one_div_nonneg.mpr rp.le)).trans ?_)
    rw [show 1/r*(D*h*ν)=D*h*r by dsimp [ν]; field_simp [rp.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) E0) : D≤C) hh.1) rp.le
  have jf : JetBound (𝕜 := ℝ) m (D*h) f p := jv
  have fregion := jf.regular
  have vid : V=fun a => f (L a)+a.2 := by
    funext a
    change dividedHeight (φ J) ν (rawOutput T J (φ J) w d ν h (L a)) =
      dividedHeight (φ J) ν (rawOutput T J (φ J) w d ν h (L a))-(L a).2+a.2
    rw [show (L a).2=a.2 from rfl]; ring
  have vreg : ContDiffAt ℝ ω V q := by
    rw [vid]
    exact (fregion.comp q L.contDiff.contDiffAt).add contDiffAt_snd
  refine ⟨basej,vreg,?_⟩
  intro k k2 km
  let M := iteratedFDeriv ℝ k g s
  let N := iteratedFDeriv ℝ k f p
  have idN : N=ν⁻¹ • M.compContinuousLinearMap (fun _ => L') := by
    change iteratedFDeriv ℝ k f p=_
    rw [eqf,show (fun a => ν⁻¹*g (c+L' a))=fun a => ν⁻¹ • g (c+L' a) by rfl]
    have rr : ContDiffAt ℝ (↑k) (fun a : BaseInput => g (c+L' a)) p :=
      (greg.of_le (by simp : (↑k:ℕ∞ω)≤ω)).comp (f := fun a => c+L' a) p (by fun_prop)
    rw [iteratedFDeriv_const_smul_apply' rr,affine_jet L' c p k (greg.of_le (by simp))]
  have base_der : iteratedFDeriv ℝ k (f ∘ L) q =
      N.compContinuousLinearMap (fun _ => L) := by
    simpa only [zero_add,Function.comp_def] using
      affine_jet L 0 q k (by simpa only [zero_add] using fregion.of_le (by simp : (↑k:ℕ∞ω)≤ω))
  have n0 : ‖N.compContinuousLinearMap (fun _ => P)‖≤ D*h*r^k := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul (jf.bound k km) (pow_le_pow_left₀ (norm_nonneg _) Pb _) (by positivity) (mul_nonneg D0 hh.1)
  have diff : ‖N.compContinuousLinearMap (fun _ => L)-N.compContinuousLinearMap (fun _ => P)‖≤ E*h*k*r^(k-1) := by
    have eq : N.compContinuousLinearMap (fun _ => L)-N.compContinuousLinearMap (fun _ => P)=
        ν⁻¹ • (M.compContinuousLinearMap (fun _ => L'.comp L)-M.compContinuousLinearMap (fun _ => L'.comp P)) := by
      rw [idN]
      ext a
      simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,smul_sub]
    rw [eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos vp]
    have d := multilinear_direction_difference M (L'.comp L) (L'.comp P)
      rp.le vp.le lbound pbound difference (dg k km)
    apply (mul_le_mul_of_nonneg_left d (by positivity)).trans_eq
    field_simp [vp.ne']
  have vv : iteratedFDeriv ℝ k V q = iteratedFDeriv ℝ k (f ∘ L) q := by
    have rr : ContDiffAt ℝ (↑k) (fun a : BaseInput => f (L a)) q :=
      (fregion.comp q L.contDiff.contDiffAt).of_le (by simp)
    rw [vid,fun_iteratedFDeriv_add_apply rr (contDiffAt_snd : ContDiffAt ℝ (↑k) Prod.snd q),
      show (Prod.snd : BaseInput→ℝ)=ContinuousLinearMap.snd ℝ Plane ℝ from rfl,
      linear_high_zero _ _ (by omega),add_zero]
    rfl
  rw [vv,base_der]
  have power1 : r^k≤r := by simpa using
    (pow_le_pow_of_le_one rp.le r1 (show 1≤k by omega))
  have power2 : r^(k-1)≤r := by simpa using
    (pow_le_pow_of_le_one rp.le r1 (show 1≤k-1 by omega))
  have b := (norm_le_norm_sub_add (N.compContinuousLinearMap (fun _ => L))
    (N.compContinuousLinearMap (fun _ => P))).trans (add_le_add diff n0)
  have kcast : (k:ℝ)≤m := by exact_mod_cast km
  exact b.trans (by dsimp [C]; nlinarith only [
    mul_le_mul_of_nonneg_left power1 (mul_nonneg (zero_le_one.trans D1) hh.1),
    mul_le_mul_of_nonneg_left power2 (show 0≤E*h*k from mul_nonneg (mul_nonneg E0 hh.1) (Nat.cast_nonneg k)),
    mul_le_mul_of_nonneg_right kcast (show 0≤E*h*r from mul_nonneg (mul_nonneg E0 hh.1) rp.le)])

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

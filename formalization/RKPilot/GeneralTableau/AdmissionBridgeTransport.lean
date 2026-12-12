module
public import RKPilot.GeneralTableau.AdmissionGraphBounds
public import RKPilot.GeneralTableau.BridgeTransportSum

/-! Local high-jet graph transport, with the exact principal normal
column and both principal terms of the base pullback. The finite inward
estimate has no constant depending on the number of cells or on h/r. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Physical ReferenceJets
open scoped ContDiff Topology BigOperators
noncomputable section

/-- Inverse derivative budget for a base increment whose derivative
has norm at most a≤1/2. No global inverse of the graph is needed. -/
theorem near_identity_inverse {A : Plane→L[ℝ] Plane} {a : ℝ}
    (_a0 : 0≤a) (ah : a≤1/2) (small : ‖A-ContinuousLinearMap.id ℝ Plane‖≤a) :
    ∃ E : Plane ≃L[ℝ] Plane, (E : Plane→L[ℝ] Plane)=A ∧
      ‖(E.symm : Plane→L[ℝ] Plane)‖≤(1-a)⁻¹ := by
  have ap : 0<1-a := by linarith
  have lower (v : Plane) : (1-a)*‖v‖≤‖A v‖ := by
    have b := (A-ContinuousLinearMap.id ℝ Plane).le_of_opNorm_le small v
    have c := norm_le_norm_sub_add v (A v)
    rw [show v-A v= -(A v-v) by abel,norm_neg] at c
    change ‖A v-v‖≤a*‖v‖ at b
    linarith only [b,c]
  have inj : Function.Injective A := by
    intro x y he
    have z := lower (x-y)
    rw [map_sub,he,sub_self,norm_zero] at z
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right z ap))
  have sur : Function.Surjective A := LinearMap.injective_iff_surjective.mp inj
  let E := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have eq : (E : Plane→L[ℝ] Plane)=A := ContinuousLinearEquiv.coe_ofBijective ..
  refine ⟨E,eq,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ap.le)
  intro v
  have b := lower (E.symm v)
  have e : A (E.symm v)=v := by rw [← eq]; exact E.apply_symm_apply v
  rw [e] at b
  rw [← div_eq_inv_mul]
  change ‖E.symm v‖≤‖v‖/(1-a)
  exact (le_div_iff₀ ap).mpr (by linarith only [b])

theorem inverse_power_bound {a : ℝ} (a0 : 0≤a) (ah : a≤1/2) (n : ℕ) :
    ((1-a)⁻¹)^n≤1+2*((2:ℝ)^n-1)*a := by
  let t := (1-a)⁻¹
  have ap : 0<1-a := by linarith
  have t0 : 0≤t := inv_nonneg.mpr ap.le
  have t2 : t≤2 := by
    dsimp [t]; rw [inv_le_comm₀ ap (by norm_num : (0:ℝ)<2)]; norm_num; linarith
  have ta : t≤1+2*a := by
    dsimp [t]; rw [inv_eq_one_div,div_le_iff₀ ap]
    nlinarith only [mul_nonneg a0 (show 0≤1-2*a by linarith)]
  change t^n≤_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have p : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    calc
      t^n*t ≤ (1+2*((2:ℝ)^n-1)*a)*t := mul_le_mul_of_nonneg_right ih t0
      _ = t+2*((2:ℝ)^n-1)*a*t := by ring
      _ ≤ (1+2*a)+2*((2:ℝ)^n-1)*a*2 :=
        add_le_add ta (mul_le_mul_of_nonneg_left t2 (by positivity))
      _ = _ := by ring

/-- A common jet budget for a finite sequence of inward cells. The outer
damping pays for all of the forcing there. Inside a fixed scaled distance
the mesh bounds the accumulation, so the constant is independent of
the expanding outer endpoint and of the step. -/
def inwardJetBudget (α K S : ℝ) : ℝ :=
  let Z := max 1 (2*K/α)
  let M := max 1 (max S (4*K/α))
  M*Real.exp (8*K*(2+Z)*(Z+3))

theorem inward_jet_bound {z v : ℕ→ℝ} {H α K S : ℝ} {N : ℕ}
    (H0 : 0≤H) (αp : 0<α) (K0 : 0≤K) (seed : v 0≤S)
    (floor : -3≤z N)
    (law : ∀ i<N, 0≤z i ∧ H/8≤z i-z (i+1) ∧
      0≤1-α*H*z i+K*H ∧
      v (i+1)≤(1-α*H*z i+K*H)*v i+K*H*(1+z i)) :
    v N≤ inwardJetBudget α K S := by
  let Z := max 1 (2*K/α)
  let M := max 1 (max S (4*K/α))
  let c := 8*K*(2+Z)
  let V := fun t : ℝ => M*Real.exp (c*max (Z-t) 0)
  have Z1 : 1≤Z := le_max_left ..
  have M1 : 1≤M := le_max_left ..
  have M0 : 0≤M := zero_le_one.trans M1
  have c0 : 0≤c := by dsimp [c]; positivity
  have capZ : 2*K≤α*Z := by
    have e := (div_le_iff₀ αp).mp (le_max_right 1 (2*K/α))
    linarith only [e]
  have capM : 4*K≤α*M := by
    have e := (div_le_iff₀ αp).mp ((le_max_right S (4*K/α)).trans
      (le_max_right 1 (max S (4*K/α))))
    linarith only [e]
  have base (u : ℝ) : M≤V u := by
    unfold V
    exact le_mul_of_one_le_right M0 (Real.one_le_exp (by positivity))
  have b (i : ℕ) (hi : i≤N) : v i≤V (z i) := by
    induction i with
    | zero =>
      exact seed.trans ((le_max_left S (4*K/α)).trans
        ((le_max_right 1 (max S (4*K/α))).trans (base _)))
    | succ i ih =>
      obtain ⟨zp,drop,coeff,eq⟩ := law i (by omega)
      have before := ih (by omega)
      have tz : z (i+1)≤z i := by linarith
      by_cases outer : Z≤z i
      · have ez : V (z i)=M := by simp [V,max_eq_right (sub_nonpos.mpr outer)]
        rw [ez] at before
        have st : (1-α*H*z i+K*H)*M+K*H*(1+z i)≤M := by
          have hk : 2*K≤α*z i := capZ.trans (mul_le_mul_of_nonneg_left outer αp.le)
          have hz : 1≤z i := Z1.trans outer
          have damp : K*H≤α*H*z i/2 := by nlinarith only [mul_le_mul_of_nonneg_right hk H0]
          have force : K*H*(1+z i)≤2*K*H*z i := by nlinarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg K0 H0)]
          nlinarith only [mul_le_mul_of_nonneg_right damp M0,force,
            mul_le_mul_of_nonneg_right capM (mul_nonneg H0 zp)]
        exact (eq.trans ((add_le_add (mul_le_mul_of_nonneg_left before coeff) le_rfl).trans st)).trans (base _)
      · have zi : z i<Z := lt_of_not_ge outer
        have vv : 1≤V (z i) := M1.trans (base _)
        have ee : 0≤V (z i) := zero_le_one.trans vv
        have step : v (i+1)≤(1+K*(2+Z)*H)*V (z i) := by
          have weak : 1-α*H*z i+K*H≤1+K*H := by nlinarith only [mul_nonneg (mul_nonneg αp.le H0) zp]
          have cost : K*H*(1+z i)≤K*H*(1+Z) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg K0 H0)
          have pos : 0≤K*H*(1+Z) := by positivity
          have b := add_le_add (mul_le_mul_of_nonneg_left before coeff) (le_rfl : K*H*(1+z i) ≤ K*H*(1+z i))
          nlinarith only [eq,b,mul_le_mul_of_nonneg_right weak ee,cost,
            le_mul_of_one_le_right pos vv]
        have expcost : 1+K*(2+Z)*H≤Real.exp (c*(z i-z (i+1))) := by
          rw [add_comm 1]
          apply (Real.add_one_le_exp _).trans
          apply Real.exp_le_exp.mpr
          dsimp [c]
          nlinarith only [mul_le_mul_of_nonneg_left drop (show 0≤8*K*(2+Z) by positivity)]
        have expid : V (z (i+1))=Real.exp (c*(z i-z (i+1)))*V (z i) := by
          unfold V
          rw [max_eq_left (sub_nonneg.mpr (tz.trans zi.le)),max_eq_left (sub_nonneg.mpr zi.le)]
          rw [show c*(Z-z (i+1))=c*(z i-z (i+1))+c*(Z-z i) by ring,Real.exp_add]
          ring
        rw [expid]
        exact step.trans (mul_le_mul_of_nonneg_right expcost ee)
  have bound : max (Z-z N) 0≤Z+3 := max_le (by linarith) (by linarith)
  exact (b N le_rfl).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound c0)) M0)

/-- The smooth graph embedding and its lower derivatives. At orders
≥2 its top derivative is purely vertical. -/
theorem graph_embedding_jet {n : ℕ} {s : Plane→ℝ} {p : Plane}
    (reg : ContDiffAt ℝ (↑n) s p) :
    let q := fun t : Plane => (t,s t)
    (∀ {i : ℕ}, 2≤ i → i≤ n → ∀ v : Fin i→Plane,
      iteratedFDeriv ℝ i q p v=(0,iteratedFDeriv ℝ i s p v)) ∧
    ∀ {D : ℝ}, 1≤D → ∀ i, 1≤ i → i≤ n → ‖iteratedFDeriv ℝ i s p‖≤D →
      ‖iteratedFDeriv ℝ i q p‖≤D := by
  let q := fun t : Plane => (t,s t)
  have higher {i : ℕ} (i2 : 2≤ i) (in₀ : i≤ n) (v : Fin i→Plane) :
      iteratedFDeriv ℝ i q p v=(0,iteratedFDeriv ℝ i s p v) := by
    rw [show q=fun t => ((id : Plane→Plane) t,s t) from rfl,
      iteratedFDeriv_prodMk contDiffAt_id reg (by exact_mod_cast in₀),
      show (id : Plane→Plane)=ContinuousLinearMap.id ℝ Plane from rfl,
      linear_high_zero _ _ (by omega)]
    rfl
  refine ⟨@higher,?_⟩
  intro D D1 i ip hi bound
  by_cases i1 : i=1
  · subst i
    have der := (hasFDerivAt_id p).prodMk (reg.differentiableAt (by exact_mod_cast (show n≠0 by omega))).hasFDerivAt
    rw [norm_iteratedFDeriv_one,show fderiv ℝ q p=_ from der.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans D1)
    intro v
    refine norm_prod_le_iff.mpr ⟨le_mul_of_one_le_left (norm_nonneg _) D1,?_⟩
    apply ContinuousLinearMap.le_of_opNorm_le
    rw [← norm_iteratedFDeriv_one]
    exact bound
  · apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans D1)
    intro v
    rw [higher (by omega) hi v,Prod.norm_def]
    simpa only [norm_zero,max_eq_right (norm_nonneg _)] using
      (iteratedFDeriv ℝ i s p).le_of_opNorm_le bound v

set_option maxHeartbeats 2000000 in
/-- Local quantitative pullback at order n≥2. The source and target
lower jets, already estimated at earlier orders, are the only graph
bounds in the forcing. This theorem does not assume the sought top
derivative. -/
theorem bridge_graph_higher_step {s t : Plane→ℝ} {T : BaseInput→Plane} {V : BaseInput→ℝ}
    {p : Plane} {C H D μ : ℝ} {n : ℕ} (n2 : 2≤ n)
    (C0 : 0≤C) (H0 : 0≤H) (H1 : H≤1) (D1 : 1≤D) (μ0 : 0≤μ)
    (small : C*H*D≤1/2)
    (sr : ContDiffAt ℝ (↑n) s p)
    (tr : ContDiffAt ℝ (↑n) t (T (p,s p)))
    (Tr : ContDiffAt ℝ (↑n) T (p,s p)) (Vr : ContDiffAt ℝ (↑n) V (p,s p))
    (baseSmall : ∀ i, 1≤ i → i≤ n →
      ‖iteratedFDeriv ℝ i (fun a => T a-a.1) (p,s p)‖≤C*H)
    (normalHigh : ∀ i, 2≤ i → i≤ n → ‖iteratedFDeriv ℝ i V (p,s p)‖≤C*H)
    (vertical : ∀ v : ℝ, |fderiv ℝ V (p,s p) (0,v)|≤μ*|v|)
    (slower : ∀ i, 1≤ i → i < n → ‖iteratedFDeriv ℝ i s p‖≤D)
    (tlower : ∀ i, 1≤ i → i < n → ‖iteratedFDeriv ℝ i t (T (p,s p))‖≤D)
    (law : (fun a => t (T (a,s a))) =ᶠ[𝓝 p] fun a => V (a,s a)) :
    ‖iteratedFDeriv ℝ n t (T (p,s p))‖≤
      ((μ+D*C*H)*‖iteratedFDeriv ℝ n s p‖+graphForcingBudget n C C D D*H)*
        ((1-C*H*D)⁻¹)^n := by
  let q := fun a : Plane => (a,s a)
  let e := T ∘ q
  let I := fun a : BaseInput => T a-a.1
  let y := e p
  let A := fderiv ℝ T (q p)
  let B := fderiv ℝ V (q p)
  let d := fderiv ℝ t y
  let a := C*H*D
  let β := 1-a
  let L := partitionBudget n
  let F₀ := L*C*D^n
  let E₀ := baseJetBudget n C C D
  let E₁ := max 2 E₀
  let Q := graphForcingBudget n C C D D
  have D0 := zero_le_one.trans D1
  have a0 : 0≤a := by dsimp [a]; positivity
  have βp : 0<β := by dsimp [β,a]; linarith
  have L0 : 0≤L := partitionBudget_nonneg n
  have F00 : 0≤F₀ := by dsimp [F₀]; positivity
  have E00 : 0≤E₀ := by dsimp [E₀,baseJetBudget]; positivity
  have E11 : 1≤E₁ := (by norm_num : (1:ℝ)≤2).trans (le_max_left ..)
  have Q0 : 0≤Q := by
    change 0≤F₀*(1+D)+L*D*E₀*E₁^n
    positivity
  have qr : ContDiffAt ℝ (↑n) q p := contDiffAt_id.prodMk sr
  have er : ContDiffAt ℝ (↑n) e p := Tr.comp p qr
  have ir : ContDiffAt ℝ (↑n) I (q p) := Tr.sub contDiffAt_fst
  obtain ⟨qder,qlow⟩ := graph_embedding_jet sr
  have qlow' (i : ℕ) (hi : 1≤ i) (hn : i < n) : ‖iteratedFDeriv ℝ i q p‖≤D :=
    qlow D1 i hi hn.le (slower i hi hn)
  have fd : ‖d‖≤D := by rw [← norm_iteratedFDeriv_one]; exact tlower 1 le_rfl (by omega)
  have firstQ : ‖fderiv ℝ q p‖≤D := by rw [← norm_iteratedFDeriv_one]; exact qlow' 1 le_rfl (by omega)
  have proj : fderiv ℝ I (q p) = A-ContinuousLinearMap.fst ℝ Plane ℝ :=
    (((Tr.differentiableAt (by exact_mod_cast (show n≠0 by omega))).hasFDerivAt).sub
      (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt).fderiv
  have normI : ‖fderiv ℝ I (q p)‖≤C*H := by rw [← norm_iteratedFDeriv_one]; exact baseSmall 1 le_rfl (by omega)
  have tcol (v : ℝ) : ‖A (0,v)‖≤C*H*|v| := by
    have b := (fderiv ℝ I (q p)).le_of_opNorm_le normI ((0,v):BaseInput)
    rw [proj] at b
    simpa [Prod.norm_def] using b
  have first : ‖fderiv ℝ e p-ContinuousLinearMap.id ℝ Plane‖≤a := by
    have eq : e=fun v => v+I (q v) := by funext v; dsimp [e,I,q]; abel
    have der := (hasFDerivAt_id p).add ((ir.differentiableAt (by exact_mod_cast (show n≠0 by omega))).hasFDerivAt.comp p
      (qr.differentiableAt (by exact_mod_cast (show n≠0 by omega))).hasFDerivAt)
    have de : HasFDerivAt e (ContinuousLinearMap.id ℝ Plane+(fderiv ℝ I (q p)).comp (fderiv ℝ q p)) p := by rw [eq]; exact der
    rw [de.fderiv,add_sub_cancel_left]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul normI firstQ (norm_nonneg _) (by positivity))
  obtain ⟨P,Peq,Pnorm⟩ := near_identity_inverse a0 small first
  have baseFirst : ‖fderiv ℝ e p‖≤2 := by
    have b := norm_le_norm_sub_add (fderiv ℝ e p) (ContinuousLinearMap.id ℝ Plane)
    linarith only [b,first,small,ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Plane)]
  have tailT (i : ℕ) (i2 : 2≤ i) (in₀ : i≤ n) :
      ‖iteratedFDeriv ℝ i T (q p)‖≤C*H := by
    have eq : iteratedFDeriv ℝ i I (q p)=iteratedFDeriv ℝ i T (q p) := by
      unfold I
      rw [fun_iteratedFDeriv_sub_apply (Tr.of_le (by exact_mod_cast in₀))
        (contDiffAt_fst : ContDiffAt ℝ (↑i) Prod.fst (q p)),
        show (Prod.fst : BaseInput→Plane)=ContinuousLinearMap.fst ℝ Plane ℝ from rfl,
        linear_high_zero _ _ (by omega),sub_zero]
    rw [← eq]
    exact baseSmall i (by omega) in₀
  have tTail (i : ℕ) (i2 : 2≤ i) (in₀ : i≤ n) :
      ‖iteratedFDeriv ℝ i e p-A.compContinuousMultilinearMap (iteratedFDeriv ℝ i q p)‖≤F₀*H := by
    have est := composition_tail (by omega : 1 < i) (qr.of_le (by exact_mod_cast in₀))
      (Tr.of_le (by exact_mod_cast in₀)) (mul_nonneg C0 H0) D1
      (fun k k2 ki => tailT k k2 (ki.trans in₀)) (fun k kp ki => qlow' k kp (lt_of_lt_of_le ki in₀))
    exact est.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (partitionBudget_ge in₀) (mul_nonneg C0 H0))
      (pow_le_pow_right₀ D1 in₀) (by positivity) (by positivity)).trans_eq (by dsimp [F₀,L]; ring))
  have vTail : ‖iteratedFDeriv ℝ n (V ∘ q) p-B.compContinuousMultilinearMap (iteratedFDeriv ℝ n q p)‖≤F₀*H := by
    have est := composition_tail (by omega : 1 < n) qr Vr (mul_nonneg C0 H0) D1 normalHigh qlow'
    exact est.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (partitionBudget_ge (le_refl n)) (mul_nonneg C0 H0)) (pow_nonneg D0 _)).trans_eq
        (by dsimp [F₀,L]; ring))
  have baseHigh (i : ℕ) (i2 : 2≤ i) (in₀ : i < n) : ‖iteratedFDeriv ℝ i e p‖≤E₀*H := by
    have principal : ‖A.compContinuousMultilinearMap (iteratedFDeriv ℝ i q p)‖≤C*H*D := by
      apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
      intro v
      change ‖A (iteratedFDeriv ℝ i q p v)‖≤_
      rw [qder i2 in₀.le v]
      exact (tcol _).trans ((mul_le_mul_of_nonneg_left
        ((iteratedFDeriv ℝ i s p).le_of_opNorm_le (slower i (by omega) in₀) v)
        (mul_nonneg C0 H0)).trans_eq (by ring))
    exact ((norm_le_norm_sub_add ..).trans (add_le_add (tTail i i2 in₀.le) principal)).trans_eq
      (by dsimp [E₀,baseJetBudget,F₀,L]; ring)
  have baseLow (i : ℕ) (ip : 1≤ i) (in₀ : i < n) : ‖iteratedFDeriv ℝ i e p‖≤E₁ := by
    by_cases one : i=1
    · rw [one,norm_iteratedFDeriv_one]
      exact baseFirst.trans (le_max_left ..)
    · exact (baseHigh i (by omega) in₀).trans ((mul_le_of_le_one_right E00 H1).trans (le_max_right ..))
  have middle : ‖iteratedFDeriv ℝ n (t ∘ e) p-
      d.compContinuousMultilinearMap (iteratedFDeriv ℝ n e p)-
      (iteratedFDeriv ℝ n t y).compContinuousLinearMap (fun _ => fderiv ℝ e p)‖≤L*D*E₀*E₁^n*H := by
    have est := composition_middle (by omega : 1 < n) er tr D0 E11 (mul_nonneg E00 H0)
      (fun i i2 hi => tlower i (by omega) hi) baseLow baseHigh
    exact est.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (partitionBudget_ge (le_refl n)) D0) (mul_nonneg E00 H0)) (pow_nonneg (zero_le_one.trans E11) _)).trans_eq
        (by dsimp [L]; ring))
  let M := ‖iteratedFDeriv ℝ n s p‖
  let J := iteratedFDeriv ℝ n s p
  let J' := iteratedFDeriv ℝ n t y
  let Qd := iteratedFDeriv ℝ n q p
  let Xd := iteratedFDeriv ℝ n e p
  let Vd := iteratedFDeriv ℝ n (V ∘ q) p
  let Rt := Xd-A.compContinuousMultilinearMap Qd
  let Rv := Vd-B.compContinuousMultilinearMap Qd
  let Rs := iteratedFDeriv ℝ n (t ∘ e) p-d.compContinuousMultilinearMap Xd-
    J'.compContinuousLinearMap (fun _ => fderiv ℝ e p)
  have same : iteratedFDeriv ℝ n (t ∘ e) p=Vd := (law.iteratedFDeriv ℝ n).eq_of_nhds
  have source (v : Fin n→Plane) : |J' (fun i => fderiv ℝ e p (v i))|≤
      ((μ+D*C*H)*M+Q*H)*∏ i, ‖v i‖ := by
    let w := J v
    let k := ∏ i, ‖v i‖
    have k0 : 0≤k := by dsimp [k]; positivity
    have ee : J' (fun i => fderiv ℝ e p (v i)) =
        B (0,w)-d (A (0,w))+Rv v-d (Rt v)-Rs v := by
      dsimp only [Rv,Rt,Rs]
      rw [same]
      simp only [sub_apply]
      change _ = _+(Vd v-B (Qd v))-d (Xd v-A (Qd v))-
        (Vd v-d (Xd v)-J' (fun i => fderiv ℝ e p (v i)))
      rw [show Qd v=(0,w) from qder n2 le_rfl v,map_sub]
      abel
    rw [ee]
    have wbd : |w|≤M*k := (J.le_opNorm v)
    have lead : |B (0,w)-d (A (0,w))|≤(μ+D*C*H)*M*k := by
      have dv := (d.le_of_opNorm_le fd _).trans (mul_le_mul_of_nonneg_left (tcol w) D0)
      have bv := vertical w
      have comb := (abs_sub ..).trans (add_le_add bv dv)
      change _≤_ at comb
      exact comb.trans (by
        have b := mul_le_mul_of_nonneg_left wbd (show 0≤μ+D*C*H by positivity)
        nlinarith only [b])
    have rt := Rt.le_of_opNorm_le (tTail n n2 le_rfl) v
    have rv := Rv.le_of_opNorm_le vTail v
    have rs := Rs.le_of_opNorm_le middle v
    have drt := (d.le_of_opNorm_le fd (Rt v)).trans (mul_le_mul_of_nonneg_left rt D0)
    have ret := (abs_sub _ _).trans (add_le_add ((abs_sub ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add lead rv)) drt)) rs)
    dsimp only [Q,graphForcingBudget]
    change _ ≤ ((μ+D*C*H)*M+(F₀*(1+D)+L*D*E₀*E₁^n)*H)*k
    exact ret.trans (by dsimp only [k]; ring_nf; exact le_rfl)
  change ‖J'‖≤((μ+D*C*H)*M+Q*H)*(β⁻¹)^n
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have inv (a : Plane) : fderiv ℝ e p (P.symm a)=a := by rw [← Peq]; exact P.apply_symm_apply a
  have est := source (fun i => P.symm (v i))
  simp only [inv] at est
  have prod : (∏ i : Fin n, ‖P.symm (v i)‖)≤(β⁻¹)^n*∏ i, ‖v i‖ := by
    calc
      _≤ ∏ i : Fin n, β⁻¹*‖v i‖ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => (P.symm : Plane→L[ℝ] Plane).le_of_opNorm_le Pnorm (v i))
      _=_ := by rw [Finset.prod_mul_distrib]; simp
  exact est.trans ((mul_le_mul_of_nonneg_left prod (by positivity)).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

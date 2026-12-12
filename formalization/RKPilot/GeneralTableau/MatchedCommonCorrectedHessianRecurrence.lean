module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedHessianIdentity

/-! At order two the accepted R18 fibre first-derivative
variation is already enough to control the mixed vertical
terms, but not a pure base Hessian variation. Retain that
actual fibre Hessian difference and the actual prealigned
second residual as distinct, still measurable forcing terms. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem relative_normal_mixed_fibre_second {Q : State→ℝ} {O : Set State} {C h : ℝ}
    (op : IsOpen O) (C0 : 0≤C) (h0 : 0≤h)
    (reg : ∀ p∈O, ContDiffAt ℝ 2 Q p)
    (lip : ∀ p∈O, ∀ q∈O, p.1=q.1 →
      ‖fderiv ℝ Q p-fderiv ℝ Q q‖≤C*h*‖p-q‖) :
    ∀ p∈O, ∀ v, |secondVariation Q p verticalUnit v|≤C*h*‖v‖ ∧
      |secondVariation Q p v verticalUnit|≤C*h*‖v‖ := by
  intro p ps v
  let line := fun t : ℝ=>p+t • verticalUnit
  let f := fun t=>fderiv ℝ Q (line t)
  have lc : Continuous line := by unfold line; fun_prop
  have zero : line 0=p := by simp [line]
  have near : ∀ᶠ t in 𝓝 (0:ℝ), line t∈O := lc.continuousAt.tendsto.eventually
    (show O∈𝓝 (line 0) by rw [zero]; exact op.mem_nhds ps)
  have d : HasDerivAt line verticalUnit 0 := by
    simpa [line] using ((hasDerivAt_id' (0:ℝ)).smul_const verticalUnit).const_add p
  have g := ((reg p ps).fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have gd : HasFDerivAt (fderiv ℝ Q) (fderiv ℝ (fderiv ℝ Q) p) (line 0) := by
    rw [zero]; exact g.hasFDerivAt
  have fd : HasDerivAt f (fderiv ℝ (fderiv ℝ Q) p verticalUnit) 0 := gd.comp_hasDerivAt 0 d
  have bnd : ‖fderiv ℝ f 0‖≤C*h := by
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards [near] with t ht
    have same : (line t).1=p.1 := by change p.1+t • (0:Plane)=p.1; simp
    have e := lip (line t) ht p ps same
    have dist : ‖line t-p‖=‖t-0‖ := by
      simp only [line,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,vertical_unit_norm,mul_one,sub_zero]
    change ‖fderiv ℝ Q (line t)-fderiv ℝ Q (line 0)‖≤_
    rwa [zero,←dist]
  have col : ‖fderiv ℝ (fderiv ℝ Q) p verticalUnit‖≤C*h := by
    have e := (fderiv ℝ f 0).le_of_opNorm_le bnd (1:ℝ)
    rw [fd.hasFDerivAt.fderiv] at e
    simpa using e
  have a : |secondVariation Q p verticalUnit v|≤C*h*‖v‖ := by
    rw [SecondVariation.apply_eq,←Real.norm_eq_abs]
    exact (fderiv ℝ (fderiv ℝ Q) p verticalUnit).le_of_opNorm_le col v
  have symm : secondVariation Q p v verticalUnit=secondVariation Q p verticalUnit v := by
    rw [SecondVariation.apply_eq,SecondVariation.apply_eq]
    exact (reg p ps).isSymmSndFDerivAt (by norm_num) v verticalUnit
  exact ⟨a,symm ▸ a⟩

private theorem graph_plane_opNorm {S : Plane→ℝ} {L : ℝ}
    (L1 : 1≤L) (slope : ∀ z u, |S z-S u|≤L*‖z-u‖) (z : Plane) :
    ‖graphPlane (fderiv ℝ S z)‖≤L := by
  have l0 := zero_le_one.trans L1
  have sl : LipschitzWith ⟨L,l0⟩ S := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]; exact slope z u
  have d : ‖fderiv ℝ S z‖≤L := norm_fderiv_le_of_lipschitz ℝ sl
  apply ContinuousLinearMap.opNorm_le_bound _ l0
  intro a
  change ‖(a,fderiv ℝ S z a)‖≤_
  rw [norm_prod_le_iff]
  exact ⟨le_mul_of_one_le_left (norm_nonneg _) L1,(fderiv ℝ S z).le_of_opNorm_le d a⟩

/-- The vertical column of the base increment, including its
ν factor, at an actual point. -/
theorem numerical_base_vertical_bound {P : State→State} {p : State} {k : ℝ}
    (reg : ContDiffAt ℝ 1 P p)
    (jet : FiniteJetBound 1 k (fun u=>(P u).1-u.1) p) :
    ‖fderiv ℝ (fun u=>(P u).1) p verticalUnit‖≤k := by
  have d := jet.bound 1 le_rfl
  rw [norm_iteratedFDeriv_one] at d
  have eq : fderiv ℝ (fun u=>(P u).1-u.1) p=
      fderiv ℝ (fun u=>(P u).1) p-ContinuousLinearMap.fst ℝ Plane ℝ :=
    ((reg.fst.differentiableAt (by decide)).hasFDerivAt.sub hasFDerivAt_fst).fderiv
  rw [eq] at d
  have b := (fderiv ℝ (fun u=>(P u).1) p-ContinuousLinearMap.fst ℝ Plane ℝ).le_of_opNorm_le d verticalUnit
  change ‖fderiv ℝ (fun u=>(P u).1) p verticalUnit-0‖≤k*‖verticalUnit‖ at b
  rwa [sub_zero,vertical_unit_norm,mul_one] at b

def correctedSecondTransportBudget (L Cj Cf M D Ce Cs : ℝ) : ℝ :=
  2*Cf*L*Cs+Cf*Ce*M+Cs*(Cj*L^2+D*M)

set_option maxHeartbeats 4500000 in
/-- Actual corrected second-jet recurrence. All first-jet
and mixed-vertical terms are at the desired O(h⁴ν). The only
remaining second-order forcings are displayed explicitly,
at the actual source, with the correct squared inverse gap. -/
theorem actual_corrected_hessian_recurrence {P : State→State} {Sf S Sc : Plane→ℝ} {σ : Plane→Plane}
    {ν h A D L Cj Cf M Ce Cs β q : ℝ}
    (ν0 : 0≤ν) (ν1 : ν≤1) (hp : 0<h) (L1 : 1≤L)
    (D0 : 0≤D) (Cj0 : 0≤Cj) (Cf0 : 0≤Cf) (M0 : 0≤M) (Ce0 : 0≤Ce) (Cs0 : 0≤Cs)
    (βp : 0<β) (q0 : 0≤q)
    (sfr : ContDiff ℝ 1 Sf) (sr : ContDiff ℝ 2 S) (cr : ContDiff ℝ 2 Sc) (ir : ContDiff ℝ 1 σ)
    (openS : ∀ z,(z,S z)∈normalOpenStrip Sf) (openC : ∀ z,(z,Sc z)∈normalOpenStrip Sf)
    (strip : ∀ z, |Sf z|≤A)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖) (cl : ∀ z u, |Sc z-Sc u|≤L*‖z-u‖)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (fixed : ∀ z,(P (z,S z)).2=S (P (z,S z)).1)
    (lower : ∀ z u, β*‖σ z-σ u‖≤‖z-u‖)
    (mult : ∀ z, |numericalFixedTargetMultiplier P S σ z|≤q)
    (pjet : ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cj*h)
    (base : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 (ν*D*h) (fun u=>(P u).1-u.1) p)
    (fibre : ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf, p.1=q.1 →
      ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cf*h*‖p-q‖)
    (c2 : ∀ z, ‖iteratedFDeriv ℝ 2 Sc z‖≤M)
    (value : ∀ z, |S z-Sc z|≤Ce*h^3*ν)
    (slope : ∀ z, ‖fderiv ℝ (fun u=>S u-Sc u) z‖≤Cs*h^3*ν) :
    let E := fun u=>S u-Sc u
    let pre := fun u=>relativeNormalOutput Sc P (u,Sc u)
    ∀ y, β^2*‖iteratedFDeriv ℝ 2 E y‖≤q*‖iteratedFDeriv ℝ 2 E (σ y)‖+
      ‖iteratedFDeriv ℝ 2 pre (σ y)‖+L^2*correctedHessianFibreVariation P S Sc (σ y)+
        correctedSecondTransportBudget L Cj Cf M D Ce Cs*h^4*ν := by
  let E := fun u=>S u-Sc u
  let pre := fun u=>relativeNormalOutput Sc P (u,Sc u)
  let Q := relativeNormalOutput Sc P
  let T := numericalGraphBase P S
  let X := fun p : State=>(P p).1
  let K := correctedSecondTransportBudget L Cj Cf M D Ce Cs
  have K0 : 0≤K := by unfold K correctedSecondTransportBudget; positivity
  have L0 := zero_le_one.trans L1
  have op : IsOpen (normalOpenStrip Sf) :=
    isOpen_lt (continuous_snd.sub (sfr.continuous.comp continuous_fst)).abs continuous_const
  have mixed := relative_normal_mixed_fibre_second op Cf0 hp.le
    (fun p ps=>relative_normal_output_c2 cr (pjet p ps).1) fibre
  have cap (p : State) (ps : p∈normalOpenStrip Sf) : |p.2|<A+2 := by
    have e := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at e
    have b : |p.2-Sf p.1|<1 := ps
    linarith only [e,b,strip p.1]
  have ilip : LipschitzWith ⟨1/β,by positivity⟩ σ :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [dist_eq_norm,dist_eq_norm]
      change ‖σ z-σ u‖≤(1/β)*‖z-u‖
      rw [show 1/β*‖z-u‖=‖z-u‖/β by ring,le_div_iff₀ βp]
      simpa only [mul_comm] using lower z u
  have ib (z : Plane) : ‖fderiv ℝ σ z‖≤1/β := norm_fderiv_le_of_lipschitz ℝ ilip
  dsimp only
  intro y
  let z := σ y
  let p : State := (z,S z)
  let c : State := (z,Sc z)
  let Js := graphPlane (fderiv ℝ S z)
  let Jc := graphPlane (fderiv ℝ Sc z)
  let F := fderiv ℝ T z
  let I := fderiv ℝ σ y
  have ey : T z=y := right y
  have pp : p∈normalOpenStrip Sf := openS z
  have cc : c∈normalOpenStrip Sf := openC z
  have js : ‖Js‖≤L := graph_plane_opNorm L1 sl z
  have jc : ‖Jc‖≤L := graph_plane_opNorm L1 cl z
  have jsa (a : Plane) : ‖Js a‖≤L*‖a‖ := Js.le_of_opNorm_le js a
  have jca (a : Plane) : ‖Jc a‖≤L*‖a‖ := Jc.le_of_opNorm_le jc a
  have df : HasFDerivAt T F z := by
    have lr : ContDiffAt ℝ 2 (fun u : Plane=>(u,S u)) z := contDiffAt_id.prodMk sr.contDiffAt
    have reg : ContDiffAt ℝ 2 T z := (pjet p pp).1.fst.comp (g:=X) z lr
    exact (reg.differentiableAt (by decide)).hasFDerivAt
  have inv : F.comp I=ContinuousLinearMap.id ℝ Plane := by
    have d := df.comp y (show HasFDerivAt σ I y from (ir.differentiable (by decide) y).hasFDerivAt)
    exact d.unique ((hasFDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall right))
  have dj (a : Plane) : Js a-Jc a=fderiv ℝ E z a • verticalUnit := by
    have e : fderiv ℝ E z=fderiv ℝ S z-fderiv ℝ Sc z :=
      (((sr.differentiable (by decide) z).hasFDerivAt).sub ((cr.differentiable (by decide) z).hasFDerivAt)).fderiv
    rw [e]
    apply Prod.ext
    · change a-a=(fderiv ℝ S z a-fderiv ℝ Sc z a) • (0:Plane)
      rw [sub_self,smul_zero]
    · change fderiv ℝ S z a-fderiv ℝ Sc z a=(fderiv ℝ S z a-fderiv ℝ Sc z a)*1
      ring
  have ef (a : Plane) : |fderiv ℝ E z a|≤Cs*h^3*ν*‖a‖ :=
    (fderiv ℝ E z).le_of_opNorm_le (slope z) a
  have diffnorm : ‖p-c‖=|S z-Sc z| := by
    change max ‖z-z‖ |S z-Sc z|=_
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)]
  have fvar : |fderiv ℝ Q p verticalUnit-fderiv ℝ Q c verticalUnit|≤Cf*h*(Ce*h^3*ν) := by
    have e : ‖fderiv ℝ Q p-fderiv ℝ Q c‖≤Cf*h*(Ce*h^3*ν) :=
      (fibre p pp c cc rfl).trans (by rw [diffnorm]; exact mul_le_mul_of_nonneg_left (value z) (by positivity))
    have b := (fderiv ℝ Q p-fderiv ℝ Q c).le_of_opNorm_le e verticalUnit
    rw [sub_apply,Real.norm_eq_abs,vertical_unit_norm,mul_one] at b
    exact b
  have xb : ‖fderiv ℝ X p verticalUnit‖≤ν*D*h :=
    numerical_base_vertical_bound ((pjet p pp).1.of_le (by decide)) (base p (cap p pp))
  have cross (a b : Plane) :
      |secondVariation Q p (Js a) (Js b)-secondVariation Q c (Jc a) (Jc b)|≤
        (L^2*correctedHessianFibreVariation P S Sc z+2*Cf*L*Cs*h^4*ν)*‖a‖*‖b‖ := by
    let V := correctedHessianFibreVariation P S Sc z
    have V0 : 0≤V := norm_nonneg _
    have eq : secondVariation Q p (Js a) (Js b)-secondVariation Q c (Jc a) (Jc b)=
        secondVariation Q p (Js a-Jc a) (Js b)+secondVariation Q p (Jc a) (Js b-Jc b)+
          (secondVariation Q p (Jc a) (Jc b)-secondVariation Q c (Jc a) (Jc b)) := by
      simp only [SecondVariation.apply_eq,map_sub,sub_apply]
      ring
    rw [eq,dj a,dj b]
    have ba : |secondVariation Q p (fderiv ℝ E z a • verticalUnit) (Js b)|≤
        (Cs*h^3*ν*‖a‖)*(Cf*h*(L*‖b‖)) := by
      rw [SecondVariation.apply_eq,map_smul,smul_apply,smul_eq_mul,abs_mul,←SecondVariation.apply_eq]
      exact mul_le_mul (ef a) ((mixed p pp (Js b)).1.trans
        (mul_le_mul_of_nonneg_left (jsa b) (by positivity))) (abs_nonneg _) (by positivity)
    have bb : |secondVariation Q p (Jc a) (fderiv ℝ E z b • verticalUnit)|≤
        (Cs*h^3*ν*‖b‖)*(Cf*h*(L*‖a‖)) := by
      rw [SecondVariation.apply_eq,map_smul,smul_eq_mul,abs_mul,←SecondVariation.apply_eq]
      exact mul_le_mul (ef b) ((mixed p pp (Jc a)).2.trans
        (mul_le_mul_of_nonneg_left (jca a) (by positivity))) (abs_nonneg _) (by positivity)
    have bc : |secondVariation Q p (Jc a) (Jc b)-secondVariation Q c (Jc a) (Jc b)|≤
        V*(L*‖a‖)*(L*‖b‖) := by
      let M := iteratedFDeriv ℝ 2 Q p-iteratedFDeriv ℝ 2 Q c
      have e := M.le_opNorm ![Jc a,Jc b]
      change ‖M ![Jc a,Jc b]‖≤‖M‖*∏ i : Fin 2, ‖(![Jc a,Jc b] : Fin 2→State) i‖ at e
      simp only [M,sub_apply,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs] at e
      change |secondVariation Q p (Jc a) (Jc b)-secondVariation Q c (Jc a) (Jc b)|≤V*(‖Jc a‖*‖Jc b‖) at e
      exact e.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (jca a) (jca b) (norm_nonneg _) (by positivity)) V0).trans_eq (by ring))
    exact ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
      ((add_le_add (add_le_add ba bb) bc).trans_eq (by ring))
  have force (a b : Plane) :
      |secondVariation E y (F a) (F b)|≤
        (q*‖iteratedFDeriv ℝ 2 E z‖+‖iteratedFDeriv ℝ 2 pre z‖+
          L^2*correctedHessianFibreVariation P S Sc z+K*h^4*ν)*‖a‖*‖b‖ := by
    have eq := actual_corrected_hessian_identity sr cr
      (fun u=>(pjet (u,S u) (openS u)).1) (fun u=>(pjet (u,Sc u) (openC u)).1)
        left right fixed z a b
    dsimp only at eq
    change secondVariation E (T z) (F a) (F b)=_ at eq
    rw [show numericalGraphBase P S z=y from right y] at eq
    rw [ey] at eq
    rw [show secondVariation E y (F a) (F b)=_ from eq]
    have first : |numericalFixedTargetMultiplier P S σ y*secondVariation E z a b|≤
        q*(‖iteratedFDeriv ℝ 2 E z‖*‖a‖*‖b‖) := by
      rw [abs_mul]
      exact mul_le_mul (mult y)
        (by simpa only [Real.norm_eq_abs] using SecondVariation.norm_bound (f:=E) (s:=z) le_rfl a b) (abs_nonneg _) q0
    have rp : |secondVariation pre z a b|≤‖iteratedFDeriv ℝ 2 pre z‖*‖a‖*‖b‖ :=
      by simpa only [Real.norm_eq_abs] using SecondVariation.norm_bound (f:=pre) (s:=z) le_rfl a b
    have s2 : |secondVariation Sc z a b|≤M*‖a‖*‖b‖ := SecondVariation.norm_bound (c2 z) a b
    have fv : |(fderiv ℝ Q p verticalUnit-fderiv ℝ Q c verticalUnit)*secondVariation Sc z a b|≤
        (Cf*h*(Ce*h^3*ν))*(M*‖a‖*‖b‖) := by
      rw [abs_mul]; exact mul_le_mul fvar s2 (abs_nonneg _) (by positivity)
    have px : ‖secondVariation X p (Js a) (Js b)‖≤Cj*h*(L*‖a‖)*(L*‖b‖) := by
      rw [show secondVariation X p (Js a) (Js b)=
        (secondVariation P p (Js a) (Js b)).1 from
          SecondVariation.linear_comp (ContinuousLinearMap.fst ℝ Plane ℝ) (pjet p pp).1 (Js a) (Js b)]
      exact (norm_fst_le _).trans ((SecondVariation.norm_bound (pjet p pp).2 _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (jsa a) (by positivity)) (jsa b) (norm_nonneg _) (by positivity)))
    have bterm : ‖secondVariation Sc z a b • fderiv ℝ X p verticalUnit‖≤
        (M*‖a‖*‖b‖)*(D*h) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul s2 (xb.trans (by nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤D*h by positivity)]))
        (norm_nonneg _) (by positivity)
    have last : |fderiv ℝ E y (secondVariation X p (Js a) (Js b)+
          secondVariation Sc z a b • fderiv ℝ X p verticalUnit)|≤
        (Cs*h^3*ν)*(Cj*h*(L*‖a‖)*(L*‖b‖)+(M*‖a‖*‖b‖)*(D*h)) := by
      exact ((fderiv ℝ E y).le_of_opNorm_le (slope y) _).trans
        (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add px bterm)) (by positivity))
    change |numericalFixedTargetMultiplier P S σ y*secondVariation E z a b+
      secondVariation pre z a b+
      (secondVariation Q p (Js a) (Js b)-secondVariation Q c (Jc a) (Jc b))+
      (fderiv ℝ Q p verticalUnit-fderiv ℝ Q c verticalUnit)*secondVariation Sc z a b-
      fderiv ℝ E y (secondVariation X p (Js a) (Js b)+
        secondVariation Sc z a b • fderiv ℝ X p verticalUnit)|≤_
    exact ((abs_sub ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add (add_le_add first rp) (cross a b)) fv) last).trans_eq
        (by unfold K correctedSecondTransportBudget; ring))
  let R := q*‖iteratedFDeriv ℝ 2 E z‖+‖iteratedFDeriv ℝ 2 pre z‖+
    L^2*correctedHessianFibreVariation P S Sc z+K*h^4*ν
  have R0 : 0≤R := by unfold R correctedHessianFibreVariation; positivity
  have H : ‖iteratedFDeriv ℝ 2 E y‖≤R*(1/β)^2 := by
    apply SecondVariation.norm_of_unit (by positivity)
    intro v u hv hu
    have fv : F (I v)=v := congrArg (fun A : Plane→L[ℝ] Plane=>A v) inv
    have fu : F (I u)=u := congrArg (fun A : Plane→L[ℝ] Plane=>A u) inv
    have iv : ‖I v‖≤1/β := ((I.le_of_opNorm_le (ib y) v).trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq (mul_one _)
    have iu : ‖I u‖≤1/β := ((I.le_of_opNorm_le (ib y) u).trans (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq (mul_one _)
    have e := force (I v) (I u)
    rw [fv,fu] at e
    exact e.trans ((mul_le_mul (mul_le_mul_of_nonneg_left iv R0) iu (norm_nonneg _) (by positivity)).trans_eq (by ring))
  change β^2*‖iteratedFDeriv ℝ 2 E y‖≤R
  have v := mul_le_mul_of_nonneg_left H (sq_nonneg β)
  exact v.trans_eq (by field_simp)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

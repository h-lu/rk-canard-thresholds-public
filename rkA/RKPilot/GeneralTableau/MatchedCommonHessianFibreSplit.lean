module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedHessianRecurrence
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Isolate the genuine missing pure base Hessian variation
of the actual map. The target shifts in the corrected reference
Hessian and all projection terms retain a factor h. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem second_variation_difference_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {p q : E} {C : ℝ}
    (bd : ‖iteratedFDeriv ℝ 2 f p-iteratedFDeriv ℝ 2 f q‖≤C) (a b : E) :
    ‖secondVariation f p a b-secondVariation f q a b‖≤C*‖a‖*‖b‖ := by
  have e := (iteratedFDeriv ℝ 2 f p-iteratedFDeriv ℝ 2 f q).le_opNorm ![a,b]
  simp only [sub_apply,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at e
  exact e.trans ((mul_le_mul_of_nonneg_right bd (show 0≤‖a‖*‖b‖ by positivity)).trans_eq (by ring))

theorem second_variation_difference_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {p q : E} {C : ℝ} (C0 : 0≤C)
    (bound : ∀ a b, ‖secondVariation f p a b-secondVariation f q a b‖≤C*‖a‖*‖b‖) :
    ‖iteratedFDeriv ℝ 2 f p-iteratedFDeriv ℝ 2 f q‖≤C := by
  apply ContinuousMultilinearMap.opNorm_le_bound C0
  intro m
  have e : ![m 0,m 1]=m := by funext i; fin_cases i <;> rfl
  have b := bound (m 0) (m 1)
  unfold secondVariation at b
  rw [e] at b
  simpa only [sub_apply,Fin.prod_univ_two,mul_assoc] using b

/-- The actual corrected candidate is C³ with its original
h-independent V. The jet budget is uniform and no additional
parameter regularity is assumed. -/
theorem corrected_reference_third_jet {Sf V : Plane→ℝ} {ν h B M : ℝ}
    (ν0 : 0≤ν) (ν1 : ν≤1) (hs : h^2≤1) (M0 : 0≤M)
    (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V) :
    let Sc := correctedReferenceGraph Sf V ν h
    (∀ z, FiniteJetBound 3 (B+M) Sc z) ∧
      ContDiff ℝ 3 Sc ∧
      ∀ z u, ‖iteratedFDeriv ℝ 2 Sc z-iteratedFDeriv ℝ 2 Sc u‖≤(B+M)*‖z-u‖ := by
  let Sc := correctedReferenceGraph Sf V ν h
  have j (z : Plane) : FiniteJetBound 3 (B+M) Sc z := by
    have f := jet_point (jet_mono' ref (by decide : 3≤6) le_rfl) z
    have v := (jet_point (jet_mono' vj (by decide : 3≤4) le_rfl) z).smul (ν*h^2)
    rw [abs_of_nonneg (show 0≤ν*h^2 by positivity)] at v
    refine ((f.add v).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · have a := mul_le_mul ν1 hs (sq_nonneg h) zero_le_one
      nlinarith only [mul_le_mul_of_nonneg_right a M0]
    · rfl
  have sr : ContDiff ℝ 3 Sc := contDiff_iff_contDiffAt.mpr fun z=>(j z).regular
  refine ⟨j,sr,?_⟩
  intro z u
  exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (f:=iteratedFDeriv ℝ 2 Sc)
    (fun x _=>(sr.iteratedFDeriv_right (m:=1) (i:=2) (by decide)).differentiable (by decide) x)
    (fun x _=>by rw [norm_fderiv_iteratedFDeriv]; exact (j x).bound 3 le_rfl)
    (mem_univ u) (mem_univ z)

def correctedHessianProjectionBudget (M D Cj Cmap : ℝ) : ℝ :=
  M*D*Cj+M*D*(1+D)^2+2*M*(1+D)*Cmap

set_option maxHeartbeats 4200000 in
/-- All terms in the relative-normal fibre Hessian difference
except the actual map Hessian difference itself have the
needed O(h) factor. The second reference derivative is read
at each of the two distinct numerical base targets. -/
theorem actual_relative_normal_hessian_split {P : State→State} {Sf Sc : Plane→ℝ}
    {ν h A L D Cj Cmap M : ℝ} (_ν0 : 0≤ν) (ν1 : ν≤1) (hp : 0<h) (h1 : h≤1)
    (L0 : 0≤L) (D0 : 0≤D) (Cj0 : 0≤Cj) (Cm0 : 0≤Cmap) (M0 : 0≤M)
    (cr : ContDiff ℝ 2 Sc)
    (slope : ∀ z, ‖fderiv ℝ Sc z‖≤L)
    (sc1 : ∀ z u, ‖fderiv ℝ Sc z-fderiv ℝ Sc u‖≤M*‖z-u‖)
    (sc2 : ∀ z, ‖iteratedFDeriv ℝ 2 Sc z‖≤M)
    (sc2lip : ∀ z u, ‖iteratedFDeriv ℝ 2 Sc z-iteratedFDeriv ℝ 2 Sc u‖≤M*‖z-u‖)
    (strip : ∀ z, |Sf z|≤A)
    (pj : ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cj*h)
    (maplip : ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf,
      ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖)
    (base : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (ν*D*h) (fun u=>(P u).1-u.1) p) :
    ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf, p.1=q.1 →
      ‖iteratedFDeriv ℝ 2 (relativeNormalOutput Sc P) p-
        iteratedFDeriv ℝ 2 (relativeNormalOutput Sc P) q‖≤
      (1+L)*‖iteratedFDeriv ℝ 2 P p-iteratedFDeriv ℝ 2 P q‖+
      correctedHessianProjectionBudget M D Cj Cmap*h*‖p-q‖ := by
  let Q := relativeNormalOutput Sc P
  let X := fun p : State=>(P p).1
  let Y := fun p : State=>(P p).2
  let B := fun p=>fderiv ℝ X p
  let J := ContinuousLinearMap.fst ℝ Plane ℝ
  have J1 : ‖J‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
    rw [one_mul]; exact norm_fst_le u
  have cap (p : State) (ps : p∈normalOpenStrip Sf) : |p.2|≤A+1 := by
    have e := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at e
    have b : |p.2-Sf p.1|<1 := ps
    linarith only [e,b,strip p.1]
  have bD (p : State) (ps : p∈normalOpenStrip Sf) : B p=J.comp (fderiv ℝ P p) :=
    ((pj p ps).1.differentiableAt (by decide)).hasFDerivAt.fst.fderiv
  have bnorm (p : State) (ps : p∈normalOpenStrip Sf) : ‖B p‖≤1+D := by
    have eq : fderiv ℝ (fun u=>(P u).1-u.1) p=B p-J :=
      (((pj p ps).1.fst.differentiableAt (by decide)).hasFDerivAt.sub J.hasFDerivAt).fderiv
    have e := (base p ((cap p ps).trans_lt (by linarith))).bound 1 le_rfl
    rw [norm_iteratedFDeriv_one,eq] at e
    have small : ν*D*h≤D := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul ν1 h1 hp.le zero_le_one) D0]
    exact (norm_le_norm_sub_add (B p) J).trans ((add_le_add (e.trans small) J1).trans_eq (add_comm _ _))
  have q2 (p : State) (ps : p∈normalOpenStrip Sf) (a b : State) :
      secondVariation Q p a b=(secondVariation P p a b).2-
        fderiv ℝ Sc (X p) (secondVariation P p a b).1-
        secondVariation Sc (X p) (B p a) (B p b) := by
    have r := SecondVariation.sub (pj p ps).1.snd (cr.contDiffAt.comp (g:=Sc) (f:=X) p (pj p ps).1.fst) a b
    change secondVariation Q p a b=_ at r
    rw [r]
    change secondVariation Y p a b-secondVariation (fun u=>Sc (X u)) p a b=_
    rw [SecondVariation.comp (f:=Sc) (g:=X) cr.contDiffAt (pj p ps).1.fst,
      show secondVariation Y p a b=(secondVariation P p a b).2 from
        SecondVariation.linear_comp (ContinuousLinearMap.snd ℝ Plane ℝ) (pj p ps).1 a b,
      show secondVariation X p a b=(secondVariation P p a b).1 from
        SecondVariation.linear_comp J (pj p ps).1 a b]
    unfold B
    ring
  intro p ps q qs same
  let Δ := ‖iteratedFDeriv ℝ 2 P p-iteratedFDeriv ℝ 2 P q‖
  let W := ‖p-q‖
  let C := correctedHessianProjectionBudget M D Cj Cmap
  have Δ0 : 0≤Δ := norm_nonneg _
  have W0 : 0≤W := norm_nonneg _
  have C0 : 0≤C := by unfold C correctedHessianProjectionBudget; positivity
  have shift : ‖X p-X q‖≤D*h*W := by
    have e := numerical_base_same_fibre_bound base (cap p ps) (cap q qs) same
    exact e.trans (by nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤D*h*W by positivity)])
  have bd : ‖B p-B q‖≤Cmap*h*W := by
    rw [bD p ps,bD q qs,←ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_mul J1 (maplip p ps q qs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have Dsc : ‖fderiv ℝ Sc (X p)-fderiv ℝ Sc (X q)‖≤M*(D*h*W) :=
    (sc1 _ _).trans (mul_le_mul_of_nonneg_left shift M0)
  apply second_variation_difference_norm (show 0≤(1+L)*Δ+C*h*W by positivity)
  intro a b
  rw [Real.norm_eq_abs,q2 p ps,q2 q qs]
  let u := secondVariation P p a b
  let v := secondVariation P q a b
  let f := fderiv ℝ Sc (X p)
  let g := fderiv ℝ Sc (X q)
  have e : ‖u-v‖≤Δ*‖a‖*‖b‖ := second_variation_difference_bound le_rfl a b
  have e1 := (norm_fst_le (u-v)).trans e
  have e2 := (norm_snd_le (u-v)).trans e
  have pb : ‖v.1‖≤Cj*h*‖a‖*‖b‖ := (norm_fst_le _).trans (SecondVariation.norm_bound (pj q qs).2 a b)
  have fterm : |f u.1-g v.1|≤(L*Δ+M*D*Cj*h*W)*‖a‖*‖b‖ := by
    rw [show f u.1-g v.1=f (u.1-v.1)+(f-g) v.1 by simp only [map_sub,sub_apply]; ring]
    have i := f.le_of_opNorm_le (slope _) (u.1-v.1)
    have j := (f-g).le_of_opNorm_le Dsc v.1
    have pb1 : ‖u.1-v.1‖≤Δ*‖a‖*‖b‖ := e1
    rw [Real.norm_eq_abs] at i j
    have k := mul_le_mul_of_nonneg_left pb1 L0
    have l := mul_le_mul_of_nonneg_left pb (show 0≤M*(D*h*W) by positivity)
    refine (abs_add_le ..).trans ((add_le_add (i.trans k) (j.trans l)).trans ?_)
    have small := mul_le_mul_of_nonneg_right h1 (show 0≤M*D*Cj*h*W*‖a‖*‖b‖ by positivity)
    nlinarith only [small]
  have ha (u : State) : ‖B p u-B q u‖≤Cmap*h*W*‖u‖ := (B p-B q).le_of_opNorm_le bd u
  have bp (u : State) : ‖B p u‖≤(1+D)*‖u‖ := (B p).le_of_opNorm_le (bnorm p ps) u
  have bq (u : State) : ‖B q u‖≤(1+D)*‖u‖ := (B q).le_of_opNorm_le (bnorm q qs) u
  have ht : |secondVariation Sc (X p) (B p a) (B p b)-
      secondVariation Sc (X q) (B q a) (B q b)|≤
        (M*D*(1+D)^2+2*M*(1+D)*Cmap)*h*W*‖a‖*‖b‖ := by
    have eq : secondVariation Sc (X p) (B p a) (B p b)-
        secondVariation Sc (X q) (B q a) (B q b)=
        (secondVariation Sc (X p) (B p a) (B p b)-secondVariation Sc (X q) (B p a) (B p b))+
        secondVariation Sc (X q) (B p a-B q a) (B p b)+
        secondVariation Sc (X q) (B q a) (B p b-B q b) := by
      simp only [SecondVariation.apply_eq,map_sub,sub_apply]
      ring
    rw [eq]
    have l : ‖iteratedFDeriv ℝ 2 Sc (X p)-iteratedFDeriv ℝ 2 Sc (X q)‖≤M*(D*h*W) :=
      (sc2lip _ _).trans (mul_le_mul_of_nonneg_left shift M0)
    have a1 : |secondVariation Sc (X p) (B p a) (B p b)-secondVariation Sc (X q) (B p a) (B p b)|≤
        M*(D*h*W)*((1+D)*‖a‖)*((1+D)*‖b‖) := by
      have k := second_variation_difference_bound l (B p a) (B p b)
      rw [Real.norm_eq_abs] at k
      exact k.trans (mul_le_mul (mul_le_mul_of_nonneg_left (bp a) (by positivity)) (bp b) (norm_nonneg _) (by positivity))
    have a2 : |secondVariation Sc (X q) (B p a-B q a) (B p b)|≤M*(Cmap*h*W*‖a‖)*((1+D)*‖b‖) :=
      (SecondVariation.norm_bound (sc2 _) _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (ha a) M0) (bp b) (norm_nonneg _) (by positivity))
    have a3 : |secondVariation Sc (X q) (B q a) (B p b-B q b)|≤M*((1+D)*‖a‖)*(Cmap*h*W*‖b‖) :=
      (SecondVariation.norm_bound (sc2 _) _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (bq a) M0) (ha b) (norm_nonneg _) (by positivity))
    exact ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
      ((add_le_add (add_le_add a1 a2) a3).trans_eq (by ring))
  change |u.2-f u.1-secondVariation Sc (X p) (B p a) (B p b)-
    (v.2-g v.1-secondVariation Sc (X q) (B q a) (B q b))|≤_
  rw [show u.2-f u.1-secondVariation Sc (X p) (B p a) (B p b)-
    (v.2-g v.1-secondVariation Sc (X q) (B q a) (B q b))=
    (u.2-v.2)-(f u.1-g v.1)-
      (secondVariation Sc (X p) (B p a) (B p b)-secondVariation Sc (X q) (B q a) (B q b)) by ring]
  exact ((abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)).trans
    ((add_le_add (add_le_add e2 fterm) ht).trans_eq (by unfold C correctedHessianProjectionBudget; ring))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

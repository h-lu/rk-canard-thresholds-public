module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeHessianFibre
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Second joint state jets used for the weighted actual cubic
remainder. Composition tracks the full Hessian and the difference
of both input tangents, without requiring a bounded base coordinate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem secondJet_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {p : E} {C : ℝ}
    (reg : ContDiffAt ℝ 2 f p) (val : ‖f p‖≤C) (fd : ‖fderiv ℝ f p‖≤C)
    (dd : ‖iteratedFDeriv ℝ 2 f p‖≤C) : FiniteJetBound 2 C f p := by
  refine ⟨reg,fun k hk=>?_⟩
  interval_cases k
  · rwa [norm_iteratedFDeriv_zero]
  · rwa [norm_iteratedFDeriv_one]
  · exact dd

theorem secondJet_fst {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E→F×G} {p : E} {C : ℝ} (j : FiniteJetBound 2 C f p) :
    FiniteJetBound 2 C (fun q=>(f q).1) p :=
  unit_image_jet j (ContinuousLinearMap.fst ℝ F G)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_fst_le q))

theorem secondJet_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E→F×G} {p : E} {C : ℝ} (j : FiniteJetBound 2 C f p) :
    FiniteJetBound 2 C (fun q=>(f q).2) p :=
  unit_image_jet j (ContinuousLinearMap.snd ℝ F G)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_snd_le q))

theorem scalar_product_second_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E→ℝ} {z : E} {C D : ℝ} (fj : FiniteJetBound 2 C f z) (gj : FiniteJetBound 2 D g z) :
    FiniteJetBound 2 (4*C*D) (fun u=>f u*g u) z := by
  have a := fj.mul gj
  rw [max_eq_right ((norm_nonneg _).trans fj.value),max_eq_right ((norm_nonneg _).trans gj.value),
    show (2:ℝ)^2=4 by norm_num] at a
  exact a

theorem mask_plane_second_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : E→ℝ} {f : E→Plane} {z : E} {C D : ℝ}
    (cj : FiniteJetBound 2 C χ z) (fj : FiniteJetBound 2 D f z) :
    FiniteJetBound 2 (4*C*D) (fun u=>χ u • f u) z :=
  (scalar_product_second_jet cj (secondJet_fst fj)).prodMk
    (scalar_product_second_jet cj (secondJet_snd fj))

theorem mask_divided_second_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : E→ℝ} {f : E→State} {z : E} {C D : ℝ}
    (cj : FiniteJetBound 2 C χ z) (fj : FiniteJetBound 2 D f z) :
    FiniteJetBound 2 (4*C*D) (fun u=>χ u • f u) z :=
  (mask_plane_second_jet cj (secondJet_fst fj)).prodMk
    (scalar_product_second_jet cj (secondJet_snd fj))

theorem weighted_second_jet {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E} {f : Fin n→E→F}
    {b : Fin n→ℝ} {B J : ℝ} (J0 : 0≤J) (wt : ∑ i, |b i|≤B)
    (jet : ∀ i, FiniteJetBound 2 J (f i) p) :
    FiniteJetBound 2 (B*J) (fun q=>∑ i, b i • f i q) p := by
  have j (i : Fin n) := (jet i).smul (b i)
  refine ⟨ContDiffAt.sum (fun i _=>(j i).regular),fun k hk=>?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>(j i).regular.of_le (by exact_mod_cast hk))]
  calc _≤∑ i, ‖iteratedFDeriv ℝ k (fun q=>b i • f i q) p‖ := norm_sum_le ..
    _≤∑ i, |b i| *J := Finset.sum_le_sum fun i _=>(j i).bound k hk
    _≤B*J := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right wt J0

/-- The inner value is not needed in this state-composition estimate.
This matters for the global completed base, which is unbounded. -/
theorem second_jet_comp_derivatives {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : F→Y} {g : E→F} {z : E} {C L M : ℝ}
    (fj : FiniteJetBound 2 C f (g z)) (gr : ContDiffAt ℝ 2 g z)
    (L1 : 1≤L) (M0 : 0≤M) (gd : ‖fderiv ℝ g z‖≤L) (gh : ‖iteratedFDeriv ℝ 2 g z‖≤M) :
    FiniteJetBound 2 (C*(L^2+M)) (fun u=>f (g u)) z := by
  have C0 := (norm_nonneg _).trans fj.value
  have L0 := zero_le_one.trans L1
  have dfd : ‖fderiv ℝ f (g z)‖≤C := by rw [←norm_iteratedFDeriv_one]; exact fj.bound 1 (by decide)
  have Lb : L≤L^2+M := by nlinarith only [L1,M0,mul_le_mul_of_nonneg_left L1 L0]
  apply secondJet_of (fj.regular.comp z gr)
  · exact fj.value.trans (by nlinarith only [C0,mul_nonneg C0 M0,mul_le_mul_of_nonneg_left L1 C0,
      mul_le_mul_of_nonneg_left Lb C0])
  · have d : HasFDerivAt (fun u=>f (g u)) ((fderiv ℝ f (g z)).comp (fderiv ℝ g z)) z :=
      ((fj.regular.differentiableAt (by decide)).hasFDerivAt.comp z (gr.differentiableAt (by decide)).hasFDerivAt)
    change ‖fderiv ℝ (fun u=>f (g u)) z‖≤_
    rw [d.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul dfd gd (norm_nonneg _) C0).trans
      (mul_le_mul_of_nonneg_left Lb C0))
  · apply SecondVariation.norm_of_unit (by positivity)
    intro a b ha hb
    change ‖secondVariation (fun u=>f (g u)) z a b‖≤_
    rw [SecondVariation.comp fj.regular gr]
    have ga : ‖fderiv ℝ g z a‖≤L := ((fderiv ℝ g z).le_of_opNorm_le gd a).trans
      (mul_le_of_le_one_right L0 ha)
    have gb : ‖fderiv ℝ g z b‖≤L := ((fderiv ℝ g z).le_of_opNorm_le gd b).trans
      (mul_le_of_le_one_right L0 hb)
    have gm : ‖secondVariation g z a b‖≤M := (SecondVariation.norm_bound gh a b).trans
      (mul_le_of_le_one_right (show 0≤M*‖a‖ by positivity) hb |>.trans (mul_le_of_le_one_right M0 ha))
    have e := ((fderiv ℝ f (g z)).le_of_opNorm_le dfd (secondVariation g z a b)).trans
      (mul_le_mul_of_nonneg_left gm C0)
    have ff := (SecondVariation.norm_bound (fj.bound 2 le_rfl) (fderiv ℝ g z a) (fderiv ℝ g z b)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ga C0) gb (norm_nonneg _) (by positivity))
    exact (norm_add_le ..).trans ((add_le_add e ff).trans_eq (by ring))

theorem graph_lift_second_bounds {S : Plane→ℝ} {z : Plane} {L M : ℝ}
    (L1 : 1≤L) (M0 : 0≤M) (sr : ContDiffAt ℝ 2 S z)
    (sd : ‖fderiv ℝ S z‖≤L) (sh : ‖iteratedFDeriv ℝ 2 S z‖≤M) :
    let F := fun u : Plane=>(u,S u)
    ContDiffAt ℝ 2 F z ∧ ‖fderiv ℝ F z‖≤L ∧ ‖iteratedFDeriv ℝ 2 F z‖≤M := by
  dsimp only
  refine ⟨contDiffAt_id.prodMk sr,?_,?_⟩
  · have d := (hasFDerivAt_id (𝕜:=ℝ) z).prodMk (sr.differentiableAt (by decide)).hasFDerivAt
    have d' : HasFDerivAt (fun u : Plane=>(u,S u)) _ z := d
    rw [d'.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans L1)
    intro u
    change max ‖u‖ ‖fderiv ℝ S z u‖≤L*‖u‖
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) L1) ((fderiv ℝ S z).le_of_opNorm_le sd u)
  · apply SecondVariation.norm_of_unit M0
    intro a b ha hb
    change ‖secondVariation (fun u : Plane=>(id u,S u)) z a b‖≤_
    rw [SecondVariation.prod contDiffAt_id sr,show secondVariation (id:Plane→Plane) z a b=0 from
      SecondVariation.linear (ContinuousLinearMap.id ℝ Plane) z a b]
    rw [norm_prod_le_iff,norm_zero]
    refine ⟨M0,?_⟩
    exact (SecondVariation.norm_bound sh a b).trans
      ((mul_le_of_le_one_right (show 0≤M*‖a‖ by positivity) hb).trans (mul_le_of_le_one_right M0 ha))

/-- The actual second-jet integration rule uses finite differences.
First compare the rates on the common translated convex domain,
then take the derivative of the actual endpoint difference. -/
theorem time_integrate_local_graph_second_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set Plane} {z : Plane} {R A : ℝ→Plane→Y} {C h : ℝ}
    (C0 : 0≤C) (h0 : 0≤h) (op : IsOpen O) (cv : Convex ℝ O) (hz : z∈O)
    (zero : ∀ u∈O,R 0 u=0)
    (der : ∀ u∈O, ∀ t∈Icc 0 h, HasDerivAt (fun s=>R s u) (A t u) t)
    (jets : ∀ u∈O, ∀ t∈Icc 0 h, FiniteJetBound 2 C (A t) u)
    (reg : ∀ u∈O, ContDiffAt ℝ 2 (R h) u) :
    FiniteJetBound 2 (C*h) (R h) z := by
  have first := time_integrate_local_graph_first_jet C0 h0 op cv hz zero der
    (fun u hu t ht=>(jets u hu t ht).mono (by decide) le_rfl) ((reg z hz).of_le (by decide))
  have lip (t : ℝ) (ht : t∈Icc 0 h) (u v : Plane) (hu : u∈O) (hv : v∈O) :
      ‖A t u-A t v‖≤C*‖u-v‖ :=
    cv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(jets x hx t ht).regular.differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (jets x hx t ht).bound 1 (by decide)) hv hu
  have dlip (t : ℝ) (ht : t∈Icc 0 h) (u v : Plane) (hu : u∈O) (hv : v∈O) :
      ‖fderiv ℝ (A t) u-fderiv ℝ (A t) v‖≤C*‖u-v‖ :=
    cv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>((jets x hx t ht).regular.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (jets x hx t ht).bound 2 le_rfl) hv hu
  have endlip : LipschitzOnWith ⟨C*h,by positivity⟩ (fderiv ℝ (R h)) O := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    let e := u-v
    let sh := fun a : Plane=>e+a
    let O' := O ∩ sh ⁻¹' O
    have sop : IsOpen O' := op.inter (op.preimage (by fun_prop))
    have cv' : Convex ℝ O' := cv.inter (cv.translate_preimage_right e)
    have vh : v∈O' := ⟨hv,by change e+v∈O; rwa [sub_add_cancel]⟩
    let R' := fun t a=>R t (sh a)-R t a
    let A' := fun t a=>A t (sh a)-A t a
    have dEq {f : Plane→Y} {a : Plane} (r1 : ContDiffAt ℝ 1 f (sh a)) (r2 : ContDiffAt ℝ 1 f a) :
        fderiv ℝ (fun x=>f (sh x)-f x) a=fderiv ℝ f (sh a)-fderiv ℝ f a := by
      have l : HasFDerivAt sh (ContinuousLinearMap.id ℝ Plane) a := (hasFDerivAt_id a).const_add e
      have d : HasFDerivAt (fun x=>f (sh x)-f x) _ a :=
        ((r1.differentiableAt (by decide)).hasFDerivAt.comp a l).sub (r2.differentiableAt (by decide)).hasFDerivAt
      rw [d.fderiv,ContinuousLinearMap.comp_id]
    have j := time_integrate_local_graph_first_jet (R:=R') (A:=A') (C:=C*‖e‖) (by positivity)
      h0 sop cv' vh
      (fun a ha=>by dsimp [R']; rw [zero _ ha.2,zero _ ha.1,sub_self])
      (fun a ha t ht=>(der (sh a) ha.2 t ht).sub (der a ha.1 t ht)) ?_
      (((reg (sh v) vh.2).comp v (show ContDiffAt ℝ 2 sh v by fun_prop)).sub (reg v hv) |>.of_le (by decide))
    · have d := j.bound 1 le_rfl
      rw [norm_iteratedFDeriv_one] at d
      change ‖fderiv ℝ (fun x=>R h (sh x)-R h x) v‖≤_ at d
      rw [dEq ((reg (sh v) vh.2).of_le (by decide)) ((reg v hv).of_le (by decide)),
        show sh v=u from sub_add_cancel u v] at d
      rw [dist_eq_norm,dist_eq_norm]
      change ‖fderiv ℝ (R h) u-fderiv ℝ (R h) v‖≤C*h*‖u-v‖
      exact d.trans_eq (by dsimp [e]; ring)
    · intro a ha t ht
      have r1 := ((jets (sh a) ha.2 t ht).regular.of_le (by decide : (1:ℕ∞ω)≤2))
      have r2 := ((jets a ha.1 t ht).regular.of_le (by decide : (1:ℕ∞ω)≤2))
      have distance : sh a-a=e := add_sub_cancel_right e a
      apply firstJet_of ((r1.comp a (show ContDiffAt ℝ 1 sh a by fun_prop)).sub r2)
      · have d := lip t ht (sh a) a ha.2 ha.1
        rwa [distance] at d
      · change ‖fderiv ℝ (fun x=>A t (sh x)-A t x) a‖≤_
        rw [dEq r1 r2]
        have d := dlip t ht (sh a) a ha.2 ha.1
        rwa [distance] at d
  refine secondJet_of (reg z hz) first.value ?_ ?_
  · rw [←norm_iteratedFDeriv_one]; exact first.bound 1 le_rfl
  · rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact norm_fderiv_le_of_lipschitzOn ℝ (op.mem_nhds hz) endlip

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

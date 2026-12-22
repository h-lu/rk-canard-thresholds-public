module
public import RKPilot.GeneralTableau.MatchedCommonAlignedSlope
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! Project the actual R11 ambient C¹ defect into reference-normal
coordinates. The displaced reference argument contributes a
derivative difference, not merely its value Lipschitz bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def relativeNormalOutput (Sf : Plane→ℝ) (F : State→State) (p : State) : ℝ :=
  (F p).2-Sf (F p).1

def relativeNormalDefect (Sf : Plane→ℝ) (P F : State→State) (p : State) : ℝ :=
  relativeNormalOutput Sf P p-relativeNormalOutput Sf F p

theorem reference_first_derivative_lip {Sf : Plane→ℝ} {B : ℝ}
    (jet : boundedJointJet 6 B Sf) :
    ∀ x y, ‖fderiv ℝ Sf x-fderiv ℝ Sf y‖≤B*‖x-y‖ := by
  intro x y
  exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _=>(jet.1.fderiv_right (m:=5) (by decide)).differentiable (by decide) p)
    (fun p _=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact jet.2 p 2 (by decide))
    (mem_univ y) (mem_univ x)

set_option maxHeartbeats 1500000 in
/-- A genuine C¹ projection estimate for the difference of two base
maps. The second term is controlled by the second reference jet
and the actual derivative of the time-map base. -/
theorem reference_base_difference_jet {Sf : Plane→ℝ} {f g : State→Plane} {p : State}
    {B C : ℝ} (B0 : 0≤B) (ref : boundedJointJet 6 B Sf)
    (fr : ContDiffAt ℝ 1 f p) (gr : ContDiffAt ℝ 1 g p)
    (gd : ‖fderiv ℝ g p‖≤2)
    (j : FiniteJetBound 1 C (fun q=>f q-g q) p) :
    FiniteJetBound 1 (3*B*C) (fun q=>Sf (f q)-Sf (g q)) p := by
  have C0 := (norm_nonneg _).trans j.value
  have sr : ContDiff ℝ 1 Sf := ref.1.of_le (by decide)
  have slope := (bounded_slope (by decide : (1:ℕ)≤6) ref).2
  have rg : ContDiffAt ℝ 1 (fun q=>Sf (f q)-Sf (g q)) p :=
    (sr.contDiffAt.comp p fr).sub (sr.contDiffAt.comp p gr)
  apply firstJet_of rg
  · have v := (slope (f p) (g p)).trans (mul_le_mul_of_nonneg_left j.value B0)
    rw [Real.norm_eq_abs]
    exact v.trans (by nlinarith only [mul_nonneg B0 C0])
  · let U := fderiv ℝ Sf (f p)
    let V := fderiv ℝ Sf (g p)
    let X := fderiv ℝ f p
    let Y := fderiv ℝ g p
    have df : HasFDerivAt (fun q=>Sf (f q)) (U.comp X) p :=
      ((sr.differentiable (by decide) (f p)).hasFDerivAt.comp p (fr.differentiableAt (by decide)).hasFDerivAt)
    have dg : HasFDerivAt (fun q=>Sf (g q)) (V.comp Y) p :=
      ((sr.differentiable (by decide) (g p)).hasFDerivAt.comp p (gr.differentiableAt (by decide)).hasFDerivAt)
    have dd := df.fun_sub dg
    have dbase : HasFDerivAt (fun q=>f q-g q) (X-Y) p :=
      (fr.differentiableAt (by decide)).hasFDerivAt.fun_sub (gr.differentiableAt (by decide)).hasFDerivAt
    have xy : ‖X-Y‖≤C := by
      rw [←dbase.fderiv,←norm_iteratedFDeriv_one]
      exact j.bound 1 le_rfl
    have uBd : ‖U‖≤B := by rw [←norm_iteratedFDeriv_one]; exact ref.2 _ 1 (by decide)
    have uv : ‖U-V‖≤B*C :=
      (reference_first_derivative_lip ref (f p) (g p)).trans (mul_le_mul_of_nonneg_left j.value B0)
    have dEq : U.comp X-V.comp Y=U.comp (X-Y)+(U-V).comp Y := by
      apply ContinuousLinearMap.ext
      intro v
      change U (X v)-V (Y v)=U (X v-Y v)+(U (Y v)-V (Y v))
      rw [map_sub]; ring
    rw [dd.fderiv,dEq]
    calc _≤‖U.comp (X-Y)‖+‖(U-V).comp Y‖ := norm_add_le ..
      _≤‖U‖*‖X-Y‖+‖U-V‖*‖Y‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le ..) (ContinuousLinearMap.opNorm_comp_le ..)
      _≤B*C+(B*C)*2 := add_le_add (mul_le_mul uBd xy (norm_nonneg _) B0)
        (mul_le_mul uv gd (norm_nonneg _) (mul_nonneg B0 C0))
      _=_ := by ring

theorem relative_normal_defect_jet {Sf : Plane→ℝ} {P F : State→State}
    {p : State} {B C Cb : ℝ} (B0 : 0≤B) (ref : boundedJointJet 6 B Sf)
    (pr : ContDiffAt ℝ 1 P p) (fr : ContDiffAt ℝ 1 F p)
    (fd : ‖fderiv ℝ (fun q=>(F q).1) p‖≤2)
    (dj : FiniteJetBound 1 C (fun q=>P q-F q) p)
    (bj : FiniteJetBound 1 Cb (fun q=>(P q).1-(F q).1) p) :
    FiniteJetBound 1 (C+3*B*Cb) (relativeNormalDefect Sf P F) p := by
  have j := (firstJet_snd dj).sub (reference_base_difference_jet B0 ref pr.fst fr.fst fd bj)
  refine j.congr_eventuallyEq (Eventually.of_forall fun q=>?_)
  change (P q).2-(F q).2-(Sf (P q).1-Sf (F q).1)=relativeNormalDefect Sf P F q
  unfold relativeNormalDefect relativeNormalOutput
  ring

/-- The actual common ambient normal defect, in reference-normal
coordinates, remains cubic in C¹ on the entire closed strip.
There is no extra ν factor claimed for its full derivative. -/
theorem ambient_relative_normal_defect_jets {P : State→State} {Sf : Plane→ℝ}
    {G : State→State} {g : State→ℝ→State} {A B ν H K h Cv Cd : ℝ}
    (B0 : 0≤B) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H) (Cd0 : 0≤Cd)
    (ref : boundedJointJet 6 B Sf) (strip : ∀ z, |Sf z|≤A)
    (flow : ShortAmbientFlow G H K g)
    (pj : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 Cv (fun q=>P q-q) p)
    (dj : ∀ p∈normalStrip Sf,
      FiniteJetBound 1 (Cd*h^3) (fun q=>P q-g q h) p ∧
      FiniteJetBound 1 (ν*Cd*h^3) (fun q=>(P q).1-(g q h).1) p) :
    ∀ p∈normalStrip Sf,
      FiniteJetBound 1 ((1+3*B)*Cd*h^3) (relativeNormalDefect Sf P (fun q=>g q h)) p := by
  have ht : h∈Icc (-(2*H)) (2*H) := ⟨by linarith only [hh.1,Hp],by linarith only [hh.2,Hp]⟩
  have freg := flow.regular h ht
  have lip : LipschitzWith 2 (fun q=>(g q h).1) := LipschitzWith.of_dist_le_mul fun p q=>by
    rw [dist_eq_norm,dist_eq_norm]
    exact (norm_fst_le (g p h-g q h)).trans (flow.lip p q h ht)
  intro p ps
  have cap : |p.2|<A+2 := by
    have a := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at a
    have b : |p.2-Sf p.1|≤1 := ps
    linarith only [a,b,strip p.1]
  have pr : ContDiffAt ℝ 1 P p := ((pj p cap).regular.add (contDiffAt_id (x:=p))).congr_of_eventuallyEq
    (Eventually.of_forall fun q=>show P q=P q-q+q by abel)
  have fd : ‖fderiv ℝ (fun q=>(g q h).1) p‖≤2 := norm_fderiv_le_of_lipschitz ℝ lip
  have j := relative_normal_defect_jet B0 ref pr freg.contDiffAt fd (dj p ps).1 (dj p ps).2
  refine j.mono le_rfl ?_
  have h0 := hh.1
  have e := mul_le_mul_of_nonneg_right ν1 (show 0≤3*B*Cd*h^3 by positivity)
  nlinarith only [e]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

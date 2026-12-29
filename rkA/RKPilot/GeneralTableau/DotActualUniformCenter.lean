module
public import RKPilot.GeneralTableau.DotRetainedCenterShield
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMatchedRoots
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Physical ParallelWeightedTransport NumericRoot FlowLimit A06 FoldResidual BridgeDetuning MatchedCollar NumericRoot.Sharp
noncomputable section

private theorem absorb_weighted_tail {a d s Q t : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ Q*t) :
    a*t+d*s ≤ (|a|+|d| *Q)*t := by
  calc
    _ ≤ |a| *t+|d| *s :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) ht)
        (mul_le_mul_of_nonneg_right (le_abs_self _) hs)
    _ ≤ |a| *t+|d| *(Q*t) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hst (abs_nonneg _))
    _ = _ := by ring

/-- Actual R39 one-wing envelope, with both retained terminal costs absorbed.
A single constant is chosen before the radius, step and center functions. -/
theorem retained_center_radius_bounds_absorbed (U : Uniform) (b : Rates) (hδ : 0 < U.δ)
    (C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter CW : ℝ)
    (hCW : 0 ≤ CW) :
    ∃ Q > (0:ℝ), ∀ r, 0 < r → r ≤ 1 → ∀ g,
      RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax Couter b g →
      ∀ L ∈ Icc U.Llo U.Lhi,
        |derivWithin g (Icc U.Llo U.Lhi) L| ≤ Q*r ∧ (|L| ≤ CW*r → |g L| ≤ Q*r^2) := by
  obtain ⟨Q, Qp, hQ⟩ := retained_center_shield_absorption U b hδ
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  let Claunch := (1+Kmesh*U.δ)*Couter
  let Cjoint := retainedJointColumnBudget U Bmix Kflow Cl Kmesh b
  let Cprod := retainedProductColumnBudget U B Cmult b
  let Cquad := retainedHermiteQuadratureColumnBudget Cmult Kmesh Cl b
  let Cval := retainedCenterValueBudget U B b
  let Cq := retainedCenterQuadratureBudget U K C b
  let Ad := Cjoint+Cprod*(2+detuningWidth U)+Γ*Cquad
  let Bd := Mv*(1+Kmesh*U.δ)+Claunch+16*Cmult*(6+U.δ)^4*(Mv+Qmax+Claunch)
  let Av := Cval*(2+CW)+2*Γ*Cq
  let Bv := Mv+Qmax+Claunch+Γ*U.δ/2
  let D := |Ad| + |Bd| * Q
  let V := |Av| + |Bv| * Q
  refine ⟨max 1 (max D V), lt_of_lt_of_le (by norm_num) (le_max_left ..), ?_⟩
  intro r hr hr1 g hg L hL
  have hp : 0 ≤ retainedCenterShield U b r := by
    unfold retainedCenterShield transportAmplitude
    positivity
  let s := retainedCenterShield U b r
  obtain ⟨hv, hd⟩ := hQ r hr hr1
  have hd0 : 0 ≤ s/r^3 := div_nonneg hp (pow_nonneg hr.le _)
  have ad : |derivWithin g (Icc U.Llo U.Lhi) L| ≤ Ad*r+Bd*(s/r^3) := by
    exact (hg L hL).1.trans_eq (by dsimp only [Ad,Bd,s,Claunch,Kmesh,Cl,Cmult,Cjoint,Cprod,Cquad]; ring)
  constructor
  · exact ad.trans ((absorb_weighted_tail hr.le hd0 hd).trans
      (mul_le_mul_of_nonneg_right ((le_max_left D V).trans (le_max_right 1 _)) hr.le))
  · intro win
    have av : |g L| ≤ Av*r^2+Bv*s := by
      exact ((hg L hL).2 CW hCW win).trans_eq (by dsimp only [Av,Bv,s,Cval,Cq,Claunch,Kmesh]; ring)
    exact av.trans ((absorb_weighted_tail (sq_nonneg r) hp hv).trans
      (mul_le_mul_of_nonneg_right ((le_max_right D V).trans (le_max_right 1 _)) (sq_nonneg r)))

/-- On the canonical response window, compare the actual pasted numerical
selection to the same continuous selection. The shared height correction
cancels and the two retained normalized center bounds give h²r⁶. -/
theorem actual_canonical_split_difference_small_radius
    {U : Uniform} {b : Rates} (hδ : 0 < U.δ)
    (C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter CW : ℝ)
    (hCW : 0 ≤ CW) :
    ∃ Q > (0:ℝ), ∀ {ρ : Radii} {n : ℕ} {T : Table n}
      {φ : ℝ → ℝ} {f : Selection} {d r h : ℝ},
      0 < r → r ≤ 1 → 0 < h →
      ∀ (S : Wing → Plane → ℝ) (a : Wing → ℝ → ℝ) (N : Wing → ℝ → ℕ),
      let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
      let cn := fun w => normalizedHermiteCenter T f w r h
        (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
      (∀ w, RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax Couter b (cn w)) →
      ∀ L ∈ Icc U.Llo U.Lhi, |L| ≤ CW*r →
        |detuningSplit m r L-detuningSplit f r L| ≤ Q*h^2*r^6 := by
  obtain ⟨Q, hQ, q⟩ := retained_center_radius_bounds_absorbed U b hδ
    C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter CW hCW
  refine ⟨2*Q, by positivity, ?_⟩
  intro ρ n T φ f d r h hr hr1 hh S a N
  dsimp only
  intro bounds L hL hwin
  let cn := fun w => normalizedHermiteCenter T f w r h
    (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
  have eq := same_completed_center_split_identity (ρ:=ρ) (T:=T)
    (φ:=φ) (U:=U) (f:=f) (d:=d) hr hh S a N L
  dsimp only at eq
  rw [eq, abs_mul, abs_of_nonneg (show 0 ≤ h^2*r^4 by positivity)]
  have hb (w : Wing) : |cn w L| ≤ Q*r^2 :=
    (q r hr hr1 (cn w) (bounds w) L hL).2 hwin
  have diff := (abs_sub (cn .repelling L) (cn .attracting L)).trans
    (add_le_add (hb .repelling) (hb .attracting))
  calc
    _ ≤ (h^2*r^4)*(Q*r^2+Q*r^2) := mul_le_mul_of_nonneg_left diff (by positivity)
    _ = _ := by ring

/-- Read the h²r⁶ two-wing error at the actual numerical root and use the
actual continuous L-slope. The resulting physical root bound is h²r⁵.
Root existence and the center envelopes are separate inputs. -/
theorem actual_canonical_root_difference_small_radius
    {U : Uniform} {b : Rates} (hδ : 0 < U.δ)
    (C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter CW : ℝ)
    (hCW : 0 ≤ CW) :
    ∃ Q > (0:ℝ), ∀ {ρ : Radii} {n : ℕ} {T : Table n}
      {φ : ℝ → ℝ} {f : Selection} {d r h : ℝ},
      r ≤ 1 → 0 < h → ActualCanonicalFlowWindow U f r CW →
      ∀ (S : Wing → Plane → ℝ) (a : Wing → ℝ → ℝ) (N : Wing → ℝ → ℕ),
      let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
      let cn := fun w => normalizedHermiteCenter T f w r h
        (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
      (∀ w, RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax Couter b (cn w)) →
      ∀ Lf Lm, |Lf| ≤ CW*r → |Lm| ≤ CW*r →
        detuningSplit f r Lf = 0 → detuningSplit m r Lm = 0 →
        |r^2*Lm-r^2*Lf| ≤ Q*h^2*r^5 := by
  obtain ⟨Q, hQ, q⟩ := actual_canonical_split_difference_small_radius (b:=b) hδ
    C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter CW hCW
  let c := actualFlowCenterLower U
  have hc : 0 < c := by unfold c actualFlowCenterLower; positivity
  refine ⟨Q/c, div_pos hQ hc, ?_⟩
  intro ρ n T φ f d r h hr1 hh flow S a N
  dsimp only
  intro bounds Lf Lm hLf hLm hf hm
  have hr := flow.radius
  have hi (L : ℝ) (hL : |L|≤CW*r) : L∈Icc U.Llo U.Lhi :=
    ⟨(flow.interior L hL).1.le, (flow.interior L hL).2.le⟩
  have gap := q (ρ:=ρ) (T:=T) (φ:=φ) (f:=f) (d:=d) hr hr1 hh S a N bounds Lm (hi Lm hLm) hLm
  rw [hm, zero_sub, abs_neg] at gap
  have diff : c*r^3*|Lm-Lf| ≤ |detuningSplit f r Lm| := by
    rcases le_total Lf Lm with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      have b := actual_split_increase flow.slope (hi Lf hLf) (hi Lm hLm) e
      rw [hf, sub_zero] at b
      exact b.trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr e), neg_sub]
      have b := actual_split_increase flow.slope (hi Lm hLm) (hi Lf hLf) e
      rw [hf, zero_sub] at b
      exact b.trans (neg_le_abs _)
  have k : |Lm-Lf| ≤ Q*h^2*r^6/(c*r^3) := by
    apply (le_div_iff₀ (mul_pos hc (pow_pos hr _))).mpr
    rw [mul_comm]
    exact diff.trans gap
  rw [show r^2*Lm-r^2*Lf=r^2*(Lm-Lf) by ring, abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact (mul_le_mul_of_nonneg_left k (sq_nonneg r)).trans_eq (by field_simp [hc.ne',hr.ne'])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

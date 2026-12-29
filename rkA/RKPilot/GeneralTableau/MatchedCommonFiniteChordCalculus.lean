module
public import RKPilot.GeneralTableau.MatchedCommonComparatorSlopeDetuning

/-! R28. Differentiate a finite chord integral with two moving
endpoints. The compact convex domain and the continuous actual
differential give a uniform linearization on the entire segment.
This also works at a detuning face; no extension outside the
admitted rectangle is required. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def finiteChord (a b : E) (s : ℝ) : E := (1-s) • b+s • a

theorem finiteChord_mem {D : Set E} (conv : Convex ℝ D) {a b : E}
    (ha : a∈D) (hb : b∈D) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    finiteChord a b s∈D := conv hb ha (sub_nonneg.mpr hs.2) hs.1 (by ring)

theorem finiteChord_continuous (a b : E) : Continuous (finiteChord a b) := by
  unfold finiteChord
  fun_prop

theorem compact_chord_linearization {D : Set E} {G : E→ℝ} {A : E→E→L[ℝ] ℝ}
    (compact : IsCompact D) (conv : Convex ℝ D)
    (reg : ∀ x∈D, HasFDerivWithinAt G (A x) D x)
    (cont : ContinuousOn A D) {ε : ℝ} (ep : 0<ε) :
    ∃ δ>0, ∀ x∈D, ∀ y∈D, ‖y-x‖<δ →
      |G y-G x-A x (y-x)|≤ε*‖y-x‖ := by
  obtain ⟨δ,dp,unif⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont) ε ep
  refine ⟨δ,dp,?_⟩
  intro x hx y hy near
  let S := D∩ball x δ
  have xs : x∈S := ⟨hx,mem_ball_self dp⟩
  have ys : y∈S := ⟨hy,by rwa [mem_ball,dist_eq_norm]⟩
  have cS : Convex ℝ S := conv.inter (convex_ball x δ)
  let f := fun t : E=>G t-A x t
  have der (t : E) (ht : t∈S) :
      HasFDerivWithinAt f (A t-A x) S t :=
    ((reg t ht.1).sub (A x).hasFDerivAt.hasFDerivWithinAt).mono inter_subset_left
  have bd (t : E) (ht : t∈S) : ‖A t-A x‖≤ε := by
    have h := unif t ht.1 x hx ht.2
    rw [dist_eq_norm] at h
    exact h.le
  have e := cS.norm_image_sub_le_of_norm_hasFDerivWithin_le der bd xs ys
  change |(G y-A x y)-(G x-A x x)|≤_ at e
  rw [map_sub]
  have eq : G y-G x-((A x) y-(A x) x)=(G y-A x y)-(G x-A x x) := by ring
  rw [eq]
  exact e

theorem chord_linear_motion {a b da db : E} {t err : ℝ}
    (_err0 : 0≤err) (s : ℝ) (hs : s∈Icc 0 1)
    {a' b' : E} (ea : ‖a'-a-t • da‖≤err) (eb : ‖b'-b-t • db‖≤err) :
    ‖finiteChord a' b' s-finiteChord a b s-t • finiteChord da db s‖≤err := by
  have eq : finiteChord a' b' s-finiteChord a b s-t • finiteChord da db s=
      (1-s) • (b'-b-t • db)+s • (a'-a-t • da) := by
    unfold finiteChord
    module
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left eb (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left ea hs.1)).trans_eq (by ring)

theorem finiteChord_norm_bound (a b : E) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    ‖finiteChord a b s‖≤‖a‖+‖b‖ := by
  unfold finiteChord
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  have h := mul_le_of_le_one_left (norm_nonneg b) (show 1-s≤1 by linarith only [hs.1])
  exact (add_le_add h (mul_le_of_le_one_left (norm_nonneg a) hs.2)).trans_eq (by ring)

/-- A genuine derivative of the finite average, including moving
endpoints and all points of the chord. The continuity used here is
continuity of the actual differential, not differentiation of a
pointwise bound. Compactness provides uniform remainders (not a
uniform extension of the interval in the physical parameters). -/
theorem finite_chord_average_derivative {D : Set E} {G : E→ℝ}
    {A : E→E→L[ℝ] ℝ} {I : Set ℝ} {L : ℝ} {a b : ℝ→E} {da db : E}
    (compact : IsCompact D) (conv : Convex ℝ D)
    (reg : ∀ x∈D, HasFDerivWithinAt G (A x) D x) (cont : ContinuousOn A D)
    (ha : a L∈D) (hb : b L∈D)
    (near : ∀ᶠ l in 𝓝[I] L, a l∈D ∧ b l∈D)
    (ad : HasDerivWithinAt a da I L) (bd : HasDerivWithinAt b db I L) :
    HasDerivWithinAt (fun l=>∫ s in (0:ℝ)..1,G (finiteChord (a l) (b l) s))
      (∫ s in (0:ℝ)..1,A (finiteChord (a L) (b L) s) (finiteChord da db s)) I L := by
  let C := Icc (0:ℝ) 1
  let z := fun (s l : ℝ)=>finiteChord (a l) (b l) s
  let v := finiteChord da db
  let F := fun l s=>G (z s l)
  let Df := fun s=>A (z s L) (v s)
  have gc : ContinuousOn G D := fun x hx=>(reg x hx).continuousWithinAt
  have zmem (l : ℝ) (hl : a l∈D ∧ b l∈D) : MapsTo (fun s=>z s l) C D :=
    fun s hs=>finiteChord_mem conv hl.1 hl.2 hs
  have Fc (l : ℝ) (hl : a l∈D ∧ b l∈D) : ContinuousOn (F l) C :=
    gc.comp (finiteChord_continuous _ _).continuousOn (zmem l hl)
  have Ac : ContinuousOn (fun s=>A (z s L)) C :=
    cont.comp (finiteChord_continuous _ _).continuousOn (zmem L ⟨ha,hb⟩)
  have Dc : ContinuousOn Df C := Ac.clm_apply (finiteChord_continuous _ _).continuousOn
  have iF (l : ℝ) (hl : a l∈D ∧ b l∈D) : IntervalIntegrable (F l) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Fc l hl
  have iD : IntervalIntegrable Df volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Dc
  obtain ⟨K,Kb⟩ := compact.bddAbove_image cont.norm
  let K' := max K 1
  have K0 : 0<K' := zero_lt_one.trans_le (le_max_right ..)
  have AK (x : E) (hx : x∈D) : ‖A x‖≤K' := (Kb (mem_image_of_mem _ hx)).trans (le_max_left ..)
  let M := ‖da‖+‖db‖+1
  have Mp : 0<M := by unfold M; positivity
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε ep
  let e := min 1 (ε/(2*K'))
  have ep' : 0<e := lt_min zero_lt_one (div_pos ep (by positivity))
  have e1 : e≤1 := min_le_left ..
  have ebound : K'*e≤ε/2 := by
    have u := (le_div_iff₀ (show 0<2*K' by positivity)).mp
      (min_le_right (1:ℝ) (ε/(2*K')))
    change e*(2*K')≤ε at u
    linarith only [u]
  obtain ⟨δ,dp,lin⟩ := compact_chord_linearization compact conv reg cont (ε:=ε/(2*M)) (by positivity)
  have clos : ∀ᶠ l in 𝓝[I] L, |l-L|<δ/M := by
    apply nhdsWithin_le_nhds
    exact (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      (by simp [div_pos dp Mp])
  filter_upwards [near, ad.isLittleO.bound ep', bd.isLittleO.bound ep',clos] with l hl ea eb close
  have point (s : ℝ) (hs : s∈C) :
      |F l s-F L s-(l-L)*Df s|≤ε*|l-L| := by
    let x := z s L
    let y := z s l
    have err : ‖y-x-(l-L) • v s‖≤e*|l-L| :=
      chord_linear_motion (mul_nonneg ep'.le (abs_nonneg _)) s hs ea eb
    have vel : ‖v s‖≤‖da‖+‖db‖ := finiteChord_norm_bound _ _ hs
    have delta : ‖y-x‖≤M*|l-L| := by
      have b := norm_le_norm_sub_add (y-x) ((l-L) • v s)
      rw [norm_smul,Real.norm_eq_abs] at b
      dsimp [M]
      nlinarith only [b,err,mul_le_mul_of_nonneg_left vel (abs_nonneg (l-L)),
        mul_le_mul_of_nonneg_right e1 (abs_nonneg (l-L))]
    have small : ‖y-x‖<δ := delta.trans_lt (by
      have b := (lt_div_iff₀ Mp).mp close
      simpa only [mul_comm] using b)
    have r := lin x (zmem L ⟨ha,hb⟩ hs) y (zmem l hl hs) small
    have term := (A x).le_of_opNorm_le (AK x (zmem L ⟨ha,hb⟩ hs)) (y-x-(l-L) • v s)
    rw [map_sub,map_smul,Real.norm_eq_abs,smul_eq_mul] at term
    have eq : F l s-F L s-(l-L)*Df s=
        (G y-G x-A x (y-x))+(A x (y-x)-(l-L)*A x (v s)) := by
      change G y-G x-(l-L)*A x (v s)=_
      ring
    rw [eq]
    apply (abs_add_le ..).trans
    have b₁ := mul_le_mul_of_nonneg_left delta (show 0≤ε/(2*M) by positivity)
    have b₂ := mul_le_mul_of_nonneg_left err K0.le
    have b₃ := mul_le_mul_of_nonneg_right ebound (abs_nonneg (l-L))
    have cancel : ε/(2*M)*(M*|l-L|)=ε*|l-L|/2 := by field_simp [Mp.ne']
    rw [cancel] at b₁
    nlinarith only [r,term,b₁,b₂,b₃]
  change |(∫ s in (0:ℝ)..1,F l s)-(∫ s in (0:ℝ)..1,F L s)-(l-L)*(∫ s in (0:ℝ)..1,Df s)|≤ε*|l-L|
  rw [←intervalIntegral.integral_sub (iF l hl) (iF L ⟨ha,hb⟩),
    ←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub ((iF l hl).sub (iF L ⟨ha,hb⟩)) (iD.const_mul _)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans ?_
  have e := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (((iF l hl).sub (iF L ⟨ha,hb⟩)).sub (iD.const_mul _)).abs
    (intervalIntegrable_const (c:=ε*|l-L|)) point
  simpa using e

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

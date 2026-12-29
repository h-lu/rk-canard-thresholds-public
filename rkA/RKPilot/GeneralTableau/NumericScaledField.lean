module
public import RKPilot.GeneralTableau.NumericFlowChord
public import RKPilot.GeneralTableau.InnerReference
import all RKPilot.GeneralTableau.InnerReference
import all RKPilot.GeneralTableau.ActualCollar

/-! Original-field derivative bounds in the inner chart. The estimates
are anisotropic: in the first row the horizontal derivative vanishes
at the origin. This is essential for bounds uniform in r, without
requiring h/r to be small. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Metric Physical CoupledTransport.SelectedWing
open scoped ContDiff
noncomputable section

def innerRead (w : Wing) (r : ℝ) : Plane →L[ℝ] Plane :=
  ((outward w/r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((1/r^2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

def physicalChart (w : Wing) (r : ℝ) : Plane →L[ℝ] Plane :=
  ((outward w*r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r^2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

def stateChart (w : Wing) (r : ℝ) : Plane →L[ℝ] (Plane × Plane) :=
  (physicalChart w r).prod 0

def rateRead (w : Wing) (r : ℝ) : Plane →L[ℝ] Plane :=
  ((1/r^2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((outward w/r) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem innerRead_apply (w : Wing) (r : ℝ) (p : Plane) :
    innerRead w r p = (outward w*p.1/r,p.2/r^2) := by
  ext <;> simp [innerRead] <;> ring

theorem physicalChart_apply (w : Wing) (r : ℝ) (p : Plane) :
    physicalChart w r p = (outward w*(r*p.1),r^2*p.2) := by
  ext <;> simp [physicalChart]; ring

theorem rateRead_apply (w : Wing) (r : ℝ) (p : Plane) :
    rateRead w r p = (p.1/r^2,outward w*p.2/r) := by
  ext <;> simp [rateRead] <;> ring

theorem stateChart_apply (w : Wing) (r : ℝ) (p : Plane) :
    stateChart w r p = (physicalChart w r p,0) := by simp [stateChart]

theorem physical_inner (w : Wing) {r : ℝ} (rp : 0 < r) (p : Plane) :
    physicalChart w r (innerRead w r p) = p := by
  rw [physicalChart_apply,innerRead_apply]
  cases w <;> ext <;> simp only [outward] <;> field_simp [rp.ne']

theorem inner_physical (w : Wing) {r : ℝ} (rp : 0 < r) (p : Plane) :
    innerRead w r (physicalChart w r p) = p := by
  rw [innerRead_apply,physicalChart_apply]
  cases w <;> ext <;> simp only [outward] <;> field_simp [rp.ne']

def scaledState (w : Wing) (r L : ℝ) (q : Plane) : Plane × Plane :=
  stateChart w r q+(0,(r^2,r^2*L))

theorem scaledState_apply (w : Wing) (r L : ℝ) (q : Plane) :
    scaledState w r L q = (physicalChart w r q,(r^2,r^2*L)) := by
  simp [scaledState,stateChart_apply]

def scaledRates {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ) (q : Plane) : Plane :=
  rateRead w r (physicalRates J (scaledState w r L q))

def scaledColumn {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (p : Plane × Plane) : Plane →L[ℝ] Plane :=
  (rateRead w r).comp ((fderiv ℝ (physicalRates J) p).comp (stateChart w r))

def scaledBox (w : Wing) (r L a : ℝ) : Set Plane :=
  {q | ‖scaledState w r L q‖ ≤ a/2}

theorem scaledState_convex (w : Wing) (r L b : ℝ) :
    Convex ℝ {q : Plane | ‖scaledState w r L q‖ ≤ b} := by
  intro x hx y hy c e hc he total
  change ‖scaledState w r L x‖ ≤ b at hx
  change ‖scaledState w r L y‖ ≤ b at hy
  change ‖scaledState w r L (c • x+e • y)‖ ≤ b
  have eq : scaledState w r L (c • x+e • y) =
      c • scaledState w r L x+e • scaledState w r L y := by
    simp only [scaledState,map_add,map_smul,smul_add]
    rw [show c • stateChart w r x+c • ((0,(r^2,r^2*L)):Plane × Plane)+
        (e • stateChart w r y+e • ((0,(r^2,r^2*L)):Plane × Plane)) =
        c • stateChart w r x+e • stateChart w r y+
          (c+e) • ((0,(r^2,r^2*L)):Plane × Plane) by rw [add_smul]; abel,total,one_smul]
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg he]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy he)).trans_eq
    (by rw [← add_mul,total,one_mul])

theorem scaledBox_convex (w : Wing) (r L a : ℝ) : Convex ℝ (scaledBox w r L a) :=
  scaledState_convex w r L (a/2)

theorem stateChart_norm (w : Wing) {r : ℝ} (rp : 0 < r) (r1 : r ≤ 1) :
    ‖stateChart w r‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ rp.le
  intro p
  rw [stateChart_apply,norm_prod_le_iff,physicalChart_apply,norm_prod_le_iff]
  refine ⟨⟨?_,?_⟩,by simp; positivity⟩
  · change |outward w*(r*p.1)| ≤ r*‖p‖
    rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_mul,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) rp.le
  · change |r^2*p.2| ≤ r*‖p‖
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have b := mul_le_mul_of_nonneg_right r1 (mul_nonneg rp.le (norm_nonneg p))
    exact (mul_le_mul_of_nonneg_left (norm_snd_le p) (sq_nonneg r)).trans (by nlinarith only [b])

theorem rateRead_norm (w : Wing) {r : ℝ} (rp : 0 < r) (r1 : r ≤ 1) :
    ‖rateRead w r‖ ≤ 1/r^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [rateRead_apply,norm_prod_le_iff]
  refine ⟨?_,?_⟩
  · change |p.1/r^2| ≤ 1/r^2*‖p‖
    rw [abs_div,abs_of_nonneg (sq_nonneg r),div_eq_mul_inv,one_div,mul_comm _ (r^2)⁻¹]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) (by positivity)
  · change |outward w*p.2/r| ≤ 1/r^2*‖p‖
    rw [abs_div,abs_of_pos rp,abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul]
    apply (div_le_iff₀ rp).mpr
    have b : 1 ≤ 1/r := (le_div_iff₀ rp).mpr (by simpa using r1)
    have c := mul_le_mul_of_nonneg_right b (norm_nonneg p)
    have eq : 1/r^2*‖p‖*r = (1/r)*‖p‖ := by field_simp [rp.ne']
    rw [eq]
    exact (norm_snd_le p).trans (by simpa using c)

theorem scaledState_diff (w : Wing) {r L : ℝ} (rp : 0 < r) (r1 : r ≤ 1) (p q : Plane) :
    ‖scaledState w r L p-scaledState w r L q‖ ≤ r*‖p-q‖ := by
  rw [scaledState,scaledState,add_sub_add_right_eq_sub,← map_sub]
  exact (stateChart w r).le_of_opNorm_le (stateChart_norm w rp r1) _

theorem scaledColumn_origin {ρ : Radii} {J : Data ρ} (w : Wing) {r K : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (K0 : 0 ≤ K)
    (db : ‖fderiv ℝ (physicalRates J) 0‖ ≤ K)
    (origin : (fderiv ℝ (physicalRates J) 0 ((1,0),0)).1 = 0) :
    ‖scaledColumn J w r 0‖ ≤ K := by
  let D := fderiv ℝ (physicalRates J) 0
  apply ContinuousLinearMap.opNorm_le_bound _ K0
  intro u
  change ‖rateRead w r (D (stateChart w r u))‖ ≤ K*‖u‖
  rw [rateRead_apply,norm_prod_le_iff]
  refine ⟨?_,?_⟩
  · have eq : stateChart w r u =
        (outward w*(r*u.1)) • (((1,0),0):Plane × Plane)+(r^2*u.2) • (((0,1),0):Plane × Plane) := by
      rw [stateChart_apply,physicalChart_apply]
      ext <;> simp
    rw [eq,map_add,map_smul,map_smul]
    change |((outward w*(r*u.1))*(D ((1,0),0)).1+(r^2*u.2)*(D ((0,1),0)).1)/r^2| ≤ _
    rw [show (D ((1,0),0)).1 = 0 from origin,mul_zero,zero_add,
      show (r^2*u.2)*(D ((0,1),0)).1/r^2 = u.2*(D ((0,1),0)).1 by field_simp [rp.ne']]
    rw [abs_mul]
    have c := (norm_fst_le (D (((0,1),0):Plane × Plane))).trans
      (D.le_of_opNorm_le db _)
    have one : ‖(((0,1),0):Plane × Plane)‖ = 1 := by norm_num [Prod.norm_def]
    rw [one,mul_one] at c
    exact (mul_le_mul (norm_snd_le u) c (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  · change |outward w*(D (stateChart w r u)).2/r| ≤ _
    rw [abs_div,abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_of_pos rp]
    apply (div_le_iff₀ rp).mpr
    exact ((norm_snd_le _).trans ((D.le_of_opNorm_le db _).trans
      (mul_le_mul_of_nonneg_left ((stateChart w r).le_of_opNorm_le (stateChart_norm w rp r1) u) K0))).trans_eq (by ring)

theorem scaledColumn_diff {ρ : Radii} {J : Data ρ} (w : Wing) {r D : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (D0 : 0 ≤ D)
    {p q : Plane × Plane}
    (lip : ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖) :
    ‖scaledColumn J w r p-scaledColumn J w r q‖ ≤ D*‖p-q‖/r := by
  have e : scaledColumn J w r p-scaledColumn J w r q =
      (rateRead w r).comp ((fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q).comp (stateChart w r)) := by
    ext <;> simp [scaledColumn]
  rw [e]
  calc
    _ ≤ ‖rateRead w r‖*(‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖*‖stateChart w r‖) :=
      (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))
    _ ≤ (1/r^2)*(D*‖p-q‖*r) := mul_le_mul (rateRead_norm w rp r1)
      (mul_le_mul lip (stateChart_norm w rp r1) (norm_nonneg _) (mul_nonneg D0 (norm_nonneg _)))
      (by positivity) (by positivity)
    _ = _ := by field_simp [rp.ne']

/-- The actual scaled field has a Lipschitz derivative with a uniform
constant (the two input factors of r pay for the output factor r⁻²).
Its derivative itself grows at most linearly with physical-state size
divided by r, using the normalized horizontal jet at the origin. -/
structure ScaledFieldJets {ρ : Radii} (J : Data ρ) (w : Wing) (r L a K D : ℝ) : Prop where
  derivative : ∀ q ∈ scaledBox w r L a,
    HasFDerivAt (scaledRates J w r L) (scaledColumn J w r (scaledState w r L q)) q
  bound : ∀ q ∈ scaledBox w r L a,
    ‖scaledColumn J w r (scaledState w r L q)‖ ≤ K+D*‖scaledState w r L q‖/r
  lip : ∀ p ∈ scaledBox w r L a, ∀ q ∈ scaledBox w r L a,
    ‖scaledColumn J w r (scaledState w r L p)-scaledColumn J w r (scaledState w r L q)‖ ≤ D*‖p-q‖
  taylor : ∀ p ∈ scaledBox w r L a, ∀ q ∈ scaledBox w r L a,
    ‖scaledRates J w r L q-scaledRates J w r L p-scaledColumn J w r (scaledState w r L p) (q-p)‖ ≤ D*‖q-p‖^2

theorem actual_scaled_field_jets {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {r L a K D : ℝ} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (hj : J ∈ G)
    (rp : 0 < r) (r1 : r ≤ 1) (ap : 0 < a) (K0 : 0 ≤ K) (D0 : 0 ≤ D)
    (reg : ∀ p : Plane × Plane, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ∀ p : Plane × Plane, ‖p‖ < a → ‖fderiv ℝ (physicalRates J) p‖ ≤ K)
    (lip : ∀ p q : Plane × Plane, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
        ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (w : Wing) : ScaledFieldJets J w r L a K D := by
  have initial := scaledColumn_origin (J := J) w rp r1 K0 (db 0 (by simpa using ap))
    (InnerReference.horizontal_jet hΩ hn hj ((reg 0 (by simpa using ap.le)).differentiableAt (by simp)))
  have cap {q : Plane} (hq : q ∈ scaledBox w r L a) : ‖scaledState w r L q‖ ≤ 3*a/4 := by
    change ‖scaledState w r L q‖ ≤ a/2 at hq; linarith
  have ders (q : Plane) (hq : q ∈ scaledBox w r L a) :
      HasFDerivAt (scaledRates J w r L) (scaledColumn J w r (scaledState w r L q)) q := by
    have dc : HasFDerivAt (scaledState w r L) (stateChart w r) q :=
      (stateChart w r).hasFDerivAt.add_const _
    exact (rateRead w r).hasFDerivAt.comp q
      (((reg _ ((cap hq).trans (by linarith))).differentiableAt (by simp)).hasFDerivAt.comp q dc)
  have lips (p : Plane) (hp : p ∈ scaledBox w r L a) (q : Plane) (hq : q ∈ scaledBox w r L a) :
      ‖scaledColumn J w r (scaledState w r L p)-scaledColumn J w r (scaledState w r L q)‖ ≤ D*‖p-q‖ := by
    have e := scaledColumn_diff w rp r1 D0 (lip _ _ (cap hp) (cap hq))
    refine e.trans ?_
    apply (div_le_iff₀ rp).mpr
    exact (mul_le_mul_of_nonneg_left (scaledState_diff w rp r1 p q) D0).trans_eq (by ring)
  refine ⟨ders,?_,lips,?_⟩
  · intro q hq
    have e := scaledColumn_diff w rp r1 D0 (lip _ 0 (cap hq) (by simpa using (show 0 ≤ 3*a/4 by positivity)))
    rw [sub_zero] at e
    exact (norm_le_norm_sub_add (scaledColumn J w r (scaledState w r L q)) (scaledColumn J w r 0)).trans (by linarith only [e,initial])
  · intro p hp q hq
    exact vector_quadratic_remainder (scaledBox_convex w r L a) D0
      (fun z hz => (ders z hz).hasFDerivWithinAt)
      (fun z hz u hu => lips u hu z hz) hp hq

set_option maxHeartbeats 800000 in
theorem scaled_lip_on_small_box {ρ : Radii} {J : Data ρ} {w : Wing} {r L a K D P : ℝ}
    (rp : 0 < r) (D0 : 0 ≤ D) (_P0 : 0 ≤ P)
    (j : ScaledFieldJets J w r L a K D)
    {p q : Plane} (hp : p ∈ scaledBox w r L a) (hq : q ∈ scaledBox w r L a)
    (ps : ‖scaledState w r L p‖ ≤ r*P) (qs : ‖scaledState w r L q‖ ≤ r*P) :
    ‖scaledRates J w r L q-scaledRates J w r L p‖ ≤ (K+D*P)*‖q-p‖ := by
  let I := segment ℝ p q
  have inBox : I ⊆ scaledBox w r L a := (scaledBox_convex w r L a).segment_subset hp hq
  have normSmall (z : Plane) (hz : z ∈ I) : ‖scaledState w r L z‖ ≤ r*P :=
    (scaledState_convex w r L (r*P)).segment_subset
      (show p ∈ {u : Plane | ‖scaledState w r L u‖ ≤ r*P} from ps)
      (show q ∈ {u : Plane | ‖scaledState w r L u‖ ≤ r*P} from qs) hz
  apply (show Convex ℝ I from convex_segment ..).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (j.derivative z (inBox hz)).hasFDerivWithinAt) _ (left_mem_segment ..) (right_mem_segment ..)
  intro z hz
  refine (j.bound z (inBox hz)).trans ?_
  have e := (div_le_iff₀ rp).mpr (show D*‖scaledState w r L z‖ ≤ D*P*r by
    exact (mul_le_mul_of_nonneg_left (normSmall z hz) D0).trans_eq (by ring))
  linarith only [e]

end
end RKPilot.SmallStep.CompactFold.NumericRoot

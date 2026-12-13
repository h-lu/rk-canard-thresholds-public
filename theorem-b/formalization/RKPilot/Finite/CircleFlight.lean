module
public import RKPilot.Finite.CircleFieldDiff

/-! Existence and confinement for the scaled completed flow from every source in the map tube. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

variable {w : Wing} {η p q k x z v : ℝ} {X Y : Plane}

def velocity (w : Wing) (η p : ℝ) (X : Plane) : Plane :=
  (η*base w X.1 X.2,vertical w η p X.1 X.2)

theorem velocity_lip (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (_hx : X.2 ∈ tube) (hy : Y.2 ∈ tube) :
    ‖velocity w η p X - velocity w η p Y‖ ≤ 20*‖X-Y‖ := by
  have a : |X.1-Y.1| ≤ ‖X-Y‖ := le_max_left ..
  have b : |X.2-Y.2| ≤ ‖X-Y‖ := le_max_right ..
  have s := slow_pos he
  have v := vertical_diff w he hp X.1 Y.1 hy
  have d := damp_bound w he hp X.1
  have e : vertical w η p X.1 X.2 - vertical w η p X.1 Y.2 =
      -damping w η p X.1*(X.2-Y.2) := by unfold vertical; ring
  rw [Prod.norm_def,max_le_iff]
  simp only [velocity,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  constructor
  · rw [← mul_sub,abs_mul,abs_of_pos s]
    exact (mul_le_mul he.2 (base_diff w X.1 Y.1 X.2 hy) (abs_nonneg _) (by norm_num)).trans
      (by linarith [norm_nonneg (X-Y)])
  · refine (abs_sub_le _ (vertical w η p X.1 Y.2) _).trans ?_
    rw [e,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ damping w η p X.1 by linarith [d.1])]
    exact (add_le_add (mul_le_mul d.2 b (abs_nonneg _) (by norm_num)) v).trans
      (by linarith [norm_nonneg (X-Y)])

theorem velocity_bound (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : X.2 ∈ tube) : ‖velocity w η p X‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  change ‖η*base w X.1 X.2‖ ≤ 1 ∧ ‖vertical w η p X.1 X.2‖ ≤ 1
  simp only [Real.norm_eq_abs]
  rw [abs_mul,abs_of_pos (slow_pos he),abs_of_pos (base_pos w X.1 (tube_band hx))]
  exact ⟨(mul_le_mul he.2 (base_mem w X.1 (tube_band hx)).2
    (base_pos w X.1 (tube_band hx)).le (by norm_num)).trans (by norm_num),
    (height_speed w he hp _ hx).trans (by norm_num)⟩

private def cap := clip (show (5/100:ℝ) ≤ 545/1000 by norm_num)
private theorem cap_mem (z : ℝ) : cap z ∈ tube := clip_mem _ _
private theorem cap_id (hz : z ∈ tube) : cap z = z := clip_id _ hz

private def limited (w : Wing) (η p : ℝ) (X : Plane) := velocity w η p (X.1,cap X.2)

private theorem limited_lip (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    LipschitzWith 20 (limited w η p) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [limited,dist_eq_norm,NNReal.coe_ofNat]
  refine (velocity_lip w he hp (X := (X.1,cap X.2)) (Y := (Y.1,cap Y.2))
    (cap_mem _) (cap_mem _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have e := (clip_lipschitz (show (5/100:ℝ) ≤ 545/1000 by norm_num)).dist_le_mul X.2 Y.2
  simp only [dist_eq_norm,NNReal.coe_one,one_mul] at e
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max le_rfl e

theorem vertical_faces (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ)
    {l r : ℝ} (hl : l ≤ 6/100) (hr : 54/100 ≤ r) :
    0 < vertical w η p x l ∧ vertical w η p x r < 0 := by
  have e := turn_faces w he hp x
  have d : 0 ≤ damping w η p x := by linarith [(damp_bound w he hp x).1]
  have a := (div_pos_iff_of_pos_right (mul_pos (slow_pos he)
    (base_pos w x (show 6/100 ∈ band by constructor <;> norm_num)))).mp e.1
  have b := (div_lt_iff₀ (mul_pos (slow_pos he)
    (base_pos w x (show 54/100 ∈ band by constructor <;> norm_num)))).mp e.2
  rw [zero_mul] at b
  unfold vertical at a b ⊢
  exact ⟨a.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hl d) _),
    lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_left hr d) _) b⟩

theorem flight_x {F : Plane → Plane} {γ : ℝ → Plane} (h : flight F k γ)
    {t : ℝ} (ht : t ∈ Icc 0 k) :
    HasDerivWithinAt (fun u => (γ u).1) (F (γ t)).1 (Icc 0 k) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)

theorem flight_z {F : Plane → Plane} {γ : ℝ → Plane} (h : flight F k γ)
    {t : ℝ} (ht : t ∈ Icc 0 k) :
    HasDerivWithinAt (fun u => (γ u).2) (F (γ t)).2 (Icc 0 k) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)

structure Journey (w : Wing) (η p k : ℝ) (X : Plane) (γ : ℝ → Plane) : Prop where
  law : flight (velocity w η p) k γ
  start : γ 0 = X
  stays : ∀ t ∈ Icc 0 k, (γ t).2 ∈ tube

theorem journey_exists (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hk : k ∈ stepRange)
    (hx : X.2 ∈ tube) : ∃ γ, Journey w η p k X γ := by
  let start : Icc (0:ℝ) k := ⟨0,left_mem_Icc.mpr hk.1.le⟩
  have pic : IsPicardLindelof (fun _ => limited w η p) start X 3 0 1 20 := {
    lipschitzOnWith _ _ := (limited_lip w he hp).lipschitzOnWith
    continuousOn _ _ := continuousOn_const
    norm_le _ _ z _ := by
      rw [NNReal.coe_one]
      exact velocity_bound w he hp (X := (z.1,cap z.2)) (cap_mem _)
    mul_max_le := by
      change ((1:ℝ≥0):ℝ)*max (k-0) ((0:ℝ)-0) ≤ ((3:ℝ≥0):ℝ) - ((0:ℝ≥0):ℝ)
      norm_num [max_le_iff]; linarith [hk.2]
  }
  obtain ⟨γ,h₀,hg⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hs : γ 0 = X := h₀
  have s : Solves 0 k (fun t z => vertical w η p (γ t).1 (cap z)) (fun t => (γ t).2) :=
    fun _ ht => flight_z (F := limited w η p) ⟨hk.1.le,hg⟩ ht
  have m : ∀ t ∈ Icc 0 k, (γ t).2 ∈ tube := by
    apply s.trap (l := 5/100) (r := 545/1000) (by simpa only [hs] using hx)
    intro t _
    rw [cap_id (show 5/100 ∈ tube by constructor <;> norm_num),
      cap_id (show 545/1000 ∈ tube by constructor <;> norm_num)]
    exact vertical_faces w he hp _ (by norm_num) (by norm_num)
  refine ⟨γ,⟨hk.1.le,fun t ht => ?_⟩,hs,m⟩
  simpa only [limited,cap_id (m t ht),Prod.mk.eta] using hg t ht

def path (w : Wing) (η p k : ℝ) (X : Plane) :=
  Classical.epsilon (Journey w η p k X)
def arrive (w : Wing) (η p k : ℝ) (X : Plane) := path w η p k X k

theorem journey (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hk : k ∈ stepRange)
    (hx : X.2 ∈ tube) : Journey w η p k X (path w η p k X) :=
  Classical.epsilon_spec (journey_exists w he hp hk hx)

end Circle

end
end RKPilot.Physical.Finite

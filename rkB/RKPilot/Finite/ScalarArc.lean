module
public import RKPilot.StatementB
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Scalar spatial equations on closed arcs. The extension used for Picard iteration is discarded once the two barriers have been proved. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {a b c d l r : ℝ} {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

def Solves (a b : ℝ) (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, HasDerivWithinAt f (F x (f x)) (Icc a b) x

theorem Solves.cont (h : Solves a b F f) : ContinuousOn f (Icc a b) :=
  HasDerivWithinAt.continuousOn h

theorem Solves.restrict (h : Solves a b F f) (ha : a ≤ c) (hb : d ≤ b) :
    Solves c d F f :=
  fun x hx => (h x (Icc_subset_Icc ha hb hx)).mono (Icc_subset_Icc ha hb)

theorem Solves.right (h : Solves a b F f) (x : ℝ) (hx : x ∈ Ico a b) :
    HasDerivWithinAt f (F x (f x)) (Ici x) x := by
  apply (h x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
  exact mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)

theorem Solves.upper (h : Solves a b F f) {g' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (ha : f a ≤ g a)
    (face : ∀ x ∈ Ico a b, f x = g x → F x (f x) < g' x) :
    ∀ x ∈ Icc a b, f x ≤ g x := by
  have hsub : Solves a b (fun x _ => F x (f x) - g' x) (fun x => f x - g x) :=
    fun x hx => (h x hx).sub (hg x hx)
  have u := image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => 0)
    hsub.cont hsub.right (sub_nonpos.mpr ha) (fun x => hasDerivAt_const x (0 : ℝ))
    (fun x hx eq => sub_neg.mpr (face x hx (sub_eq_zero.mp eq)))
  exact fun _ hx => sub_nonpos.mp (u hx)

theorem Solves.lower (h : Solves a b F f) {g' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (ha : g a ≤ f a)
    (face : ∀ x ∈ Ico a b, f x = g x → g' x < F x (f x)) :
    ∀ x ∈ Icc a b, g x ≤ f x := by
  have sol : Solves a b (fun x _ => g' x) g := hg
  exact sol.upper h ha fun x hx eq => face x hx eq.symm

theorem Solves.trap (h : Solves a b F f) (ha : f a ∈ Icc l r)
    (face : ∀ x ∈ Ico a b, 0 < F x l ∧ F x r < 0) :
    MapsTo f (Icc a b) (Icc l r) := by
  have zero (z x : ℝ) (_ : x ∈ Icc a b) := (hasDerivAt_const x z).hasDerivWithinAt (s := Icc a b)
  exact fun x hx =>
    ⟨h.lower (zero l) ha.1 (fun t ht e => e.symm ▸ (face t ht).1) x hx,
     h.upper (zero r) ha.2 (fun t ht e => e.symm ▸ (face t ht).2) x hx⟩

/-- At the right end a nonnegative gap cannot close with strictly positive derivative. -/
theorem strict_end {v : ℝ} (hab : a < b) (h : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hd : HasDerivWithinAt f v (Icc a b) b) (hv : f b = 0 → 0 < v) : 0 < f b := by
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  refine lt_of_le_of_ne (h b hb) fun eq => ?_
  have hmin : IsMinOn f (Icc a b) b := fun x hx => eq.symm.le.trans (h x hx)
  have left : a-b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc ..).segment_subset hb (left_mem_Icc.mpr hab.le))
  have hh := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt left
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr hab) (hv eq.symm)).not_ge hh

/-- A periodic subsolution has no positive excess if the vector field
points strictly down at every positive excess. -/
theorem periodic_max (hab : a < b) (h : Solves a b F f) (per : f a = f b)
    (neg : ∀ x ∈ Icc a b, c < f x → F x (f x) < 0) :
    ∀ x ∈ Icc a b, f x ≤ c := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) h.cont
  have ext : ∃ t ∈ Icc a b, a < t ∧ IsMaxOn f (Icc a b) t := by
    rcases hx.1.eq_or_lt with he | he
    · subst x
      exact ⟨b, right_mem_Icc.mpr hab.le, hab, fun z hz => (hmax hz).trans per.le⟩
    · exact ⟨x,hx,he,hmax⟩
  obtain ⟨t,ht,hat,top⟩ := ext
  intro z hz
  apply (show f z ≤ f t from top hz).trans
  refine le_of_not_gt fun he => ?_
  have left : a-t ∈ posTangentConeAt (Icc a b) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc ..).segment_subset ht (left_mem_Icc.mpr hab.le))
  have hh := top.isLocalMaxOn.hasFDerivWithinAt_nonpos (h t ht).hasFDerivWithinAt left
  exact (mul_pos_of_neg_of_neg (sub_neg.mpr hat) (neg t ht he)).not_ge hh

def clip (h : l ≤ r) (x : ℝ) : ℝ := projIcc l r h x

theorem clip_mem (h : l ≤ r) (x : ℝ) : clip h x ∈ Icc l r := (projIcc l r h x).property

theorem clip_id (h : l ≤ r) {x : ℝ} (hx : x ∈ Icc l r) : clip h x = x := by
  simp [clip,projIcc_of_mem h hx]

@[fun_prop] theorem clip_cont (h : l ≤ r) : Continuous (clip h) :=
  continuous_subtype_val.comp continuous_projIcc

theorem clip_lipschitz (h : l ≤ r) : LipschitzWith 1 (clip h) :=
  LipschitzWith.of_dist_le_mul (fun x y => (LipschitzWith.projIcc h).dist_le_mul x y)

def clampField (F : ℝ → ℝ → ℝ) (h : l ≤ r) (x z : ℝ) := F x (clip h z)

theorem Solves.unclip {hl : l ≤ r} (h : Solves a b (clampField F hl) f)
    (hm : MapsTo f (Icc a b) (Icc l r)) : Solves a b F f := by
  intro x hx
  simpa only [clampField,clip_id hl (hm hx)] using h x hx

/-- Uniform spatial initial value problem on a compact strip. -/
theorem strip_ivp (hab : a ≤ b) (hlr : l ≤ r)
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc l r))
    {K : ℝ≥0} (hk : ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (Icc l r)) :
    ∃ u : ℝ × ℝ → ℝ, ContinuousOn u (Icc l r ×ˢ Icc a b) ∧
      ∀ z ∈ Icc l r, u (z,a) = z ∧ Solves a b (clampField F hlr) (fun x => u (z,x)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let L := C.toNNReal
  let R := (r-l).toNNReal
  let D := (L : ℝ) * (b-a) + R
  have hD : 0 ≤ D := add_nonneg (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab)) R.coe_nonneg
  let start : Icc a b := ⟨a,left_mem_Icc.mpr hab⟩
  have pic : IsPicardLindelof (clampField F hlr) start l ⟨D,hD⟩ R L K := { 
    lipschitzOnWith t ht := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      refine ((hk t ht).dist_le_mul _ (clip_mem hlr x) _ (clip_mem hlr y)).trans ?_
      exact mul_le_mul_of_nonneg_left ((clip_lipschitz hlr).dist_le_mul x y |>.trans
        (by simp)) K.coe_nonneg
    continuousOn z _ := hc.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht,clip_mem hlr z⟩
    norm_le t ht z _ := (hC (t,clip hlr z) ⟨ht,clip_mem hlr z⟩).trans (Real.le_coe_toNNReal C)
    mul_max_le := by
      change L * max (b-a) (a-a) ≤ D - R
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
      exact le_of_eq (add_sub_cancel_right _ _).symm
  }
  obtain ⟨u,hu,hcu⟩ := pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have sub : Icc l r ⊆ closedBall l R := fun z hz => by
    rw [mem_closedBall, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact (sub_le_sub_right hz.2 l).trans (Real.le_coe_toNNReal _)
  exact ⟨u,hcu.mono (prod_mono_left sub),fun z hz => hu z (sub hz)⟩

theorem periodic_strip (hab : a ≤ b) (hlr : l ≤ r)
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc l r))
    {K : ℝ≥0} (hk : ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (Icc l r))
    (inward : ∀ t ∈ Icc a b, 0 < F t l ∧ F t r < 0) :
    ∃ f, Solves a b F f ∧ MapsTo f (Icc a b) (Icc l r) ∧ f a = f b := by
  obtain ⟨u,hu,sol⟩ := strip_ivp hab hlr hc hk
  have tr (z) (hz : z ∈ Icc l r) : MapsTo (fun x => u (z,x)) (Icc a b) (Icc l r) := by
    refine (sol z hz).2.trap (by simpa only [(sol z hz).1]) ?_
    intro t ht
    simpa only [clampField,clip_id hlr (left_mem_Icc.mpr hlr),clip_id hlr (right_mem_Icc.mpr hlr)]
      using inward t (Ico_subset_Icc_self ht)
  have endc : ContinuousOn (fun z => u (z,b)) (Icc l r) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx,right_mem_Icc.mpr hab⟩
  obtain ⟨z,hz,hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo endc hlr
    (fun z hz => tr z hz (right_mem_Icc.mpr hab))
  exact ⟨_,(sol z hz).2.unclip (tr z hz),tr z hz,(sol z hz).1.trans hfix.symm⟩

end
end RKPilot.Physical.Finite

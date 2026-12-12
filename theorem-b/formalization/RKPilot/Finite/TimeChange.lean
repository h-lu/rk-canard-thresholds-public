module
public import RKPilot.Finite.Variation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Recover the original time variable and compare arbitrary positive-U flights up to their first passages. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {a b : ℝ} {f : ℝ → ℝ}

theorem time_change (hab : a < b) (cs : ContinuousOn f (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 < f t) :
    ∃ T > (0:ℝ), ∃ g : ℝ → ℝ, g 0 = a ∧ g T = b ∧ MapsTo g (Icc 0 T) (Icc a b) ∧
      (∀ t ∈ Ico 0 T, g t < b) ∧ ∀ t ∈ Icc 0 T, HasDerivAt g (f (g t)) t := by
  let h := fun x => (f (clip hab.le x))⁻¹
  have ph (x) : 0 < h x := inv_pos.mpr (pos _ (clip_mem _ _))
  have ch : Continuous h := (cs.comp_continuous (clip_cont hab.le)
    (fun _ => clip_mem _ _)).inv₀ fun x => (pos _ (clip_mem _ x)).ne'
  let time := fun x => ∫ s in a..x, h s
  have hd (x) : HasDerivAt time (h x) x := primitive_deriv ch _ _
  have ht : StrictMono time := strictMono_of_deriv_pos (fun x => (hd x).deriv.symm ▸ ph x)
  have ct : Continuous time := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have emb := (ht.isEmbedding_of_ordConnected (isPreconnected_range ct).ordConnected).isInducing
  have ta : time a = 0 := by simp [time]
  have tb : 0 < time b := ta ▸ ht hab
  let g := Function.invFun time
  have h0 : g 0 = a := ta ▸ Function.leftInverse_invFun ht.injective a
  have h1 : g (time b) = b := Function.leftInverse_invFun ht.injective b
  have eq (t : ℝ) (ht' : t ∈ Icc 0 (time b)) : ∀ᶠ u in 𝓝 t, time (g u) = u := by
    have l : time (a-1) < t := (ht (by linarith : a-1 < a)).trans_le (ta.le.trans ht'.1)
    have r : t < time (b+1) := ht'.2.trans_lt (ht (by linarith))
    filter_upwards [Icc_mem_nhds l r] with u hu
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : a-1 ≤ b+1) ct.continuousOn hu
    exact Function.invFun_eq ⟨x,hx⟩
  have gm : MapsTo g (Icc 0 (time b)) (Icc a b) := by
    intro t ht'
    have et := (eq _ ht').self_of_nhds
    exact ⟨ht.le_iff_le.mp ((ta.le.trans ht'.1).trans et.ge),
      ht.le_iff_le.mp (et.le.trans ht'.2)⟩
  refine ⟨time b,tb,g,h0,h1,gm,fun t ht' => ?_,fun t ht' => ?_⟩
  · exact ht.lt_iff_lt.mp (((eq t (Ico_subset_Icc_self ht')).self_of_nhds).trans_lt ht'.2)
  · have cg : ContinuousAt g t :=
      emb.continuousAt_iff.mpr (continuousAt_id.congr ((eq t ht').mono fun _ e => e.symm))
    have hg := HasDerivAt.of_local_left_inverse cg (hd (g t)) (ph _).ne' (eq t ht')
    simpa only [h,clip_id hab.le (gm ht'),inv_inv] using hg

/-- There is no need for a uniqueness assumption on the chosen flights.
Both images lie in a compact subset of the regular half plane. -/
theorem compare_positive_flights {F : Plane → Plane} {v q : ℝ → Plane} {T S : ℝ}
    (smooth : ∀ X : Plane, 0 < X.1 → ContDiffAt ℝ 1 F X)
    (hv : flight F T v) (hq : flight F S q)
    (pv : ∀ t ∈ Icc 0 T, 0 < (v t).1) (pq : ∀ t ∈ Icc 0 S, 0 < (q t).1)
    (init : v 0 = q 0) : EqOn v q (Icc 0 (min T S)) := by
  have cv : ContinuousOn v (Icc 0 T) := HasDerivWithinAt.continuousOn hv.2
  have cq : ContinuousOn q (Icc 0 S) := HasDerivWithinAt.continuousOn hq.2
  let K := v '' Icc 0 T ∪ q '' Icc 0 S
  have comp : IsCompact K := (isCompact_Icc.image_of_continuousOn cv).union
    (isCompact_Icc.image_of_continuousOn cq)
  have reg (X) (hx : X ∈ K) : 0 < X.1 := by
    rcases hx with ⟨t,h,rfl⟩ | ⟨t,h,rfl⟩
    · exact pv t h
    · exact pq t h
  have lip : LocallyLipschitzOn K F := by
    intro x hx
    obtain ⟨L,s,hs,hL⟩ := (smooth x (reg x hx)).exists_lipschitzOnWith
    exact ⟨L,s,mem_nhdsWithin_of_mem_nhds hs,hL⟩
  obtain ⟨C,hC⟩ := lip.exists_lipschitzOnWith_of_compact comp
  have st : Icc (0:ℝ) (min T S) ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_left ..)
  have ss : Icc (0:ℝ) (min T S) ⊆ Icc 0 S := Icc_subset_Icc_right (min_le_right ..)
  refine ODE_solution_unique_of_mem_Icc_right (v:=fun _ => F) (s:=fun _ => K) (fun _ _ => hC)
    (cv.mono st) ?_ (fun t ht => Or.inl ⟨t,st (Ico_subset_Icc_self ht),rfl⟩)
    (cq.mono ss) ?_ (fun t ht => Or.inr ⟨t,ss (Ico_subset_Icc_self ht),rfl⟩) init
  · intro t ht
    exact (hv.2 _ (st (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (fun x hx => st ⟨ht.1.trans hx.1,hx.2⟩))
  · intro t ht
    exact (hq.2 _ (ss (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (fun x hx => ss ⟨ht.1.trans hx.1,hx.2⟩))

theorem physical_flight_unique {v q : ℝ → Plane} {T S η a V W : ℝ} {w : Wing}
    (hv : flight (fun X => w.sign • field η a X) T v)
    (hq : flight (fun X => w.sign • field η a X) S q)
    (pv : ∀ t ∈ Icc 0 T, 0 < (v t).1) (pq : ∀ t ∈ Icc 0 S, 0 < (q t).1)
    (init : v 0 = q 0) (ev : v T = (u,V)) (eq : q S = (u,W))
    (bv : ∀ t ∈ Ico 0 T, 0 < w.sign*((v t).1-u))
    (bq : ∀ t ∈ Ico 0 S, 0 < w.sign*((q t).1-u)) : T = S ∧ V = W := by
  have smooth (X : Plane) (hx : 0 < X.1) :
      ContDiffAt ℝ 1 (fun Y => w.sign • field η a Y) X := by
    have hb : b + X.1 ≠ 0 := (add_pos (by norm_num [b]) hx).ne'
    unfold field response prey
    fun_prop (disch := assumption)
  have h := compare_positive_flights smooth hv hq pv pq init
  rcases lt_trichotomy T S with lt | et | gt
  · have e := h (show T ∈ Icc 0 (min T S) from ⟨hv.1,le_min le_rfl lt.le⟩)
    have bad := bq _ ⟨hv.1,lt⟩
    rw [← e,ev] at bad
    simp at bad
  · subst S
    have e := h (show T ∈ Icc 0 (min T T) from ⟨hv.1,le_min le_rfl le_rfl⟩)
    rw [ev,eq] at e
    exact ⟨rfl,(Prod.mk.inj e).2⟩
  · have e := h (show S ∈ Icc 0 (min T S) from ⟨hq.1,le_min gt.le le_rfl⟩)
    have bad := bv _ ⟨hq.1,gt⟩
    rw [e,eq] at bad
    simp at bad

end
end RKPilot.Physical.Finite

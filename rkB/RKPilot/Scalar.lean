module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! The sign information of R65 §4.3 on a single normalized step slice. -/
@[expose] public section
namespace RKPilot

open Set

def IsStepRoot (F : ℝ → ℝ) (top z : ℝ) : Prop := z ∈ Ioc 0 top ∧ F z = 0

def TwoSimple (F : ℝ → ℝ) (top : ℝ) : Prop :=
  ∃ l r : ℝ, 1/4 < l ∧ l < r ∧ r < 4 ∧ 0 < deriv F l ∧ deriv F r < 0 ∧
    ∀ z, IsStepRoot F top z ↔ z = l ∨ z = r

def OneQuadratic (F : ℝ → ℝ) (top p : ℝ) : Prop :=
  p ∈ Ioo 1 (5/2) ∧ HasDerivAt F 0 p ∧ deriv (deriv F) p < 0 ∧
    ∀ z, IsStepRoot F top z ↔ z = p

structure StepSigns (F : ℝ → ℝ) (top : ℝ) : Prop where
  four_le : 4 ≤ top
  continuous : ContinuousOn F (Icc (1/4) 4)
  differentiableCore : ∀ z ∈ Ioo 1 (5/2), DifferentiableAt ℝ F z
  slopeContinuous : ContinuousOn (deriv F) (Icc 1 (5/2))
  leftTail : ∀ z ∈ Ioc 0 (1/4), F z < 0
  rightTail : ∀ z ∈ Icc 4 top, F z < 0
  leftSlope : ∀ z ∈ Icc (1/4) 1, 0 < deriv F z
  rightSlope : ∀ z ∈ Icc (5/2) 4, deriv F z < 0
  curvature : ∀ z ∈ Ioo 1 (5/2), deriv (deriv F) z < 0

theorem StepSigns.classify {F : ℝ → ℝ} {top : ℝ} (s : StepSigns F top) :
    ∃ p ∈ Ioo (1 : ℝ) (5/2), deriv F p = 0 ∧
      (∀ x ∈ Icc (1/4) 4, x ≠ p → F x < F p) ∧
      (0 < F p → TwoSimple F top) ∧
      (F p = 0 → OneQuadratic F top p) ∧
      (F p < 0 → ∀ z, ¬ IsStepRoot F top z) := by
  have fall : StrictAntiOn (deriv F) (Icc 1 (5/2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc ..) s.slopeContinuous
      (by simpa only [interior_Icc] using s.curvature)
  obtain ⟨p, hp, hp0⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ) ≤ 5/2)
    s.slopeContinuous (show 0 ∈ Ioo (deriv F (5/2)) (deriv F 1) from
      ⟨s.rightSlope _ (by constructor <;> norm_num), s.leftSlope _ (by constructor <;> norm_num)⟩)
  have pL : (1:ℝ)/4 < p := by linarith [hp.1]
  have pR : p < 4 := by linarith [hp.2]
  have left {x : ℝ} (h : x ∈ Ioo (1/4) p) : 0 < deriv F x := by
    by_cases hx : x ≤ 1
    · exact s.leftSlope _ ⟨h.1.le, hx⟩
    · simpa [hp0] using fall ⟨(not_le.mp hx).le, (h.2.trans hp.2).le⟩ ⟨hp.1.le, hp.2.le⟩ h.2
  have right {x : ℝ} (h : x ∈ Ioo p 4) : deriv F x < 0 := by
    by_cases hx : 5/2 ≤ x
    · exact s.rightSlope _ ⟨hx, h.2.le⟩
    · simpa [hp0] using fall ⟨hp.1.le, hp.2.le⟩ ⟨(hp.1.trans h.1).le, (not_le.mp hx).le⟩ h.1
  have cl := s.continuous.mono (Icc_subset_Icc le_rfl pR.le)
  have cr := s.continuous.mono (Icc_subset_Icc pL.le le_rfl)
  have up : StrictMonoOn F (Icc (1/4) p) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) cl (by simpa only [interior_Icc] using fun x (hx : x ∈ Ioo (1/4) p) => left hx)
  have down : StrictAntiOn F (Icc p 4) :=
    strictAntiOn_of_deriv_neg (convex_Icc ..) cr (by simpa only [interior_Icc] using fun x (hx : x ∈ Ioo p 4) => right hx)
  have peak (x) (hx : x ∈ Icc (1/4) 4) (hne : x ≠ p) : F x < F p := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact up ⟨hx.1, h.le⟩ ⟨pL.le, le_rfl⟩ h
    · exact down ⟨le_rfl, pR.le⟩ ⟨h.le, hx.2⟩ h
  have loc {x} (h : IsStepRoot F top x) : x ∈ Ioo (1/4) 4 := by
    refine ⟨lt_of_not_ge ?_, lt_of_not_ge ?_⟩
    · intro hx
      exact (s.leftTail _ ⟨h.1.1, hx⟩).ne h.2
    · intro hx
      exact (s.rightTail _ ⟨hx, h.1.2⟩).ne h.2
  have root {x} (hx : x ∈ Ioo (1/4) 4) (hz : F x = 0) : IsStepRoot F top x :=
    ⟨⟨lt_trans (by norm_num) hx.1, hx.2.le.trans s.four_le⟩, hz⟩
  refine ⟨p, hp, hp0, peak, ?_, ?_, ?_⟩
  · intro pos
    obtain ⟨l, hl, hl0⟩ := intermediate_value_Ioo pL.le cl
      (show 0 ∈ Ioo (F (1/4)) (F p) from ⟨s.leftTail _ (by constructor <;> norm_num), pos⟩)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' pR.le cr
      (show 0 ∈ Ioo (F 4) (F p) from ⟨s.rightTail _ ⟨le_rfl, s.four_le⟩, pos⟩)
    refine ⟨l, r, hl.1, hl.2.trans hr.1, hr.2, left hl, right hr, fun x => ⟨?_, ?_⟩⟩
    · intro h
      have hx := loc h
      rcases le_total x p with hxp | hpx
      · exact Or.inl (up.injOn ⟨hx.1.le, hxp⟩ ⟨hl.1.le, hl.2.le⟩ (h.2.trans hl0.symm))
      · exact Or.inr (down.injOn ⟨hpx, hx.2.le⟩ ⟨hr.1.le, hr.2.le⟩ (h.2.trans hr0.symm))
    · rintro (rfl | rfl)
      · exact root ⟨hl.1, hl.2.trans pR⟩ hl0
      · exact root ⟨pL.trans hr.1, hr.2⟩ hr0
  · intro zero
    refine ⟨hp, hp0 ▸ (s.differentiableCore _ hp).hasDerivAt, s.curvature _ hp, fun x => ⟨?_, ?_⟩⟩
    · intro h
      by_contra ne
      exact (peak x ⟨(loc h).1.le, (loc h).2.le⟩ ne).ne (h.2.trans zero.symm)
    · rintro rfl
      exact root ⟨pL, pR⟩ zero
  · intro neg x h
    by_cases eq : x = p
    · exact neg.ne (eq ▸ h.2)
    · exact ((peak x ⟨(loc h).1.le, (loc h).2.le⟩ eq).trans neg).ne h.2

/-- Apply to the height of the unique core maximum as the chain level varies. -/
theorem chain_threshold {height : ℝ → ℝ}
    (continuous : ContinuousOn height (Icc (1/2) (3/2)))
    (decreasing : StrictAntiOn height (Icc (1/2) (3/2)))
    (lo : 0 < height (1/2)) (hi : height (3/2) < 0) :
    ∃ g ∈ Ioo (1/2 : ℝ) (3/2), height g = 0 ∧
      ∀ d ∈ Icc (1/2) (3/2), (0 < height d ↔ d < g) ∧
        (height d = 0 ↔ d = g) ∧ (height d < 0 ↔ g < d) := by
  obtain ⟨g, hg, eq⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ)/2 ≤ 3/2)
    continuous (show 0 ∈ Ioo (height (3/2)) (height (1/2)) from ⟨hi, lo⟩)
  refine ⟨g, hg, eq, fun d hd => ?_⟩
  rw [← eq]
  exact ⟨decreasing.lt_iff_gt ⟨hg.1.le, hg.2.le⟩ hd, (decreasing.eq_iff_eq hd ⟨hg.1.le, hg.2.le⟩).trans eq_comm,
    decreasing.lt_iff_gt hd ⟨hg.1.le, hg.2.le⟩⟩

/-- Joint continuity is only needed on the compact core. Strict decrease in
the chain variable is needed there at fixed z. The maximizing z can move. -/
theorem family_classification {F : ℝ → ℝ → ℝ} {top : ℝ}
    (slices : ∀ d ∈ Icc (1/2) (3/2), StepSigns (F d) top)
    (joint : Continuous (fun p : Icc (1/2:ℝ) (3/2) × Icc (1:ℝ) (5/2) => F p.1 p.2))
    (decrease : ∀ z ∈ Icc 1 (5/2), StrictAntiOn (fun d => F d z) (Icc (1/2) (3/2)))
    (lo : ∃ z ∈ Icc 1 (5/2), 0 < F (1/2) z)
    (hi : ∀ z ∈ Icc 1 (5/2), F (3/2) z < 0) :
    ∃! g, g ∈ Ioo (1/2 : ℝ) (3/2) ∧
      (∃ p, OneQuadratic (F g) top p) ∧
      ∀ d ∈ Icc (1/2) (3/2), (d < g → TwoSimple (F d) top) ∧
        (g < d → ∀ z, ¬IsStepRoot (F d) top z) := by
  let core := Icc (1:ℝ) (5/2)
  let chain := Icc (1/2:ℝ) (3/2)
  let H := fun d : ℝ => sSup (F d '' core)
  have peak (d) (hd : d ∈ chain) : ∃ p ∈ core,
      F d p = H d ∧ (∀ z ∈ core, F d z ≤ H d) ∧
      (0 < H d → TwoSimple (F d) top) ∧ (H d = 0 → OneQuadratic (F d) top p) ∧
      (H d < 0 → ∀ z, ¬IsStepRoot (F d) top z) := by
    obtain ⟨p,hp,_,hmax,hpos,hzero,hneg⟩ := (slices d hd).classify
    have hp' : p ∈ core := ⟨hp.1.le,hp.2.le⟩
    have maxp (z) (hz : z ∈ core) : F d z ≤ F d p := by
      by_cases eq : z = p
      · simp [eq]
      · exact (hmax z ⟨by linarith [hz.1], by linarith [hz.2]⟩ eq).le
    have greatest : IsGreatest (F d '' core) (F d p) :=
      ⟨⟨p,hp',rfl⟩, fun _ ⟨z,hz,eq⟩ => eq ▸ maxp z hz⟩
    have eq : H d = F d p := greatest.csSup_eq
    exact ⟨p,hp',eq.symm,eq ▸ maxp,eq ▸ hpos,eq ▸ hzero,eq ▸ hneg⟩
  have cont : ContinuousOn H chain := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun d : chain => sSup (F d '' core))
    have heq (d : chain) : (fun z : core => F d z) '' univ = F d '' core := by
      ext x
      exact ⟨fun ⟨z,_,hz⟩ => ⟨z,z.2,hz⟩, fun ⟨z,hz,eq⟩ => ⟨⟨z,hz⟩,trivial,eq⟩⟩
    have hc := isCompact_univ.continuous_sSup (f := fun (d : chain) (z : core) => F d z) joint
    simpa only [heq] using hc
  have dec : StrictAntiOn H chain := by
    intro d hd d' hd' hlt
    obtain ⟨z,hz,eq,_⟩ := peak d' hd'
    obtain ⟨_,_,_,bounds,_⟩ := peak d hd
    exact eq ▸ lt_of_lt_of_le (decrease z hz hd hd' hlt) (bounds z hz)
  obtain ⟨z,hz,lpos⟩ := lo
  obtain ⟨_,_,_,bounds,_⟩ := peak (1/2) (by constructor <;> norm_num)
  obtain ⟨z',hz',eq',_⟩ := peak (3/2) (by constructor <;> norm_num)
  obtain ⟨g,hg,hg0,sign⟩ := chain_threshold cont dec (lpos.trans_le (bounds z hz)) (eq' ▸ hi z' hz')
  have hg' : g ∈ chain := ⟨hg.1.le,hg.2.le⟩
  obtain ⟨p,_,_,_,_,hquad,_⟩ := peak g hg'
  refine ⟨g, ⟨hg,⟨p,hquad hg0⟩, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨_,_,_,_,hpos,_,hneg⟩ := peak d hd
    exact ⟨fun lt => hpos ((sign d hd).1.mpr lt), fun gt => hneg ((sign d hd).2.2.mpr gt)⟩
  · rintro d ⟨hd,⟨z',hz'⟩,_⟩
    have hr := (hz'.2.2.2 z').mpr rfl
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · obtain ⟨_,_,_,_,hpos,_,_⟩ := peak d ⟨hd.1.le,hd.2.le⟩
      obtain ⟨l,r,_,hlr,_,_,_,equalities⟩ := hpos ((sign d ⟨hd.1.le,hd.2.le⟩).1.mpr lt)
      have el := (hz'.2.2.2 l).mp ((equalities l).mpr (Or.inl rfl))
      have er := (hz'.2.2.2 r).mp ((equalities r).mpr (Or.inr rfl))
      exact hlr.ne (el.trans er.symm)
    · obtain ⟨_,_,_,_,_,_,hneg⟩ := peak d ⟨hd.1.le,hd.2.le⟩
      exact hneg ((sign d ⟨hd.1.le,hd.2.le⟩).2.2.mpr gt) z' hr

end RKPilot

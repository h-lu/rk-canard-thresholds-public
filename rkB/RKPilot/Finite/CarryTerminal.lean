module
public import RKPilot.Finite.CarryWeight

/-! A weighted comparison on actual chains with no positive lower bound for the step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Circle
variable {r : Setup} {n : ℕ}

theorem link {s : RK.Zone w T η k} (he : η ∈ slowBox) (hk : k ∈ stepRange)
    (t : s.Safe) (hd : 0 ≤ s.Dnext) : Link η k s.D s.Dnext :=
  ⟨he,hk,t.loc,hd,s.Fi,⟨s.Fi_pos t.high',t.speed.2⟩,t.near_speed,tip_speed t,rfl⟩

theorem reach_link (h : r.Reach p n D z) (e : 0 ≤ r.travel p D z) :
    Link r.η r.k D (r.travel p D z) :=
  link (s := r.source h.param (Setup.wide h.loc) h.high) r.slow r.step h.track e

abbrev extended := Icc (-(1/10^5):ℝ) tip
abbrev central := Icc (0:ℝ) tip
abbrev collar := Icc (tip-3/10^6) tip

theorem central_sub : central ⊆ arc := Icc_subset_Icc_right (by norm_num [tip])
theorem collar_sub : collar ⊆ central := Icc_subset_Icc_left (by norm_num [tip])

/-- One step from the approximation at the same attack. Both endpoints are
read at the actual projected abscissae, which can differ. -/
theorem vertical (h : r.Reach p n D z) (i : D ∈ central) {g : ℝ → ℝ}
    (hg : g D ∈ inside)
    (lip : ∀ x ∈ extended, ∀ y ∈ extended, |g x-g y| ≤ 5*|x-y|) :
    |r.rise p D z-g (r.travel p D z)| ≤
      normal r.η r.k D * |z-g D| + |r.rise p D (g D)-g (r.travel p D (g D))| := by
  have e := Setup.wide h.loc
  let s := r.source h.param e hg
  let t := r.source h.param e h.high
  have a : s.Close := h.loc.2
  obtain ⟨b,m,hm,q⟩ := a.vert_factor (t := t) rfl rfl
  have v : |r.rise p D z-r.rise p D (g D)| ≤
      (1+r.k*(4*r.η-11/10*D))*|z-g D| := by
    rw [← r.source_next h.param e h.high,← r.source_next h.param e hg]
    change |t.Znext-s.Znext| ≤ _
    rw [q,abs_mul,abs_of_nonneg (show 0 ≤ m by linarith only [hm.1,r.step.2])]
    exact mul_le_mul_of_nonneg_right hm.2 (abs_nonneg _)
  have pz {x : ℝ} (hx : x ∈ inside) : r.travel p D x ∈ extended := by
    have j := r.raw_progress h.param e hx
    exact ⟨by linarith only [i.1,j.2.2],j.2.1.le.trans i.2⟩
  have l := lip _ (pz h.high) _ (pz hg)
  have j : r.travel p D z-r.travel p D (g D) = -(r.η*r.k)*(t.Fi-s.Fi) := by
    change D-r.η*r.k*t.Fi-(D-r.η*r.k*s.Fi) = _
    ring
  rw [j,abs_mul,abs_neg,abs_of_pos (mul_pos r.epos r.kpos)] at l
  have u : |t.Fi-s.Fi| ≤ 76/100*|z-g D| := b
  have f : 5 ≤ roof D := by unfold roof; linarith only [sq_nonneg D]
  have y := mul_le_mul_of_nonneg_left f (mul_nonneg (mul_pos r.epos r.kpos).le (abs_nonneg (z-g D)))
  unfold normal
  linarith only [v,l,y,mul_le_mul_of_nonneg_left u (mul_pos r.epos r.kpos).le,
    abs_sub_le (r.rise p D z) (r.rise p D (g D)) (g (r.travel p D z)),
    abs_sub_le (r.rise p D (g D)) (g (r.travel p D (g D))) (g (r.travel p D z)),
    abs_sub_comm (g (r.travel p D (g D))) (g (r.travel p D z))]

structure Comparison (r : Setup) (p : ℝ) (g : ℝ → ℝ) (b : ℝ) : Prop where
  valid : p ∈ pBox
  eps : 0 ≤ b
  maps : MapsTo g central inside
  slope : ∀ x ∈ extended, ∀ y ∈ extended, |g x-g y| ≤ 5*|x-y|
  entry : ∀ x ∈ collar, |r.sheet p x - g x| ≤ 10^240*b
  local_error : ∀ x ∈ central,
    |r.rise p x (g x)-g (r.travel p x (g x))| ≤ 40*r.η*r.k*sharp r.η x*b

namespace Comparison
variable {g : ℝ → ℝ} {b : ℝ} (a : Comparison r p g b)
include a

theorem estimate (h : r.Reach p n D z) (i : D ≤ tip) :
    |z-g D| ≤ sharp r.η D*b := by
  induction n generalizing D z with
  | zero =>
    cases h with
    | seed _ _ q => unfold tip at i; linarith only [i,q.1]
  | succ n ih =>
    rcases le_total (tip-3/10^6) D with j|j
    · rw [← h.sheet_eq]
      exact (a.entry D ⟨j,i⟩).trans
        (mul_le_mul_of_nonneg_right (sharp_in r.slow j h.loc) a.eps)
    obtain ⟨x,y,hx,e,c⟩ := h.pre (by unfold tip at i; linarith)
    have l := reach_link hx (show 0 ≤ r.travel p x y by rw [e]; exact h.loc.1)
    have u : x ≤ tip := by
      have u := l.travel.trans (e.le.trans j)
      simpa using u
    have m := (l.sharp_budget u).zeroth
    rw [← e,← c]
    have k : x ∈ central := ⟨hx.loc.1,u⟩
    refine (vertical hx k (a.maps k) a.slope).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (ih hx u) l.normal_pos.le,
      a.local_error x k,mul_le_mul_of_nonneg_right m a.eps]

theorem terminal : |r.terminal p - g 0| ≤ b := by
  obtain ⟨_,h⟩ := r.covered a.valid
  simpa only [Setup.terminal,sharp_zero,one_mul] using a.estimate (h 0 (by norm_num)) (by norm_num [tip])

end Comparison

theorem root_bound {y b : ℝ} {g : Wing → ℝ → ℝ} (m : Model T y k)
    (h : ∀ w, Comparison (m.setup w) p (g w) b)
    (e : g .repelling 0 = g .attracting 0) :
    |cp*Lh T y k - p| ≤ 3*10^7*b := by
  have a := h .attracting
  have u := a.terminal
  have v := (h .repelling).terminal
  have t : |m.split p| ≤ 2*b := by
    rw [e] at v
    refine (abs_sub_le _ (g .attracting 0) _).trans ?_
    rw [abs_sub_comm (g .attracting 0)]
    linarith only [u,v]
  have l := Trace.selected_estimate m a.valid
  have z := mul_le_mul_of_nonneg_right (slow_mem m.arg).1 (abs_nonneg (cp*Lh T y k - p))
  linarith only [t,l,z,a.eps]

end Carry

end
end RKPilot.Physical.Finite

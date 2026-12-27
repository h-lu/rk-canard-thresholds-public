module
public import RKPilot.Finite.RKCoordinates

/-! The positive-U continuation from the coincident solution and its exact output. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def mean (w : Wing) (T : Method) (η p k D z : ℝ) :=
  product T.2.1 (solved w T η p k D z)
def nextD (w : Wing) (T : Method) (η p k D z : ℝ) :=
  D - η*k*(mean w T η p k D z).1
def nextZ (w : Wing) (T : Method) (η p k D z : ℝ) :=
  let x := mean w T η p k D z
  excess η k D z x.1 x.2

variable {η p k D z : ℝ} {w : Wing} {T : Method} {S : Rate}

theorem decode_cont (w : Wing) (η p : ℝ) (h : ∀ i, 0 < (S i).1) :
    ContinuousAt (decode w η p) S := by
  have den (i : Index) : b+(S i).1 ≠ 0 := (add_pos (by norm_num [b]) (h i)).ne'
  unfold decode
  apply continuousAt_pi.mpr
  intro i
  dsimp only [field,response,prey]
  have ev : ContinuousAt (fun R : Rate => R i) S := (continuous_apply i).continuousAt
  have pp := ev.fst.div (continuousAt_const.add ev.fst) (den i)
  have hf : ContinuousAt (fun R : Rate => (1-(R i).1)*(b+(R i).1)) S :=
    (continuousAt_const.sub ev.fst).mul (continuousAt_const.add ev.fst)
  exact ((pp.mul (hf.sub (continuousAt_const.mul ev.snd))).neg.div_const _).prodMk
    ((continuousAt_const.mul ((continuousAt_const.mul ((continuousAt_const.mul pp).sub
      continuousAt_const)).mul ev.snd)).div_const _)

theorem Domain.selected_cont (h : Domain w T η p k D z) :
    ContinuousOn (fun τ => selected w T η p τ D z) (Icc 0 k) := by
  have c : Continuous (fun x : ℝ × Rate => reconstruct w T η p x.1 D z x.2) := by
    unfold reconstruct move stageU stageY product sumRow
    fun_prop
  exact c.comp_continuousOn (continuousOn_id.prodMk h.continuous_stages)

theorem Domain.selected_pos (h : Domain w T η p k D z) (i : Index) :
    0 < (selected w T η p k D z i).1 :=
  h.stage_positive h.norm_solved.le i

theorem Domain.isolated (h : Domain w T η p k D z) :
    ∀ᶠ S' in 𝓝 (selected w T η p k D z),
      Stages (orient T w).1 (field η (chartAttack η p)) (w.sign*k) (atSource w η p D z) S' →
        S' = selected w T η p k D z := by
  have inside : ‖decode w η p (selected w T η p k D z)‖ < 3 := by
    rw [h.decode_selected]
    exact h.norm_solved
  filter_upwards [(decode_cont w η p h.selected_pos).norm.eventually_lt continuousAt_const inside]
    with S' hS'
  exact fun hs => h.unique hs hS'.le

theorem Domain.continuation (h : Domain w T η p k D z) (hk : 0 ≤ k)
    {V : ℝ → Rate} (c : ContinuousOn V (Icc 0 k)) (e : ∀ i, V 0 i = atSource w η p D z)
    (hs : ∀ τ ∈ Icc 0 k,
      Stages (orient T w).1 (field η (chartAttack η p)) (w.sign*τ) (atSource w η p D z) (V τ))
    (pos : ∀ τ ∈ Icc 0 k, ∀ i, 0 < (V τ i).1) :
    V k = selected w T η p k D z := by
  let N := fun τ => decode w η p (V τ)
  have cn : ContinuousOn N (Icc 0 k) :=
    fun τ ht => (decode_cont w η p (pos τ ht)).comp_continuousWithinAt (c τ ht)
  have h0 : N 0 = solved w T η p 0 D z := by
    have at0 : V 0 = selected w T η p 0 D z := by
      funext i
      rw [e]
      simp [selected,reconstruct,move,atSource,stageU,stageY]
    unfold N
    rw [at0,(h.shrink (left_mem_Icc.mpr hk)).decode_selected]
  refine h.unique (hs k (right_mem_Icc.mpr hk)) ?_
  change ‖N k‖ ≤ 3
  by_contra! big
  have small : ‖N 0‖ ≤ 3 := by
    rw [h0]
    exact (h.shrink (left_mem_Icc.mpr hk)).norm_solved.le
  obtain ⟨τ,ht,hit⟩ := intermediate_value_Icc hk cn.norm
    (show (3:ℝ) ∈ Icc ‖N 0‖ ‖N k‖ from ⟨small,big.le⟩)
  change ‖N τ‖ = 3 at hit
  have in' := (h.shrink ht).into hit.le
  have eq : iterate w T η p τ D z (N τ) = N τ := (h.shrink ht).fixed (hs τ ht)
  rw [eq,hit] at in'
  norm_num at in'

theorem Domain.original (h : Domain w T η p k D z) (hk : 0 ≤ k) (Y : Plane) :
    originalStep T w η (chartAttack η p) k (atSource w η p D z) Y ↔
      Y = atSource w η p (nextD w T η p k D z) (nextZ w T η p k D z) := by
  have out : stepOutput (orient T w).2.1 (field η (chartAttack η p)) (w.sign*k)
      (atSource w η p D z) (selected w T η p k D z) =
      atSource w η p (nextD w T η p k D z) (nextZ w T η p k D z) := by
    rw [h.output_eq,h.decode_selected,show (orient T w).2.1 = T.2.1 by cases w <;> rfl,move_chart]
    rfl
  constructor
  · rintro ⟨V,c,e,g,out'⟩
    rw [out',h.continuation hk c e (fun τ ht => (g τ ht).1) (fun τ ht => (g τ ht).2.1),out]
  · intro e
    refine ⟨fun τ => selected w T η p τ D z,h.selected_cont,?_,?_,e.trans out.symm⟩
    · intro i
      simp [selected,reconstruct,move,atSource,stageU,stageY]
    · intro τ ht
      have a := h.shrink ht
      exact ⟨a.satisfies,a.selected_pos,a.isolated⟩

theorem original_lift {q d t y : ℝ} (w : Wing) (hq : q ∈ qRange) (hd : d ∈ dRange)
    (ht : t ∈ tRange) (hy : y ∈ yRange) (hp : p ∈ pBox) (hk : k ∈ stepRange)
    (hD : D ∈ Icc 0 (2055/10000)) (hz : z ∈ Icc 0 (545/1000)) (Y : Plane) :
    originalStep (lift q d t) w (eta y) (chartAttack (eta y) p) k (atSource w (eta y) p D z) Y ↔
      Y = atSource w (eta y) p (nextD w (lift q d t) (eta y) p k D z)
        (nextZ w (lift q d t) (eta y) p k D z) :=
  (domain_of_box (lift_nearby w hq hd ht) (slow_strict hy) hp ⟨hk.1.le,hk.2⟩ hD hz).original hk.1.le Y

end RK
end
end RKPilot.Physical.Finite

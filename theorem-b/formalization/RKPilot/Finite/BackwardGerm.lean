module
public import RKPilot.Finite.BackwardBounds

/-! Local smooth dependence of bounded vertical backward orbits with prescribed terminal phase. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Backward
open Recurrence
open scoped ContDiff Matrix.Norms.Elementwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {p : P} {K : Set Plane} {F : P × Plane → Plane} {k : ℝ}
  (target : P →L[ℝ] ℝ)

theorem rule_reduces (r : Reduces K F) (i : ℕ) :
    Reduces ({(0:Plane)} ×ˢ K ×ˢ K) (back target F i) := by
  rintro ⟨Z,X,Y⟩
  obtain ⟨x,hx,c,e⟩ := r X
  obtain ⟨y,hy,d,f⟩ := r Y
  refine ⟨(0,x,y),⟨rfl,hx,hy⟩,((if i = 0 then 0 else Z.1)-c.1,d.2),?_⟩
  have a : Continuous (fun w : Block Plane => w.2.1) := by fun_prop
  have b : Continuous (fun w : Block Plane => w.2.2) := by fun_prop
  filter_upwards [a.continuousAt.eventually e,b.continuousAt.eventually f] with w h g
  intro q
  simp only [back,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero]
  rw [h q,g q]
  ext <;> simp only [Prod.fst_add,Prod.snd_add]
  split <;> ring

theorem rule_smooth (a : ∀ X, ContDiffAt ℝ 2 F (p,X)) (i : ℕ) (v : Block Plane) :
    ContDiffAt ℝ 2 (back target F i) (p,v) := by
  have u : ContDiffAt ℝ 2 (fun z : P × Block Plane => F (z.1,z.2.2.1)) (p,v) :=
    (a v.2.1).comp (p,v) (contDiffAt_fst.prodMk (by fun_prop))
  have b : ContDiffAt ℝ 2 (fun z : P × Block Plane => F (z.1,z.2.2.2)) (p,v) :=
    (a v.2.2).comp (p,v) (contDiffAt_fst.prodMk (by fun_prop))
  have c : ContDiffAt ℝ 2
      (fun z : P × Block Plane => if i = 0 then target z.1 else z.2.1.1) (p,v) := by
    by_cases g : i = 0 <;> simp only [g,ite_true,ite_false] <;> fun_prop
  exact (c.sub u.fst).prodMk b.snd

theorem local_rule (ck : IsCompact K) (hz : (0:Plane) ∈ K) (r : Reduces K F)
    (a : ∀ X, ContDiffAt ℝ 2 F (p,X)) :
    ∃ M ≥ (0:ℝ), ∀ᶠ q in 𝓝 p, ∀ i, ‖back target F i (q,0)‖ ≤ M ∧
      ∀ x, ContDiffAt ℝ 2 (back target F i) (q,x) ∧
        ‖fderiv ℝ (back target F i) (q,x)‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (back target F i)) (q,x)‖ ≤ M := by
  have aux (i : ℕ) := uniform_bounds
    (isCompact_singleton.prod (ck.prod ck)) (show (0:Block Plane) ∈ {(0:Plane)} ×ˢ K ×ˢ K from
      ⟨rfl,hz,hz⟩) (rule_reduces target r i) (rule_smooth target a i)
  obtain ⟨M,hM,m⟩ := aux 0
  obtain ⟨N,hN,n⟩ := aux 1
  refine ⟨max M N,hM.trans (le_max_left ..),?_⟩
  filter_upwards [m,n] with q x y
  rintro (_|j)
  · exact ⟨x.1.trans (le_max_left ..),fun z =>
      ⟨(x.2 z).1,(x.2 z).2.1.trans (le_max_left ..),(x.2 z).2.2.trans (le_max_left ..)⟩⟩
  have e : back target F (j+1) = back target F 1 := by funext z; simp [back]
  rw [e]
  exact ⟨y.1.trans (le_max_right ..),fun z =>
    ⟨(y.2 z).1,(y.2 z).2.1.trans (le_max_right ..),(y.2 z).2.2.trans (le_max_right ..)⟩⟩

theorem contract_smooth (hk : k ∈ stepRange) (ck : IsCompact K) (hz : (0:Plane) ∈ K)
    (r : Reduces K F) (a : ∀ X, ContDiffAt ℝ 2 F (p,X))
    (l : StrictAt (light hk) F p (66/10000*k) (1-78/10000*k))
    (u : StrictAt (heavy hk) F p (115/10000*k) (1-15/1000*k)) :
    ∃ v : P → ℕ → Plane, ∀ᶠ q in 𝓝 p, (∀ i, ContDiffAt ℝ 2 (fun z => v z i) q) ∧
      ∀ x, Limited (fun i => (light hk).weight i (x i)) → Fits (atParam (back target F) q) x →
        v q = x := by
  obtain ⟨M,hm,m⟩ := local_rule target ck hz r a
  have x := (light hk).persist F a ck r l
  have y := (heavy hk).persist F a ck r u
  obtain ⟨ε,e,t⟩ := Metric.mem_nhds_iff.mp (m.and (x.and y))
  have h : SmoothRule (ball p ε) (back target F) M :=
    ⟨isOpen_ball,convex_ball ..,hm,fun _ hq i v => (((t hq).1 i).2 v).1,
      fun _ hq i => ((t hq).1 i).1,fun _ hq i v => (((t hq).1 i).2 v).2.1,
      fun _ hq i v => (((t hq).1 i).2 v).2.2⟩
  obtain ⟨v,g⟩ := solve_two h
    ((light hk).stable target F (light_margin hk) (fun _ hq => (t hq).2.1))
    ((heavy hk).stable target F (heavy_margin hk) (fun _ hq => (t hq).2.2)) (balance hk)
  exact ⟨v,Filter.eventually_of_mem (ball_mem_nhds p e) g⟩

theorem weighted {k : ℝ} (h : k ∈ stepRange) {x : ℕ → Plane}
    {M : ℝ} (hm : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ (i+1:ℝ)*M) :
    Limited (fun i => (light h).weight i (x i)) := by
  let a := (light h).a
  have hp : 0 < a := (light h).pos
  have h1 : a < 1 := by change 1-7/1000*k < 1; linarith [h.1]
  have u (i : ℕ) : a^i*((i:ℝ)+1) ≤ 1/(1-a) := by
    induction i with
    | zero => simpa using (one_le_div (by linarith : 0 < 1-a)).mpr (by linarith : 1-a ≤ 1)
    | succ i ih =>
      rw [pow_succ,Nat.cast_succ]
      have v : a^i*a ≤ 1 := by rw [← pow_succ]; exact pow_le_one₀ hp.le h1.le
      have e : a*(1/(1-a))+1 = 1/(1-a) := by field_simp; ring
      linarith only [mul_le_mul_of_nonneg_left ih hp.le,v,e]
  refine ⟨1/(1-a)*M,fun i => ((light h).norm i _).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hx i) (pow_pos hp i).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (u i) hm)

end Backward

end
end RKPilot.Physical.Finite

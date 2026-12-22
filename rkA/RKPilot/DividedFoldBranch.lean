module
public import RKPilot.CoupledFoldStages

/-! Equivalence to the original RK rows, continuation from zero step and
the corresponding one-step output for the compact polynomial fold family. -/
@[expose] public section
namespace RKPilot.SmallStep.A06
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {n : ℕ}

def base (k : ℝ) (p : Params) : Plane := (p.2.1, A05.graph k p.2.2 p.2.1)

def affine (k : ℝ) (p : Params) (X : Blocks n) (i : Fin n) : Plane :=
  (p.2.1+X.1 i, (base k p).2+(2*p.2.1+k)*X.1 i+X.2 i)

def increments (k : ℝ) (p : Params) (S : Fin n → Plane) : Blocks n :=
  (fun i => (S i).1-p.2.1, fun i => (S i).2-(base k p).2-(2*p.2.1+k)*((S i).1-p.2.1))

@[simp] theorem increments_affine (k : ℝ) (p : Params) (X : Blocks n) :
    increments k p (affine k p X) = X := by
  ext i <;> simp [increments, affine]
  ring

@[simp] theorem affine_increments (k : ℝ) (p : Params) (S : Fin n → Plane) :
    affine k p (increments k p S) = S := by
  funext i
  apply Prod.ext <;> dsimp [affine, increments] <;> ring

/-- This uses the fast field at the affine stage, including the square of
its horizontal increment. -/
theorem affine_field (k l : ℝ) (p : Params) (X : Blocks n) (i : Fin n) :
    A05.field k l (affine k p X i) =
      (1/2-excess p.2.2 X i, p.2.1+X.1 i+k/2-l) := by
  apply Prod.ext <;> dsimp [affine, A05.field, base, A05.graph, excess]
  ring

/-- An identity for every candidate, before solving any row. Transforming
the simultaneous affine RK update gives exactly the divided coupled map. -/
theorem affine_update (A : Matrix (Fin n) (Fin n) ℝ) (k l : ℝ) (p : Params) (X : Blocks n) :
    affine k p (update A k l p X) = fun i =>
      base k p + p.1 • ∑ j, A i j • A05.field k l (affine k p X j) := by
  funext i
  simp_rw [affine_field]
  apply Prod.ext
  · simp [affine, update, coupling, row_apply, base, Prod.fst_sum]
  · simp only [affine, update, coupling, Pi.smul_apply, Pi.add_apply, smul_eq_mul, row_apply,
      Prod.smul_snd, Prod.snd_add, Prod.snd_sum]
    have h (i : Fin n) : (∑ j, A i j*(p.2.1+X.1 j+k/2-l)) =
        (2*p.2.1+k)*(∑ j, A i j*(1/2-excess p.2.2 X j)) +
        (∑ j, A i j*(X.1 j-l)) + (2*p.2.1+k)*(∑ j, A i j*excess p.2.2 X j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h]
    ring

theorem stages_iff_fixed (A : Matrix (Fin n) (Fin n) ℝ) (k l : ℝ) (p : Params) (X : Blocks n) :
    Stages A (A05.field k l) p.1 (base k p) (affine k p X) ↔ update A k l p X = X := by
  constructor
  · intro h
    have eq := (affine_update A k l p X).trans (funext h).symm
    simpa only [increments_affine] using congrArg (increments k p) eq
  · intro h i
    exact congrFun (h ▸ affine_update A k l p X) i

def stages (A : Matrix (Fin n) (Fin n) ℝ) (k l : ℝ) (p : Params) : Fin n → Plane :=
  affine k p (selected A k l p)

def out (T : Table n) (k l : ℝ) (p : Params) : Plane :=
  stepOutput T.2.1 (A05.field k l) p.1 (base k p) (stages T.1 k l p)

theorem stage_rows {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hp : p ∈ domain B k) :
    Stages A (A05.field k l) p.1 (base k p) (stages A k l p) :=
  (stages_iff_fixed ..).mpr (selected_spec hB hA hl hp).2.1

theorem stages_analytic {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hp : p ∈ domain B k) :
    ContDiffAt ℝ ω (stages A k l) p := by
  have h := selected_smooth hB hA hl hp
  unfold stages affine base A05.graph
  fun_prop

theorem unique_rows {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hp : p ∈ domain B k)
    {S : Fin n → Plane} (hS : Stages A (A05.field k l) p.1 (base k p) S)
    (inside : ‖increments k p S‖ ≤ 1) : S = stages A k l p := by
  have fixed := (stages_iff_fixed A k l p (increments k p S)).mp (by simpa using hS)
  have uniq := (selected_spec hB hA hl hp).2.2 _ (mem_stageBall.mpr inside) fixed
  simpa only [affine_increments, stages] using congrArg (affine k p) uniq

def stageTube (k z W : ℝ) : Set Plane :=
  {q | |q.1-z| < 1 ∧ |q.2-A05.graph k W z-(2*z+k)*(q.1-z)| < 1}

/-- Continuation in signed inner step. All local competitors in the same
affine stage neighbourhood have been covered by the coupled uniqueness proof. -/
theorem continued_branch (T : Table n) {B k l z W H d : ℝ}
    (hB : 0 ≤ B) (hA : RowBound T.1 B) (hl : |l| ≤ 1) (hH : 0 ≤ H)
    (hp : ∀ τ ∈ Icc 0 H, (d*τ,z,W) ∈ domain B k) :
    branch T (A05.field k l) (stageTube k z W) d H (z,A05.graph k W z) (out T k l (d*H,z,W)) := by
  let p := fun τ : ℝ => (d*τ,z,W)
  have hrows (τ) (hτ : τ ∈ Icc 0 H) := stage_rows hB hA hl (hp τ hτ)
  refine ⟨fun τ => stages T.1 k l (p τ), ?_, ?_, ?_, rfl⟩
  · intro τ hτ
    have hst : ContinuousAt (stages T.1 k l) (p τ) := (stages_analytic hB hA hl (hp τ hτ)).continuousAt
    exact (hst.comp (f := p) (by dsimp [p]; fun_prop)).continuousWithinAt
  · intro i
    simpa [p, base] using hrows 0 ⟨le_rfl,hH⟩ i
  · intro τ hτ
    let X := selected T.1 k l (p τ)
    have inside : ‖X‖ < 1 := by
      have bound := (selected_spec hB hA hl (hp τ hτ)).1
      have small := (hp τ hτ).1
      change ‖X‖ ≤ size B (d*τ) (2*z+k)*3 at bound
      change size B (d*τ) (2*z+k) < 1/16 at small
      linarith
    refine ⟨hrows τ hτ, ?_, ?_⟩
    · intro i
      obtain ⟨a,b⟩ := components_le X i
      change |(z+X.1 i)-z| < 1 ∧
        |(A05.graph k W z+(2*z+k)*X.1 i+X.2 i)-A05.graph k W z-(2*z+k)*(z+X.1 i-z)| < 1
      rw [add_sub_cancel_left, show A05.graph k W z+(2*z+k)*X.1 i+X.2 i-
        A05.graph k W z-(2*z+k)*X.1 i = X.2 i by ring]
      exact ⟨a.trans_lt inside,b.trans_lt inside⟩
    · have cont : Continuous (fun S : Fin n → Plane => ‖increments k (p τ) S‖) := by
        unfold increments
        fun_prop
      have hmem : ‖increments k (p τ) (stages T.1 k l (p τ))‖ < 1 := by
        simpa [stages] using inside
      filter_upwards [isOpen_lt cont continuous_const |>.mem_nhds hmem] with S hS
      exact fun rows => unique_rows hB hA hl (hp τ hτ) rows hS.le

/-- At an actual endpoint the very same stages solve the complementary rows. -/
theorem adjoint_rows (T : Table n) {B k l : ℝ} {p : Params} (hB : 0 ≤ B)
    (hA : RowBound T.1 B) (hl : |l| ≤ 1) (hp : p ∈ domain B k) :
    Stages (inverseTable T).1 (A05.field k l) (-p.1) (out T k l p) (stages T.1 k l p) ∧
    stepOutput T.2.1 (A05.field k l) (-p.1) (out T k l p) (stages T.1 k l p) = base k p :=
  ⟨Physical.inverse_stages (stage_rows hB hA hl hp), Physical.inverse_output ..⟩

/-- The signed linear change from inner to original affine coordinates. -/
def scale (s r : ℝ) : Plane →ₗ[ℝ] Plane :=
  ((s*r) • LinearMap.fst ℝ ℝ ℝ).prod ((r^2) • LinearMap.snd ℝ ℝ ℝ)

theorem scale_apply (s r : ℝ) (q : Plane) : scale s r q = A05.physicalPoint s r q := rfl

private theorem physical_increment (ρ : Radii) {s : ℝ} (hs : s = -1 ∨ s = 1)
    (r h c L : ℝ) (q : Plane) :
    (-s*h) • vector (A05.datum ρ c) (r^2) (r^2*L) (scale s r q) =
      (-h*r) • scale s r (A05.field (s*r*c) (s*r*L) q) := by
  rw [A05.datum_vector]
  rcases hs with rfl | rfl <;> apply Prod.ext <;> dsimp [scale_apply, A05.physicalPoint, A05.field] <;> ring

theorem physical_output (ρ : Radii) {s : ℝ} (hs : s = -1 ∨ s = 1) (r h c L : ℝ)
    (b : Vec n) (q : Plane) (S : Fin n → Plane) :
    stepOutput b (vector (A05.datum ρ c) (r^2) (r^2*L)) (-s*h) (scale s r q)
      (fun i => scale s r (S i)) =
      scale s r (stepOutput b (A05.field (s*r*c) (s*r*L)) (-h*r) q S) := by
  simp only [stepOutput, map_add, map_smul, map_sum, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm (-s*h), physical_increment ρ hs r h c L, smul_comm (b j)]

/-- Every original RK row, as well as the weighted output, uses the same
stages on either signed wing of the compact normalized A05 family. -/
theorem physical_step (ρ : Radii) (T : Table n) {s B r h c L z W : ℝ}
    (hs : s = -1 ∨ s = 1) (hB : 0 ≤ B) (hA : RowBound T.1 B)
    (hl : |s*r*L| ≤ 1) (hp : (-h*r,z,W) ∈ domain B (s*r*c)) :
    let k := s*r*c
    let l := s*r*L
    let p : Params := (-h*r,z,W)
    let F := vector (A05.datum ρ c) (r^2) (r^2*L)
    let S := fun i => scale s r (stages T.1 k l p i)
    Stages T.1 F (-s*h) (scale s r (base k p)) S ∧
      stepOutput T.2.1 F (-s*h) (scale s r (base k p)) S = scale s r (out T k l p) := by
  refine ⟨?_,physical_output ρ hs r h c L ..⟩
  intro i
  have eq := stage_rows hB hA hl hp i
  exact (congrArg (scale s r) eq).trans (physical_output ρ hs r h c L (T.1 i) ..).symm

/-- For any number of stages the weighted radius criterion supplies the
entire interval of inward steps, through the physical endpoint at H = hr. -/
theorem weighted_branch (T : Table n) {B k l r h δ z W : ℝ}
    (hB : 0 ≤ B) (hA : RowBound T.1 B) (hl : |l| ≤ 1) (hr : 0 < r) (hh : 0 ≤ h)
    (hz : |z| ≤ δ/r) (hk : |k| ≤ 1) (hW : |W| ≤ 1/8) (small : B*h*(r+δ) ≤ 1/64) :
    branch T (A05.field k l) (stageTube k z W) (-1) (h*r)
      (z,A05.graph k W z) (out T k l (-(h*r),z,W)) := by
  rw [← neg_one_mul (h*r)]
  apply continued_branch T hB hA hl (mul_nonneg hh hr.le)
  intro τ hτ
  apply physical_domain hB hr hh hz _ hk hW small
  simpa [abs_of_nonneg hτ.1] using hτ.2

def unscale (s r : ℝ) (q : Plane) : Plane := (q.1/(s*r),q.2/r^2)

private theorem unscale_scale {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) (q : Plane) :
    unscale s r (scale s r q) = q := by
  ext <;> simp [unscale,scale_apply,A05.physicalPoint,hs,hr]

private theorem scale_unscale {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) (q : Plane) :
    scale s r (unscale s r q) = q := by
  ext <;> dsimp [unscale,scale_apply,A05.physicalPoint] <;> field_simp

/-- Transport the project's zero-step branch predicate itself to the original
physical field. Local competitors pull back by the inverse coordinate scaling. -/
theorem physical_branch (ρ : Radii) (T : Table n) {s r h c L : ℝ} (hs : s = -1 ∨ s = 1)
    (hr : 0 < r) {D : Set Plane} {q y : Plane}
    (hin : branch T (A05.field (s*r*c) (s*r*L)) D (-1) (h*r) q y) :
    branch T (vector (A05.datum ρ c) (r^2) (r^2*L)) (scale s r '' D) (-s) h
      (scale s r q) (scale s r y) := by
  obtain ⟨S,cont,init,along,outEq⟩ := hin
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have interval : MapsTo (fun τ => τ*r) (Icc 0 h) (Icc 0 (h*r)) :=
    fun _ hτ => ⟨mul_nonneg hτ.1 hr.le,mul_le_mul_of_nonneg_right hτ.2 hr.le⟩
  let pull := fun V : Fin n → Plane => fun i => unscale s r (V i)
  have cp : Continuous pull := by dsimp [pull,unscale]; fun_prop
  refine ⟨fun τ i => scale s r (S (τ*r) i),?_,?_,?_,?_⟩
  · apply continuousOn_pi.mpr
    intro i
    exact (scale s r).continuous_of_finiteDimensional.comp_continuousOn
      ((continuousOn_pi.mp cont i).comp (by fun_prop) interval)
  · intro i
    simp [init]
  · intro τ hτ
    obtain ⟨rows,inside,uniq⟩ := along _ (interval hτ)
    have rrow (i) : S (τ*r) i = stepOutput (T.1 i) (A05.field (s*r*c) (s*r*L))
        (-τ*r) q (S (τ*r)) := by simpa only [stepOutput,neg_mul,one_mul] using rows i
    refine ⟨fun i => (congrArg (scale s r) (rrow i)).trans
      (physical_output ρ hs r τ c L (T.1 i) ..).symm, fun i => ⟨_,inside i,rfl⟩, ?_⟩
    have atS : pull (fun i => scale s r (S (τ*r) i)) = S (τ*r) := by funext i; exact unscale_scale hs0 hr.ne' _
    have lim : Tendsto pull (𝓝 (fun i => scale s r (S (τ*r) i))) (𝓝 (S (τ*r))) := by
      have v := cp.continuousAt (x := fun i => scale s r (S (τ*r) i)) |>.tendsto
      rwa [atS] at v
    have near := lim.eventually uniq
    filter_upwards [near] with V hv rowsV
    have idV : (fun i => scale s r (pull V i)) = V := by funext i; exact scale_unscale hs0 hr.ne' _
    have recovered : Stages T.1 (A05.field (s*r*c) (s*r*L)) (-1*(τ*r)) q (pull V) := by
      intro i
      have eq := physical_output ρ hs r τ c L (T.1 i) q (pull V)
      rw [idV] at eq
      have u := congrArg (unscale s r) ((rowsV i).trans eq)
      simpa only [unscale_scale hs0 hr.ne',neg_mul,one_mul,stepOutput,pull] using u
    have eq := congrArg (fun U : Fin n → Plane => fun i => scale s r (U i)) (hv recovered)
    exact idV.symm.trans eq
  · rw [outEq]
    simpa only [neg_mul,one_mul] using (physical_output ρ hs r h c L T.2.1 q (S (h*r))).symm

end
end RKPilot.SmallStep.A06

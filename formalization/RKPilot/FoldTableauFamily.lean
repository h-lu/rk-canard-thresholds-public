module
public import RKPilot.DividedFoldBranch

/-! Uniform tableau bounds for the compact families in the statement of
Theorem A, and an explicitly bounded fully implicit two-stage family. -/
@[expose] public section
namespace RKPilot.SmallStep.A06
open Set
noncomputable section
variable {n : ℕ}

private def tableSize (T : Table n) : ℝ :=
  (∑ i, ∑ j, |T.1 i j|) + (∑ i, ∑ j, |(inverseTable T).1 i j|) + ∑ j, |T.2.1 j|

private theorem tableSize_bounds (T : Table n) :
    RowBound T.1 (tableSize T) ∧ RowBound (inverseTable T).1 (tableSize T) ∧
      ∑ j, |T.2.1 j| ≤ tableSize T := by
  have rowTotal (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      (∑ j, |A i j|) ≤ ∑ u, ∑ j, |A u j| :=
    Finset.single_le_sum (f := fun u => ∑ j, |A u j|) (by intros; positivity) (Finset.mem_univ i)
  unfold tableSize
  refine ⟨fun i => (rowTotal T.1 i).trans ?_,fun i => (rowTotal (inverseTable T).1 i).trans ?_,?_⟩
  all_goals linarith [show 0 ≤ ∑ i, ∑ j, |T.1 i j| by positivity,
    show 0 ≤ ∑ i, ∑ j, |(inverseTable T).1 i j| by positivity, show 0 ≤ ∑ i, |T.2.1 i| by positivity]

/-- A single finite row and weight budget on both inward matrices, allowing
the stage count to vary between the pieces of the manuscript's family. -/
theorem family_bounds (F : Family) : ∃ B : ℝ, 1 ≤ B ∧ ∀ θ : F.Param,
    RowBound (F.atParam θ).1 B ∧ RowBound (inverseTable (F.atParam θ)).1 B ∧
    ∑ j, |(F.atParam θ).2.1 j| ≤ B := by
  have piece (i : Fin F.pieces) : ∃ b : ℝ, ∀ x, tableSize (F.table i x) ≤ b := by
    let _ := F.topology i
    let _ := F.compact i
    have cont : Continuous (fun x => tableSize (F.table i x)) := by
      apply Continuous.comp (g := @tableSize (F.stages i)) _ (F.continuous i)
      unfold tableSize inverseTable
      fun_prop
    obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image cont.continuousOn
    exact ⟨b,fun x => hb (mem_image_of_mem _ (mem_univ x))⟩
  choose b h using piece
  refine ⟨1+∑ i, |b i|, by linarith [show 0 ≤ ∑ i, |b i| by positivity],?_⟩
  rintro ⟨i,x⟩
  have part := (h i x).trans (le_abs_self (b i))
  have total := Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have top : tableSize (F.table i x) ≤ 1+∑ j, |b j| := by linarith
  obtain ⟨a,d,w⟩ := tableSize_bounds (F.table i x)
  exact ⟨fun j => (a j).trans top, fun j => (d j).trans top, w.trans top⟩

/-- Each inward matrix in a manuscript family produces a continued branch on
the same physical radius and step budget, on the A05 polynomial fold. -/
theorem family_branches (F : Family) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (θ : F.Param)
    (T : Table (F.stages θ.1)), (T = F.atParam θ ∨ T = inverseTable (F.atParam θ)) →
    ∀ {k l r h δ z W : ℝ}, |k| ≤ 1 → |l| ≤ 1 → 0 < r → 0 ≤ h → |z| ≤ δ/r →
      |W| ≤ 1/8 → B*h*(r+δ) ≤ 1/64 →
      branch T (A05.field k l) (stageTube k z W) (-1) (h*r)
        (z,A05.graph k W z) (out T k l (-(h*r),z,W)) := by
  obtain ⟨B,hB,all⟩ := family_bounds F
  refine ⟨B,hB,?_⟩
  intro θ T which k l r h δ z W hk hl hr hh hz hW small
  have rows : RowBound T.1 B := by rcases which with rfl | rfl; exact (all θ).1; exact (all θ).2.1
  exact weighted_branch T (by linarith) rows hl hr hh hz hk hW small

/-- The two row nodes vary and are distinct on the interval used below.
All four entries are strictly positive there. -/
def twoStage (a : ℝ) : Table 2 :=
  (!![1/4,a; 1/2-a,1/4], ![1/2,1/2], ![1/4+a,3/4-a])

theorem twoStage_data {a : ℝ} (ha : a ∈ Icc (1/16) (1/8)) :
    orderTwo (twoStage a) ∧ orderTwo (inverseTable (twoStage a)) ∧
    RowBound (twoStage a).1 1 ∧ RowBound (inverseTable (twoStage a)).1 1 ∧
    (∑ j, |(twoStage a).2.1 j|) = 1 ∧
    (twoStage a).2.2 0 < (twoStage a).2.2 1 ∧
    (∀ i j, 0 < (twoStage a).1 i j ∧ 0 < (inverseTable (twoStage a)).1 i j) := by
  obtain ⟨lo,hi⟩ := ha
  have pa : 0 ≤ a := by linarith
  have pb : 0 ≤ 1/2-a := by linarith
  have pc : 0 ≤ 1/2-(1/2-a) := by linarith
  have order : orderTwo (twoStage a) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [twoStage,Fin.sum_univ_two]
      ring
    · norm_num [twoStage,Fin.sum_univ_two]
    · norm_num [twoStage,Fin.sum_univ_two]; ring
  refine ⟨order,(Cubic.inverse_coordinates order).1,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [twoStage,Fin.sum_univ_two,abs_of_nonneg pa,abs_of_nonneg pb] <;> linarith
  · intro i
    fin_cases i <;> norm_num [inverseTable,twoStage,Fin.sum_univ_two,abs_of_nonneg pa,
      abs_of_nonneg pb,abs_of_nonneg pc] <;> linarith
  · norm_num [twoStage,Fin.sum_univ_two]
  · change 1/4+a < 3/4-a
    linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [twoStage,inverseTable] <;> constructor <;> linarith

theorem twoStage_compact : IsCompact (twoStage '' Icc (1/16) (1/8)) := by
  apply isCompact_Icc.image
  unfold twoStage
  fun_prop

end
end RKPilot.SmallStep.A06

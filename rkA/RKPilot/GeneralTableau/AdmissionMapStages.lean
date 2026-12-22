module
public import RKPilot.GeneralTableau.AdmissionBridgePair
public import RKPilot.GeneralTableau.IndependentWingBoundary
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.Collar

/-! Both directions of the original RK step, on the whole physical
stage box. The simultaneous contraction is applied to every signed
substep. In particular a competing continuous zero-step continuation
in the frozen predicate cannot have another output. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Metric Physical
open scoped Topology
noncomputable section

/-- Uniform row, quadrature and field margins for the original stage
equations and their exact adjoint. No restriction to one orbit. -/
structure AdmissionStageBox {n : ℕ} (T : Table n) (V : Plane → Plane)
    (d h B K : ℝ) : Prop where
  radius_pos : 0 < d
  step_nonneg : 0 ≤ h
  table_bound : 1 ≤ B
  field_bound : 1 ≤ K
  rows : A06.RowBound T.1 B
  inverse_rows : A06.RowBound (inverseTable T).1 B
  weights : ∑ i, |T.2.1 i| ≤ B
  contraction : h*B*K ≤ 1/2
  margin : h*B*K ≤ d/4
  bounded : ∀ p, ‖p‖ ≤ d → ‖V p‖ ≤ K
  lipschitz : ∀ p q, ‖p‖ ≤ d → ‖q‖ ≤ d → ‖V p-V q‖ ≤ K*‖p-q‖

namespace AdmissionStageBox
variable {n : ℕ} {T : Table n} {V : Plane → Plane} {d h B K : ℝ}

theorem inverse (box : AdmissionStageBox T V d h B K) :
    AdmissionStageBox (inverseTable T) V d h B K :=
  ⟨box.radius_pos,box.step_nonneg,box.table_bound,box.field_bound,box.inverse_rows,
    by rw [twice_inverse]; exact box.rows,box.weights,box.contraction,box.margin,box.bounded,box.lipschitz⟩

theorem orient (box : AdmissionStageBox T V d h B K) (w : Wing) :
    AdmissionStageBox (oriented T w) V d h B K := by
  cases w
  · exact box
  · exact box.inverse

theorem path (box : AdmissionStageBox T V d h B K) {p : Plane} (room : ‖p‖ ≤ d/2) :
    Nonempty (StagePath T V d h B p) :=
  stage_path T V box.radius_pos box.step_nonneg box.table_bound box.field_bound
    box.rows box.contraction box.margin box.bounded box.lipschitz p room

theorem time_bound (box : AdmissionStageBox T V d h B K) {σ : ℝ} (sign : |σ| = 1) :
    |σ*h| = h := by rw [abs_mul,sign,one_mul,abs_of_nonneg box.step_nonneg]

/-- Existence of the continuous zero-step branch and uniqueness of its
endpoint among all frozen branch witnesses in the original ball. -/
theorem endpoint (box : AdmissionStageBox T V d h B K) {p : Plane} (room : ‖p‖ ≤ d/2)
    {σ : ℝ} (sign : |σ| = 1) :
    ∃! q, branch T V (ball 0 d) σ h p q := by
  obtain ⟨s⟩ := box.path room
  have law := s.branch_iff sign box.step_nonneg le_rfl
  exact ⟨s.out (σ*h),(law _).mpr rfl,fun q hq => (law q).mp hq⟩

/-- Even when the endpoint is outside the pasted interval, its physical
displacement is bounded by the same ambient step budget. -/
theorem travel (box : AdmissionStageBox T V d h B K) {p q : Plane} (room : ‖p‖ ≤ d/2)
    {σ : ℝ} (sign : |σ| = 1) (br : branch T V (ball 0 d) σ h p q) :
    ‖q-p‖ ≤ h*B*K := by
  obtain ⟨s⟩ := box.path room
  rw [(s.branch_iff sign box.step_nonneg le_rfl q).mp br]
  have b := s.output_bound (box.time_bound sign).le (zero_le_one.trans box.field_bound)
    box.weights box.bounded
  rw [box.time_bound sign] at b
  exact b.trans_eq (by ring)

/-- The affine inverse-table identity is read on the continued branch
from the actual endpoint, not on an unrelated implicit solution. -/
theorem reverse (box : AdmissionStageBox T V d h B K) {p q : Plane}
    (pr : ‖p‖ ≤ d/2) (qr : ‖q‖ ≤ d/2) {σ : ℝ} (sign : |σ| = 1)
    (br : branch T V (ball 0 d) σ h p q) :
    branch (inverseTable T) V (ball 0 d) (-σ) h q p := by
  obtain ⟨s⟩ := box.path pr
  have eq := (s.branch_iff sign box.step_nonneg le_rfl q).mp br
  obtain ⟨u⟩ := box.inverse.path qr
  exact eq.symm ▸ s.reverse sign box.step_nonneg le_rfl (eq ▸ u)

/-- A secant estimate for the actual increments at two independent
physical inputs. It controls the last cell as a whole, also at its
truncated closed face at x = 0. -/
theorem increment (box : AdmissionStageBox T V d h B K) {p q u v : Plane}
    (pr : ‖p‖ ≤ d/2) (ur : ‖u‖ ≤ d/2) {σ : ℝ} (sign : |σ| = 1)
    (br : branch T V (ball 0 d) σ h p q) (br' : branch T V (ball 0 d) σ h u v) :
    ‖(q-p)-(v-u)‖ ≤ 2*h*B*K*‖p-u‖ := by
  obtain ⟨s⟩ := box.path pr
  obtain ⟨t⟩ := box.path ur
  have ht := (box.time_bound sign).le
  rw [(s.branch_iff sign box.step_nonneg le_rfl q).mp br,
    (t.branch_iff sign box.step_nonneg le_rfl v).mp br']
  have b := increment_secant (s.inside _ ht).le (t.inside _ ht).le (s.rows _ ht) (t.rows _ ht)
    (zero_le_one.trans box.field_bound) box.rows box.weights box.lipschitz
    (by rw [box.time_bound sign]; exact box.contraction)
  rw [box.time_bound sign] at b
  exact b

end AdmissionStageBox
end
end RKPilot.SmallStep.CompactFold.AdmissionJets

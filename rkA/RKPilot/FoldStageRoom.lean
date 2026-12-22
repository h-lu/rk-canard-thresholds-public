module
public import RKPilot.StoppedSelectedWing
public import Mathlib.Topology.MetricSpace.Thickening

/-! A uniform physical neighbourhood for the whole A06 affine stage tube.
The compact set is the original critical parabola on the two bridges. -/
@[expose] public section
namespace RKPilot.SmallStep.CoupledTransport.SelectedWing
open Set Metric A06 Physical
noncomputable section

/-- Physical sup-distance of any point in an affine stage tube from the
critical point at its source abscissa. The horizontal width is one in z. -/
theorem scaled_tube_distance {s r δ k z W : ℝ} (sign : s = -1 ∨ s = 1)
    (hr : 0 < r) (small : r ≤ 1) (hδ : 0 ≤ δ) (hk : |k| ≤ 1)
    (hz : z ∈ Icc 0 (δ/r)) (hw : |W| ≤ 1/8)
    {p : Plane} (hp : p ∈ stageTube k z W) :
    dist (scale s r p) (s*r*z,(s*r*z)^2) ≤ r*(3*δ+4) := by
  let d := p.1-z
  let v := p.2-A05.graph k W z-(2*z+k)*d
  obtain ⟨hd,hv⟩ := hp
  change |d| < 1 at hd
  change |v| < 1 at hv
  have zz := (le_div_iff₀ hr).mp hz.2
  have kz : |k*z| ≤ z := by
    rw [abs_mul,abs_of_nonneg hz.1]; simpa using mul_le_mul_of_nonneg_right hk hz.1
  have m : |2*z+k| ≤ 2*z+1 := by
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg (by linarith only [hz.1] : 0 ≤ 2*z)]
                                    exact add_le_add_right hk _)
  have md : |(2*z+k)*d| ≤ 2*z+1 := by
    rw [abs_mul]; simpa using mul_le_mul m hd.le (abs_nonneg _) (by linarith only [hz.1])
  have inner : |p.2-z^2| ≤ 3*z+4 := by
    have eq : p.2-z^2 = k*z-1/2+W+(2*z+k)*d+v := by dsimp [v,A05.graph]; ring
    rw [eq]
    have a := abs_sub (k*z) (1/2:ℝ)
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))] at a
    linarith only [abs_add_le (k*z-1/2) W,abs_add_le (k*z-1/2+W) ((2*z+k)*d),
      abs_add_le (k*z-1/2+W+(2*z+k)*d) v,a,kz,hw,md,hv]
  have sr : |s| = 1 := by rcases sign with rfl | rfl <;> norm_num
  have ss : (s*r*z)^2 = r^2*z^2 := by rcases sign with rfl | rfl <;> ring
  rw [Prod.dist_eq,max_le_iff]
  constructor
  · change |s*r*p.1-s*r*z| ≤ _
    rw [← mul_sub,abs_mul,abs_mul,sr,one_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd,hδ] : |d| ≤ 3*δ+4) hr.le
  · change |r^2*p.2-(s*r*z)^2| ≤ _
    rw [ss,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have h := mul_le_mul_of_nonneg_left inner (sq_nonneg r)
    nlinarith only [h,mul_le_mul_of_nonneg_left zz hr.le,mul_le_mul_of_nonneg_left small hr.le]

/-- A single radius works for both wings, all allowed tilts and every graph
with the scalar height bound. The stage set can be any open neighbourhood. -/
theorem uniform_stageRoom (U : Uniform) (hδ : 0 < U.δ) (op : IsOpen U.stageRegion)
    (contains : ∀ x ∈ Icc (-U.δ) U.δ, (x,x^2) ∈ U.stageRegion) :
    ∃ R > (0:ℝ), ∀ (q : Wing) (r c : ℝ) (W : ℝ → ℝ), r ∈ Ioc 0 R →
      |outward q*r*c| ≤ 1 → (∀ z ∈ Icc 0 (U.δ/r), |W z| ≤ 1/8) → StageRoom U q r c W := by
  let curve := fun x : ℝ => (x,x^2)
  have comp : IsCompact (curve '' Icc (-U.δ) U.δ) := isCompact_Icc.image (by dsimp [curve]; fun_prop)
  obtain ⟨ε,hε,thick⟩ := comp.exists_thickening_subset_open op (by rintro _ ⟨x,hx,rfl⟩; exact contains x hx)
  let C := 3*U.δ+4
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨min 1 (ε/(2*C)),lt_min (by norm_num) (by positivity),?_⟩
  intro q r c W hr hk bound z hz p hp
  obtain ⟨y,hy,rfl⟩ := hp
  have r1 := hr.2.trans (min_le_left ..)
  have rε := (le_div_iff₀ (show 0 < 2*C by positivity)).mp (hr.2.trans (min_le_right ..))
  have sign : outward q = -1 ∨ outward q = 1 := by cases q <;> simp [outward]
  let x := outward q*r*z
  have side : x ∈ Icc (-U.δ) U.δ := by
    have lo := mul_nonneg hr.1.le hz.1
    have hi := (le_div_iff₀ hr.1).mp hz.2
    dsimp [x]
    rcases sign with s | s <;> rw [s] <;> constructor <;> linarith
  apply thick
  apply mem_thickening_iff.mpr
  refine ⟨curve x,⟨x,side,rfl⟩,?_⟩
  exact (scaled_tube_distance sign hr.1 r1 hδ.le hk hz (bound z hz) hy).trans_lt
    (show r*C < ε by linarith only [rε,hε])

/-- The critical graph supplied by the frozen statement coincides with the
parabola on the bridge for A05. This supplies the compact neighbourhood above. -/
theorem stageRoom_of_critical {ρ : Radii} {U : Uniform} {c₀ : ℝ} {φ : ℝ → ℝ}
    (valid : U.valid) (crit : critical (A05.datum ρ c₀) U φ) :
    ∃ R > (0:ℝ), ∀ (q : Wing) (r c : ℝ) (W : ℝ → ℝ), r ∈ Ioc 0 R →
      |outward q*r*c| ≤ 1 → (∀ z ∈ Icc 0 (U.δ/r), |W z| ≤ 1/8) → StageRoom U q r c W := by
  obtain ⟨hδ,_,_,_,_,_,op,sub⟩ := valid
  apply uniform_stageRoom U hδ op
  intro x hx
  obtain ⟨zero,mem⟩ := crit.2.2 x ⟨by linarith only [hδ,hx.1],by linarith only [hδ,hx.2]⟩
  have eq : φ x = x^2 := by
    have e := congrArg Prod.fst (A05.datum_vector ρ c₀ 0 0 (x,φ x))
    change (parts _ 0 0 _).1 = _ at e
    rw [zero] at e
    dsimp only at e
    linarith only [e]
  exact sub (eq ▸ mem)

end
end RKPilot.SmallStep.CoupledTransport.SelectedWing

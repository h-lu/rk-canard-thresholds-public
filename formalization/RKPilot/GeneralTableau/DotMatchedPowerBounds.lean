module
public import RKPilot.GeneralTableau.DotMatchedExitEstimate

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- A finite power of a common radius-dependent majorant. The power
is tracked through a single local cell comparison. -/
structure CellScale where
  M : ℝ
  h : ℝ
  two : 2 ≤ M
  pos : 0 < h
  small : h ≤ 1

namespace CellScale
variable (g : CellScale)

theorem one : 1 ≤ g.M := by linarith only [g.two]
theorem mp : 0 < g.M := zero_lt_one.trans_le g.one
theorem p (n : ℕ) : 0 < g.M^n := pow_pos g.mp _
theorem inc {m n : ℕ} (le : m ≤ n) : g.M^m ≤ g.M^n := pow_le_pow_right₀ g.one le
theorem twice (n : ℕ) : g.M^n+g.M^n ≤ g.M^(n+1) := by
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left g.two (g.p n).le]
theorem plus (m n : ℕ) : g.M^m+g.M^n ≤ g.M^(m+n+1) :=
  (add_le_add (g.inc (show m ≤ m+n by omega)) (g.inc (show n ≤ m+n by omega))).trans (g.twice _)

structure Near {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x y : E) : Prop where
  left : ‖x‖ ≤ g.M^n
  right : ‖y‖ ≤ g.M^n
  err : ‖x-y‖ ≤ g.M^n*g.h

variable {g} {i j n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z u v : E}

theorem same (g : CellScale) (hx : ‖x‖ ≤ g.M^i) : g.Near i x x :=
  ⟨hx,hx,by rw [sub_self,norm_zero]; exact mul_nonneg (g.p _).le g.pos.le⟩

theorem unitBound (g : CellScale) {t : ℝ} (ht : |t| ≤ 1) : g.Near 0 t t :=
  g.same (by rw [pow_zero,Real.norm_eq_abs]; exact ht)

theorem bounded (g : CellScale) (hx : ‖x‖ ≤ g.M) : g.Near 1 x x := g.same (by rwa [pow_one])

namespace Near

theorem weaken (h : g.Near i x y) (le : i ≤ n) : g.Near n x y :=
  ⟨h.left.trans (g.inc le),h.right.trans (g.inc le),
    h.err.trans (mul_le_mul_of_nonneg_right (g.inc le) g.pos.le)⟩

theorem symm (h : g.Near i x y) : g.Near i y x := ⟨h.right,h.left,by rw [norm_sub_rev]; exact h.err⟩

theorem trans (h : g.Near i x y) (k : g.Near j y z) : g.Near (i+j+1) x z :=
  ⟨h.left.trans (g.inc (by omega)),k.right.trans (g.inc (by omega)),
    (norm_sub_le_norm_sub_add_norm_sub x y z).trans ((add_le_add h.err k.err).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (g.plus ..) g.pos.le))⟩

theorem replace (h : g.Near i x y) (e : ‖z-x‖ ≤ g.M^j*g.h) : g.Near (j+i+1) z y := by
  refine ⟨?_,h.right.trans (g.inc (by omega)),?_⟩
  · exact (norm_le_norm_sub_add z x).trans ((add_le_add
      (e.trans (mul_le_of_le_one_right (g.p _).le g.small)) h.left).trans (g.plus ..))
  · exact (norm_sub_le_norm_sub_add_norm_sub z x y).trans ((add_le_add e h.err).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (g.plus ..) g.pos.le))

theorem add (h : g.Near i x y) (k : g.Near j u v) : g.Near (i+j+1) (x+u) (y+v) := by
  refine ⟨(norm_add_le ..).trans ((add_le_add h.left k.left).trans (g.plus ..)),
    (norm_add_le ..).trans ((add_le_add h.right k.right).trans (g.plus ..)),?_⟩
  rw [show x+u-(y+v)=x-y+(u-v) by abel]
  exact (norm_add_le ..).trans ((add_le_add h.err k.err).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (g.plus ..) g.pos.le))

theorem neg (h : g.Near i x y) : g.Near i (-x) (-y) :=
  ⟨by rw [norm_neg]; exact h.left,by rw [norm_neg]; exact h.right,
    by rw [show -x- -y=-(x-y) by abel,norm_neg]; exact h.err⟩

theorem sub (h : g.Near i x y) (k : g.Near j u v) : g.Near (i+j+1) (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem bi {I : Type*} [NormedAddCommGroup I] {a b : F} {op : E → F → I}
    (h : g.Near i x y) (k : g.Near j a b)
    (e : op x a-op y b=op (x-y) a+op y (a-b))
    (bd : ∀ p q, ‖op p q‖ ≤ ‖p‖*‖q‖) : g.Near (i+j+1) (op x a) (op y b) := by
  have lim := g.inc (show i+j ≤ i+j+1 by omega)
  rw [pow_add] at lim
  refine ⟨(bd x a).trans ((mul_le_mul h.left k.left (norm_nonneg _) (g.p _).le).trans lim),
    (bd y b).trans ((mul_le_mul h.right k.right (norm_nonneg _) (g.p _).le).trans lim),?_⟩
  rw [e]
  have a' := (bd (x-y) a).trans (mul_le_mul h.err k.left (norm_nonneg _)
    (mul_nonneg (g.p _).le g.pos.le))
  have b' := (bd y (a-b)).trans (mul_le_mul h.right k.err (norm_nonneg _) (g.p _).le)
  refine (norm_add_le ..).trans ((add_le_add a' b').trans ?_)
  have r := mul_le_mul_of_nonneg_right (g.twice (i+j)) g.pos.le
  rw [pow_add g.M i j] at r
  exact le_trans (by apply le_of_eq; ring) r

theorem mul {a b c d : ℝ} (h : g.Near i a b) (k : g.Near j c d) :
    g.Near (i+j+1) (a*c) (b*d) :=
  h.bi (op := (·*·)) k (by ring) norm_mul_le

theorem smul [NormedSpace ℝ E] {a b : ℝ} (h : g.Near i a b) (k : g.Near j x y) :
    g.Near (i+j+1) (a • x) (b • y) :=
  h.bi (op := (· • ·)) k (by rw [sub_smul,smul_sub]; abel) norm_smul_le

theorem run [NormedSpace ℝ E] [NormedSpace ℝ F] {a b : E →L[ℝ] F}
    (h : g.Near i a b) (k : g.Near j x y) : g.Near (i+j+1) (a x) (b y) :=
  h.bi (op := fun (a : E →L[ℝ] F) x => a x) k
    (by rw [sub_apply,map_sub]; abel) (fun a => a.le_opNorm)

theorem fst {a b : Plane} (h : g.Near i a b) : g.Near i a.1 b.1 :=
  ⟨(norm_fst_le _).trans h.left,(norm_fst_le _).trans h.right,(norm_fst_le _).trans h.err⟩

theorem snd {a b : Plane} (h : g.Near i a b) : g.Near i a.2 b.2 :=
  ⟨(norm_snd_le _).trans h.left,(norm_snd_le _).trans h.right,(norm_snd_le _).trans h.err⟩

theorem inv {a b : ℝ} (h : g.Near i a b) (ap : 0 < a) (bp : 0 < b)
    (al : a⁻¹ ≤ g.M) (bl : b⁻¹ ≤ g.M) : g.Near (i+2) a⁻¹ b⁻¹ := by
  have bound : g.M ≤ g.M^(i+2) := by simpa using g.inc (show 1 ≤ i+2 by omega)
  refine ⟨by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap)]; exact al.trans bound,
    by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr bp)]; exact bl.trans bound,?_⟩
  rw [Real.norm_eq_abs,show a⁻¹-b⁻¹=(b-a)*a⁻¹*b⁻¹ by field_simp,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr ap),abs_of_pos (inv_pos.mpr bp)]
  have ah := (inv_pos.mpr ap).le
  exact (mul_le_mul (mul_le_mul (show |b-a| ≤ g.M^i*g.h from h.symm.err) al ah
    (mul_nonneg (g.p i).le g.pos.le)) bl (inv_pos.mpr bp).le
      (mul_nonneg (mul_nonneg (g.p i).le g.pos.le) g.mp.le)).trans_eq (by rw [pow_add]; ring)

end Near
end CellScale

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

module
public import RKPilot.GeneralTableau.AdmissionMapStages
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.BridgeGlueMesh

/-! Strict speed slack at a positive source of the retained tube.
This is an ambient Taylor estimate for the analytic physical field,
followed by consistency of the original simultaneous stage rows. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Metric Physical ActualInnerTube BridgeDetuning
open scoped ContDiff
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}

/-- The fast-rate and full-vector bounds at any positive tube source
with the stated room. The quadratic remainder is in the joint
physical state and parameter variables. -/
theorem positive_tube_rate {b K η D N δ M W ν L : ℝ} {p : Plane}
    (box : FieldBox Ω ρ G b K η) (hj : J ∈ G)
    (Dp : 0 ≤ D) (N1 : 1 ≤ N) (M0 : 0 ≤ M)
    (reg : ∀ z, ‖z‖ ≤ b → ContDiffAt ℝ ω (physicalRates J) z)
    (lip : ∀ z u, ‖z‖ ≤ 3*b/4 → ‖u‖ ≤ 3*b/4 →
      ‖fderiv ℝ (physicalRates J) z-fderiv ℝ (physicalRates J) u‖ ≤ D*‖z-u‖)
    (ref : InnerReference.Bounds J φ δ M)
    (νpos : ν ∈ Ioc 0 1) (vp : ν ≤ b/4) (lp : |ν*L| ≤ b/4)
    (room : ‖p‖ ≤ b/4) (criticalRoom : ‖criticalPoint φ p.1‖ ≤ b/4)
    (zero : (parts J 0 0 (p.1,φ p.1)).1 = 0)
    (hx : |p.1| ≤ δ) (nx : p.1 ≠ 0)
    (width : |L| ≤ W) (height : M*(1+W)+1/64 ≤ N) (detuning : W ≤ N)
    (tube : |excess J φ ν L p| ≤ 1/64) (small : D*N^2*ν ≤ 1/32) :
    ‖vector J ν (ν*L) p‖ ≤ K*N*ν ∧
      (3/16 : ℝ)*ν ≤ (vector J ν (ν*L) p).1 ∧
      (vector J ν (ν*L) p).1 ≤ (33/16 : ℝ)*ν := by
  let z : Plane × Plane := (p,(ν,ν*L))
  let c := criticalPoint φ p.1
  let v := dividedHeight φ ν p
  let e := excess J φ ν L p
  let a : Plane × Plane := ((0,v),(1,L))
  let F := vector J ν (ν*L)
  have bp := box.radius_pos
  have K0 := zero_le_one.trans box.bound_one
  have N0 := zero_le_one.trans N1
  have ev : collarGamma J φ (p.1,L)+e=v := by dsimp [e,excess,v]; ring
  have height' : |v| ≤ N := by
    have g := (ref.height p.1 L hx nx).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl width) M0)
    rw [← ev]
    exact (abs_add_le ..).trans (by linarith only [g,tube,height])
  have an : ‖a‖ ≤ N := by
    apply norm_prod_le_iff.mpr
    refine ⟨norm_prod_le_iff.mpr ⟨by simpa [a] using N0,height'⟩,
      norm_prod_le_iff.mpr ⟨by simpa [a] using N1,width.trans detuning⟩⟩
  have zn : ‖z‖ ≤ b/4 := norm_prod_le_iff.mpr ⟨room,
    norm_prod_le_iff.mpr ⟨by simpa [z,Real.norm_eq_abs,abs_of_pos νpos.1] using vp,lp⟩⟩
  have cn : ‖c‖ ≤ b/4 := criticalRoom
  have difference : z-c=ν • a := by
    ext <;> simp [z,c,a,v,criticalPoint,dividedHeight]; field_simp [νpos.1.ne']
  have dn : ‖z-c‖ ≤ ν*N := by
    rw [difference,norm_smul,Real.norm_eq_abs,abs_of_pos νpos.1]
    exact mul_le_mul_of_nonneg_left an νpos.1.le
  have margin : ‖c‖+‖z-c‖ ≤ 3*b/4 := by
    linarith only [zn,cn,norm_sub_le z c]
  have tay := quadratic_remainder (J := J) (c := c) (p := z) Dp reg lip margin bp.le
  have rem : D*‖z-c‖^2 ≤ ν/32 := by
    calc
      _ ≤ D*(ν*N)^2 := mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith only [norm_nonneg (z-c),dn]) dn) Dp
      _ = ν*(D*N^2*ν) := by ring
      _ ≤ ν/32 := by linarith only [mul_le_mul_of_nonneg_left small νpos.1.le]
  have fastErr := (norm_fst_le _).trans (tay.trans rem)
  change |(parts J ν (ν*L) p).1-(parts J 0 0 (p.1,φ p.1)).1-
    (fderiv ℝ (physicalRates J) c (z-c)).1| ≤ ν/32 at fastErr
  rw [zero,sub_zero,difference,map_smul,Prod.smul_fst,smul_eq_mul] at fastErr
  change |(F p).1-ν*criticalFast J φ (p.1,L) v| ≤ ν/32 at fastErr
  have speed := ref.fast p.1 L e hx nx
  rw [ev] at speed
  have q := ref.speed p.1 hx nx
  have cabs : |InnerReference.transverse J φ p.1| ≤ 2 :=
    abs_le.mpr ⟨(ref.vertical p.1 hx).1,by linarith only [(ref.vertical p.1 hx).2]⟩
  have perturb : |InnerReference.transverse J φ p.1*e| ≤ 1/32 := by
    rw [abs_mul]
    exact (mul_le_mul cabs tube (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have fast := abs_le.mp fastErr
  rw [speed] at fast
  have fastLo : 3/16*ν ≤ (F p).1 := by
    nlinarith only [fast.1,mul_le_mul_of_nonneg_left q.1 νpos.1.le,
      mul_le_mul_of_nonneg_left (abs_le.mp perturb).1 νpos.1.le]
  have fastHi : (F p).1 ≤ 33/16*ν := by
    nlinarith only [fast.2,mul_le_mul_of_nonneg_left q.2 νpos.1.le,
      mul_le_mul_of_nonneg_left (abs_le.mp perturb).2 νpos.1.le]
  have rf := rates_secant box hj (zn.trans (by linarith)) (cn.trans (by linarith))
  have fb := (norm_fst_le _).trans (rf.trans (mul_le_mul_of_nonneg_left dn K0))
  change |(F p).1-(parts J 0 0 (p.1,φ p.1)).1| ≤ K*(ν*N) at fb
  rw [zero,sub_zero] at fb
  have slow := (norm_snd_le _).trans (box.bounded J hj p ν (ν*L)
    (coords_le (room.trans (by linarith)) (by rw [abs_of_pos νpos.1]; linarith only [vp,bp])
      (lp.trans (by linarith))))
  have slow' : |(F p).2| ≤ K*N*ν := by
    change |ν*(parts J ν (ν*L) p).2| ≤ _
    rw [abs_mul,abs_of_pos νpos.1]
    calc
      _ ≤ ν*K := mul_le_mul_of_nonneg_left slow νpos.1.le
      _ ≤ ν*(K*N) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right K0 N1) νpos.1.le
      _ = _ := by ring
  exact ⟨norm_prod_le_iff.mpr ⟨fb.trans_eq (by ring),slow'⟩,fastLo,fastHi⟩

variable {n : ℕ} {T : Table n} {V : Plane → Plane}

/-- The strict slack in the drift of a positive tube edge. For the
clipped last cell we will use a secant perturbation of this inequality
rather than assume another positive-source tube certificate there. -/
theorem positive_tube_branch_drift {d h B K ν N σ : ℝ} {p q : Plane}
    (box : AdmissionStageBox T V d h B K) (hp : 0 < h) (νp : 0 < ν)
    (sign : |σ| = 1) (one : ∑ i, T.2.1 i = 1)
    (rates : ‖V p‖ ≤ K*N*ν ∧ 3/16*ν ≤ (V p).1 ∧ (V p).1 ≤ 33/16*ν)
    (small : 2*B^2*K*h*(K*N) ≤ 1/32)
    (br : branch T V (ball 0 d) σ h p q) :
    σ*(q.1-p.1) ∈ Icc (h*ν/8) (9/4*(h*ν)) := by
  have sigSq : σ*σ=1 := by
    have s := congrArg (fun t : ℝ => t^2) sign
    rw [sq_abs] at s
    nlinarith only [s]
  have err := continued_endpoint_error br hp.le box.rows box.weights one
    (zero_le_one.trans box.field_bound) (by rw [box.time_bound sign]; exact box.contraction) box.lipschitz
  have e : ‖q-p-(σ*h) • V p‖ ≤ h*ν/32 := by
    calc
      _ ≤ 2*B^2*K*(σ*h)^2*‖V p‖ := err
      _ ≤ 2*B^2*K*(σ*h)^2*(K*N*ν) :=
        mul_le_mul_of_nonneg_left rates.1 (by have := box.field_bound; positivity)
      _ = h*ν*(2*B^2*K*h*(K*N)) := by
        rw [mul_pow,show σ^2=1 by linarith only [sigSq],one_mul]
        ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left small (mul_nonneg hp.le νp.le)]
  have f := (norm_fst_le _).trans e
  change |q.1-p.1-σ*h*(V p).1|≤h*ν/32 at f
  have eq : σ*(q.1-p.1-σ*h*(V p).1)=σ*(q.1-p.1)-h*(V p).1 := by
    calc
      _ = σ*(q.1-p.1)-(σ*σ)*h*(V p).1 := by ring
      _ = _ := by rw [sigSq,one_mul]
  have ff : |σ*(q.1-p.1)-h*(V p).1| ≤ h*ν/32 := by
    rw [← eq,abs_mul,sign,one_mul]
    exact f
  exact ⟨by nlinarith only [(abs_le.mp ff).1,mul_le_mul_of_nonneg_left rates.2.1 hp.le,mul_nonneg hp.le νp.le],
    by nlinarith only [(abs_le.mp ff).2,mul_le_mul_of_nonneg_left rates.2.2 hp.le,mul_nonneg hp.le νp.le]⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

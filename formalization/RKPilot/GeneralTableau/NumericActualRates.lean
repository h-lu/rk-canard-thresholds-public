module
public import RKPilot.GeneralTableau.NumericScaledField
public import RKPilot.GeneralTableau.FlowMatchingInterface
public import RKPilot.GeneralTableau.FlowCoreJets
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.BridgeGlueMesh
import all RKPilot.GeneralTableau.ActualCollar

/-! Recover drift and physical room at the actual numerical height
from the contained outward branch. No assumption of a numerical root
or of flow-minus-RK closeness is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
open scoped ContDiff
noncomputable section

/-- These are independent upper-step tests; they involve no inverse
power of the fold radius. -/
structure StepSmall (B K h : ℝ) : Prop where
  positive : 0 < h
  upper : h ≤ 1
  contraction : h*B*K ≤ 1/2
  first : 2*B^2*K*h ≤ 1/2
  accuracy : 2*B^2*K*h*(6+3*K) ≤ 1/16

theorem stepSmall_of_upper {B K h : ℝ} (B1 : 1 ≤ B) (K1 : 1 ≤ K)
    (hp : 0 < h) (h1 : h ≤ 1/(64*B^2*K*(10+4*K))) : StepSmall B K h := by
  have bp : 0 < B := zero_lt_one.trans_le B1
  have kp : 0 < K := zero_lt_one.trans_le K1
  have cap := (le_div_iff₀ (by positivity : 0 < 64*B^2*K*(10+4*K))).mp h1
  have e : 2*B^2*K*h*(10+4*K) ≤ 1/32 := by nlinarith only [cap]
  have c : 2*B^2*K*h ≤ 1/32 := by
    have b := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 10+4*K by linarith)
      (show 0 ≤ 2*B^2*K*h by positivity)
    nlinarith only [e,b]
  have b2 : B ≤ B^2 := by nlinarith only [mul_le_mul_of_nonneg_left B1 bp.le]
  have d : h*B*K ≤ 1/32 := by
    have b := mul_le_mul_of_nonneg_right b2 (mul_nonneg kp.le hp.le)
    nlinarith only [c,b,mul_nonneg (mul_nonneg hp.le (sq_nonneg B)) kp.le]
  have u : h ≤ 1 := by
    have b := mul_le_mul B1 K1 (by norm_num) bp.le
    have hh := mul_le_mul_of_nonneg_left b hp.le
    nlinarith only [d,hh]
  have ee := mul_le_mul_of_nonneg_left (show 6+3*K ≤ 10+4*K by linarith)
    (show 0 ≤ 2*B^2*K*h by positivity)
  exact ⟨hp,u,by linarith,by linarith,by linarith only [e,ee]⟩

/-- The endpoint mesh bounds recover the fast rate before there is any
comparison to the continuous trajectory. -/
theorem fast_from_mesh {r h K B f v : ℝ} (rp : 0 < r) (K0 : 0 ≤ K) (_B0 : 0 ≤ B)
    (small : StepSmall B K h) (vm : v ∈ Icc (r^2/8) (3*r^2))
    (err : |v-f| ≤ 2*B^2*K*h*(|f|+K*r^2)) :
    f ∈ Icc (r^2/16) (4*r^2) := by
  let e := 2*B^2*K*h
  have e0 : 0 ≤ e := by have := small.positive; dsimp [e]; positivity
  have v0 : 0 ≤ v := (by positivity : 0 ≤ r^2/8).trans vm.1
  have eb : e ≤ 1/2 := small.first
  have fb : |f| ≤ (6+2*K)*r^2 := by
    have b := abs_sub_le f v 0
    rw [sub_zero,sub_zero,abs_sub_comm f v,abs_of_nonneg v0] at b
    change |v-f| ≤ e*(|f|+K*r^2) at err
    nlinarith only [b,err,vm.2,mul_le_mul_of_nonneg_right eb (abs_nonneg f),
      mul_le_mul_of_nonneg_right eb (mul_nonneg K0 (sq_nonneg r)),mul_nonneg K0 (sq_nonneg r)]
  have er : |v-f| ≤ r^2/16 := by
    refine err.trans ?_
    have b : |f|+K*r^2 ≤ (6+3*K)*r^2 := by linarith only [fb]
    have d := mul_le_mul_of_nonneg_left b e0
    have a := mul_le_mul_of_nonneg_right small.accuracy (sq_nonneg r)
    change e*(|f|+K*r^2) ≤ _
    change e*(6+3*K)*r^2 ≤ _ at a
    nlinarith only [d,a]
  exact ⟨by linarith only [(abs_le.mp er).2,vm.1],by linarith only [(abs_le.mp er).1,vm.2,sq_nonneg r]⟩

theorem outward_table {n : ℕ} {T : Table n} {B : ℝ} (ord : orderTwo T)
    (row : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B)
    (wt : ∑ i, |T.2.1 i| ≤ B) (w : Wing) :
    let Q := inverseTable (oriented T w)
    orderTwo Q ∧ A06.RowBound Q.1 B ∧ ∑ i, |Q.2.1 i| ≤ B := by
  cases w
  · exact ⟨(Cubic.inverse_coordinates ord).1,inv,wt⟩
  · simpa only [oriented,twice_inverse] using ⟨ord,row,wt⟩

theorem actual_branch_fast_band {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)}
    {T : Table n} {J : Data ρ} {w : Wing} {r h L b K η B d z z' : ℝ} {p q : Plane}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G)
    (rp : 0 < r) (r1 : r ≤ 1) (η0 : 0 ≤ η) (B0 : 0 ≤ B)
    (small : StepSmall B K h) (db : d ≤ b) (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b)
    (room : ‖p‖ ≤ d) (row : A06.RowBound T.1 B) (ord : orderTwo T)
    (wt : ∑ i, |T.2.1 i| ≤ B)
    (br : branch T (vector J (r^2) (r^2*L)) (ball 0 d) (outward w) h p q)
    (x : p.1 = outward w*(r*z)) (x' : q.1 = outward w*(r*z'))
    (mesh : z'-z ∈ Icc (h*r/8) (3*(h*r))) :
    (parts J (r^2) (r^2*L) p).1 ∈ Icc (r^2/16) (4*r^2) := by
  let V := vector J (r^2) (r^2*L)
  let f := (parts J (r^2) (r^2*L) p).1
  have K0 := zero_le_one.trans box.bound_one
  have ν1 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have slice := field_slice hΩ hn box η0 hj ⟨sq_nonneg r,ν1⟩ ep lp
  have hp := small.positive
  have sign := outward_abs w
  have τ : |outward w*h| = h := by rw [abs_mul,sign,abs_of_pos hp,one_mul]
  have error := continued_endpoint_error br hp.le row wt ord.2.1 K0
    (by rw [τ]; exact small.contraction)
    (fun s t hs ht => slice.lip s t (hs.trans db) (ht.trans db))
  have normV : ‖V p‖ ≤ |f|+K*r^2 := by
    have slow := (norm_snd_le _).trans (box.bounded J hj p (r^2) (r^2*L)
      (coords_le (room.trans db) (by simpa [abs_of_nonneg (sq_nonneg r)] using ep) lp))
    change |(parts J (r^2) (r^2*L) p).2| ≤ K at slow
    rw [norm_prod_le_iff]
    refine ⟨le_add_of_nonneg_right (mul_nonneg K0 (sq_nonneg r)),?_⟩
    change |r^2*(parts J (r^2) (r^2*L) p).2| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left slow (sq_nonneg r)).trans (by nlinarith only [abs_nonneg f])
  have fst := (norm_fst_le _).trans error
  change |q.1-p.1-outward w*h*f| ≤ _ at fst
  rw [x,x',show outward w*(r*z')-outward w*(r*z)-outward w*h*f =
    outward w*(r*(z'-z)-h*f) by ring,abs_mul,sign,one_mul,
    show (outward w*h)^2 = h^2 by rw [← sq_abs,τ]] at fst
  let v := r*(z'-z)/h
  have vmesh : v ∈ Icc (r^2/8) (3*r^2) := by
    refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left mesh.1 rp.le]
    · nlinarith only [mul_le_mul_of_nonneg_left mesh.2 rp.le]
  have e : |v-f| ≤ 2*B^2*K*h*(|f|+K*r^2) := by
    have eq : r*(z'-z)-h*f = h*(v-f) := by dsimp [v]; field_simp [hp.ne']
    rw [eq,abs_mul,abs_of_pos hp] at fst
    apply le_of_mul_le_mul_left (a := h) _ hp
    exact (fst.trans (mul_le_mul_of_nonneg_left normV (by positivity))).trans_eq (by ring)
  exact fast_from_mesh rp K0 B0 small vmesh e

def pointTubeBudget (U : Uniform) : ℝ := 8+2*(1+detuningWidth U)
def pointSizeBudget (U : Uniform) (K : ℝ) : ℝ := 2+2*K+pointTubeBudget U+detuningWidth U

/-- The critical-curve value bound here requires only the actual
critical equation and the transverse field estimate. -/
theorem critical_size {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {b K : ℝ}
    (box : FieldBox Ω ρ G b K (1/128)) (hj : J ∈ G)
    {x : ℝ} (room : ‖((x,φ x):Plane)‖ ≤ b) (zero : (parts J 0 0 (x,φ x)).1 = 0) :
    |φ x| ≤ 2*K*|x| := by
  have ap := box.radius_pos
  have kp := zero_le_one.trans box.bound_one
  have xa : |x| ≤ b := (norm_fst_le ((x,φ x):Plane)).trans room
  have ca : ‖coords (x,φ x) 0 0‖ ≤ b := coords_le room (by simpa using ap.le) (by simpa using ap.le)
  have px : ‖((x,0):Plane)‖ ≤ b := norm_prod_le_iff.mpr ⟨xa,by simpa using ap.le⟩
  have cx : ‖coords (x,0) 0 0‖ ≤ b := coords_le px (by simpa using ap.le) (by simpa using ap.le)
  have c0 : ‖coords (0,0) 0 0‖ ≤ b := coords_le (by simpa using ap.le)
      (by simpa using ap.le) (by simpa using ap.le)
  have fx := (norm_fst_le _).trans (box.lipschitz J hj (x,0) (0,0) 0 0 0 0 cx c0)
  change |(parts J 0 0 (x,0)).1-(parts J 0 0 (0,0)).1| ≤ _ at fx
  rw [box.origin J hj,sub_zero] at fx
  have normx : ‖coords (x,0) 0 0-coords (0,0) 0 0‖ ≤ |x| := by
    rw [coords_sub]
    simp only [sub_zero]
    apply coords_le
    · rw [show ((x,0):Plane)-(0,0) = (x,0) by simp]
      change max |x| |(0:ℝ)| ≤ |x|
      rw [abs_zero,max_eq_left (abs_nonneg _)]
    · simp
    · simp
  have fsize := fx.trans (mul_le_mul_of_nonneg_left normx kp)
  have h := box.transverse J hj (x,φ x) (x,0) 0 0 0 0 rfl ca cx
  rw [zero,add_zero,zero_add] at h
  have normy : ‖coords (x,φ x) 0 0-coords (x,0) 0 0‖ ≤ |φ x| := by
    rw [coords_sub]
    simp only [sub_zero]
    apply coords_le
    · change max |x-x| |φ x-0| ≤ _
      rw [sub_self,sub_zero,abs_zero,max_eq_right (abs_nonneg _)]
    · simp
    · simp
  have b := h.trans (mul_le_mul_of_nonneg_left normy (by norm_num : 0 ≤ (1/128:ℝ)))
  have tri := abs_sub_le (φ x) (parts J 0 0 (x,0)).1 0
  rw [sub_zero,sub_zero] at tri
  change |φ x-(parts J 0 0 (x,0)).1| ≤ (1/128:ℝ)*|φ x| at b
  nlinarith only [tri,b,fsize,abs_nonneg (φ x)]

/-- A point with actual bounded drift (on either selected graph) lies
in a divided slow tube. The norm estimate used in the inner Jacobian
bound retains the physical size r(1+z). -/
theorem actual_point_tube {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {b K r L z : ℝ} {w : Wing} {q : Plane}
    (box : FieldBox Ω ρ G b K (1/128)) (hj : J ∈ G)
    (rp : 0 < r) (r1 : r ≤ 1) (hl : L ∈ Icc U.Llo U.Lhi) (z0 : 0 ≤ z)
    (x : q.1 = outward w*(r*z))
    (room : ‖q‖ ≤ b) (critroom : ‖((q.1,φ q.1):Plane)‖ ≤ b)
    (critzero : (parts J 0 0 (q.1,φ q.1)).1 = 0)
    (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b)
    (fast : |(parts J (r^2) (r^2*L) q).1| ≤ 4*r^2) :
    |q.2-φ q.1| ≤ pointTubeBudget U*r^2 ∧
      ‖((q,(r^2,r^2*L)):Plane × Plane)‖ ≤ r*(pointSizeBudget U K*(1+z)) := by
  let c : Plane := (q.1,φ q.1)
  let W := detuningWidth U
  let f := (parts J (r^2) (r^2*L) q).1
  have W0 := detuningWidth_nonneg U
  have T0 : 0 ≤ pointTubeBudget U := by unfold pointTubeBudget; positivity
  have K0 := zero_le_one.trans box.bound_one
  have P0 : 0 ≤ pointSizeBudget U K := by unfold pointSizeBudget; positivity
  have qb := coords_le room (show |r^2| ≤ b by simpa [abs_of_nonneg (sq_nonneg r)] using ep) lp
  have cb : ‖coords c 0 0‖ ≤ b := coords_le critroom (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le)
  have dist : ‖coords q (r^2) (r^2*L)-coords c 0 0‖ ≤ |q.2-φ q.1|+r^2*(1+W) := by
    rw [coords_sub]
    simp only [sub_zero]
    apply coords_le
    · change max |q.1-q.1| |q.2-φ q.1| ≤ _
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_nonneg (sq_nonneg r)]
      nlinarith only [abs_nonneg (q.2-φ q.1),mul_nonneg (sq_nonneg r) W0]
    · rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      have e := mul_le_mul_of_nonneg_left (detuning_le_width hl) (sq_nonneg r)
      nlinarith only [e,abs_nonneg (q.2-φ q.1),sq_nonneg r]
  have e := (box.transverse J hj q c (r^2) 0 (r^2*L) 0 rfl qb cb).trans
    (mul_le_mul_of_nonneg_left dist (by norm_num : (0:ℝ) ≤ 1/128))
  rw [critzero,add_zero] at e
  change |q.2+f-φ q.1| ≤ _ at e
  have tri := abs_sub_le q.2 (q.2+f) (φ q.1)
  rw [show q.2-(q.2+f) = -f by ring,abs_neg] at tri
  have tube : |q.2-φ q.1| ≤ pointTubeBudget U*r^2 := by
    unfold pointTubeBudget
    nlinarith only [tri,e,fast,mul_nonneg (sq_nonneg r) (show 0 ≤ 1+W by positivity)]
  have xs : |q.1| = r*z := by rw [x,abs_mul,outward_abs,one_mul,abs_of_nonneg (mul_nonneg rp.le z0)]
  have cs := critical_size box hj critroom critzero
  have yy := abs_sub_le q.2 (φ q.1) 0
  rw [sub_zero,sub_zero] at yy
  rw [xs] at cs
  have r2 : r^2 ≤ r := by nlinarith only [mul_le_of_le_one_right rp.le r1]
  let P := pointSizeBudget U K
  have p1 : 1 ≤ P := by dsimp [P,pointSizeBudget]; linarith only [K0,T0,W0]
  have pT : pointTubeBudget U ≤ P := by dsimp [P,pointSizeBudget]; linarith only [K0,W0]
  have pK : 2*K ≤ P := by dsimp [P,pointSizeBudget]; linarith only [T0,W0]
  have pW : W ≤ P := by dsimp [P,pointSizeBudget]; linarith only [K0,T0]
  have cap : r ≤ r*(P*(1+z)) := by
    have a := mul_le_mul p1 (show 1 ≤ 1+z by linarith) zero_le_one P0
    nlinarith only [mul_le_mul_of_nonneg_left a rp.le]
  refine ⟨tube,norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩⟩
  · change |q.1| ≤ _
    rw [xs]
    have a := mul_le_mul_of_nonneg_right p1 z0
    nlinarith only [mul_le_mul_of_nonneg_left a rp.le,mul_nonneg rp.le P0]
  · change |q.2| ≤ _
    have b := mul_le_mul pT r2 (sq_nonneg r) P0
    have c := mul_le_mul_of_nonneg_right pK (mul_nonneg rp.le z0)
    linarith only [yy,tube,cs,b,c,show r*(P*(1+z)) = P*r+P*(r*z) by ring]
  · change |r^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg r)]
    exact r2.trans cap
  · change |r^2*L| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have a := mul_le_mul (detuning_le_width hl) r2 (sq_nonneg r) W0
    have b := mul_le_mul_of_nonneg_right pW rp.le
    nlinarith only [a,b,mul_nonneg (mul_nonneg rp.le P0) z0]

theorem original_slow_size {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {b K L r : ℝ} (box : FieldBox Ω ρ G b K (1/128))
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (hj : J ∈ G)
    {q : Plane} (inside : ‖((q,(r^2,r^2*L)):Plane × Plane)‖ ≤ b) :
    |(parts J (r^2) (r^2*L) q).2| ≤ K*‖((q,(r^2,r^2*L)):Plane × Plane)‖ := by
  let p : Plane × Plane := (q,(r^2,r^2*L))
  have dom0 : (0:C4) ∈ disc ρ := fun i => by simpa using (hΩ i).1.trans (hΩ i).2
  have reg := physical_rates_regular hn hj (p := 0) (by
    have e : coords (0:Plane) 0 0 = (0:C4) := by ext i; fin_cases i <;> simp [coords]
    change coords (0:Plane) 0 0 ∈ disc ρ
    rw [e]; exact dom0)
  have zero := (slow_axis_jet hn hj dom0 (reg.differentiableAt (by simp))).1
  have qn := norm_prod_le_iff.mp inside
  have qb := coords_le qn.1 (show |r^2| ≤ b from (norm_prod_le_iff.mp qn.2).1)
    (show |r^2*L| ≤ b from (norm_prod_le_iff.mp qn.2).2)
  have c0 := coords_le (p := (0:Plane)) (ε := 0) (lam := 0) (by simpa using box.radius_pos.le)
    (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le)
  have e := (norm_snd_le _).trans (box.lipschitz J hj q 0 (r^2) 0 (r^2*L) 0 qb c0)
  change |(parts J (r^2) (r^2*L) q).2-(parts J 0 0 (0,0)).2| ≤ _ at e
  rw [zero,sub_zero,coords_sub] at e
  simp only [sub_zero] at e
  have co : ‖coords q (r^2) (r^2*L)‖ ≤ ‖p‖ := coords_le (norm_fst_le p)
    ((norm_fst_le p.2).trans (norm_snd_le p)) ((norm_snd_le p.2).trans (norm_snd_le p))
  exact e.trans (mul_le_mul_of_nonneg_left co (zero_le_one.trans box.bound_one))

end
end RKPilot.SmallStep.CompactFold.NumericRoot

module
public import RKPilot.GeneralTableau.MatchedCommonHermiteMixedFlow
import all RKPilot.CoupledFoldStages
import all RKPilot.FoldResidualStages
import all RKPilot.GeneralTableau.MatchedCommonHermiteStage

/-! R31. The selected implicit inner stages with varying true detuning.
The second-order derivative cancellation is obtained from the actual
stage-mode equation, with the shift constant at fixed h,r,tableau. -/
@[expose] public section
namespace RKPilot.SmallStep.FoldResidual
open Set Filter Metric A06
open scoped Topology ContDiff BigOperators
noncomputable section

variable {n : ℕ}

/-- Unlike the fixed-l stage regularity, this is joint regularity with
the actual affine detuning supplied as an input. The IFT germ is
identified with the same selected coupled fixed rows. -/
theorem selected_joint_detuning_smooth {A : Matrix (Fin n) (Fin n) ℝ}
    {B k : ℝ} {p : ℝ×Params} (B0 : 0≤B) (rows : RowBound A B)
    (hl : |p.1|<1) (hp : p.2∈domain B k) :
    ContDiffAt ℝ ω (fun q : ℝ×Params=>selected A k q.1 q.2) p := by
  let G := fun a : (ℝ×Params)×Blocks n=>a.2-update A k a.1.1 a.1.2 a.2
  let X := selected A k p.1 p.2
  obtain ⟨bound,fixed,_⟩ := selected_spec B0 rows hl.le hp
  have inside : ‖X‖<1 := by change ‖X‖≤size B p.2.1 (2*p.2.2.1+k)*3 at bound; linarith only [bound,hp.1]
  obtain ⟨J,hJ,_⟩ := stage_inverse (l:=p.1) B0 rows hp inside
  have reg : ContDiff ℝ ω G := by unfold G update coupling excess; fun_prop
  have hf := reg.contDiffAt (x:=(p,X))
  have ins : HasFDerivAt (fun v : Blocks n=>(p,v)) (.inr ℝ (ℝ×Params) (Blocks n)) X :=
    (hasFDerivAt_const p X).prodMk (hasFDerivAt_id X)
  have part := (hf.differentiableAt (by decide)).hasFDerivAt.comp X ins
  have inv : ((fderiv ℝ G (p,X)).comp (.inr ℝ (ℝ×Params) (Blocks n))).IsInvertible :=
    ⟨J,hJ.unique part⟩
  let g := hf.implicitFunction (by decide) inv
  have hg : ContDiffAt ℝ ω g p := hf.contDiffAt_implicitFunction (by decide) inv
  have hg0 : g p=X := hf.implicitFunction_apply_self (by decide) inv
  have near : ∀ᶠ q in 𝓝 p, ‖g q‖<1 :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (hg0 ▸ inside)
  have lnear : ∀ᶠ q : ℝ×Params in 𝓝 p, |q.1|<1 :=
    (continuous_fst.abs.continuousAt.eventually_lt continuousAt_const hl)
  have pnear : ∀ᶠ q : ℝ×Params in 𝓝 p, q.2∈domain B k :=
    continuous_snd.continuousAt.tendsto.eventually ((domain_open B k).mem_nhds hp)
  apply hg.congr_of_eventuallyEq
  filter_upwards [pnear,lnear,near,hf.eventually_apply_implicitFunction (by decide) inv] with q hq hL hgq heq
  have zero : G (p,X)=0 := sub_eq_zero.mpr fixed.symm
  change G (q,g q)=G (p,X) at heq
  exact ((selected_spec B0 rows hL.le hq).2.2 (g q) (mem_stageBall.mpr hgq.le)
    (sub_eq_zero.mp (heq.trans zero)).symm).symm

def movingStageMode (T : Table n) (t : ℝ) (x v ell : ℝ→ℝ) (l : ℝ) : Vec n :=
  let W := v l+shift T*t^2
  let S := selected T.1 0 (ell l) (t,x l,W)
  fun i=>v l-excess W S i

set_option maxHeartbeats 3000000 in
/-- The exact differentiated stage-mode equation. Both output rates
are differentiated afterwards as continuous linear functionals of this
same D. The term dD is not a derivative obtained from a pointwise rate
estimate. -/
theorem moving_stage_mode_differential {T : Table n} {I : Set ℝ} {L t B vx vv vl : ℝ}
    {x v ell : ℝ→ℝ} (o : orderTwo T) (B0 : 0≤B) (rows : RowBound T.1 B)
    (hl : |ell L|<1) (dom : (t,x L,v L+shift T*t^2)∈domain B 0)
    (uid : UniqueDiffWithinAt ℝ I L)
    (dx : HasDerivWithinAt x vx I L) (dv : HasDerivWithinAt v vv I L)
    (dl : HasDerivWithinAt ell vl I L) :
    let D := movingStageMode T t x v ell
    let a := 1/2-v L
    let A := row T.1
    let c := T.2.2
    let m := 2*x L
    let dd := vl-2*vx*v L-m*vv
    ∃ Dd : Vec n, HasDerivWithinAt D Dd I L ∧
      Dd=(t*dd) • c+(t*(2*vx)) • A (D L)+(t*m) • A Dd+
        t^2 • ((-2*a*vv) • (c*c)+vv • A c+(-2*vv) • (c*A (D L))+
          (2*a) • (c*A Dd)+A Dd*A (D L)+A (D L)*A Dd-A (A Dd)) := by
  let D := movingStageMode T t x v ell
  let a := fun l=>1/2-v l
  let A := row T.1
  let c := T.2.2
  let m := fun l=>2*x l
  let d := fun l=>ell l-m l*v l
  let dd := vl-2*vx*v L-m L*vv
  let P : ℝ→ℝ×Params := fun l=>(ell l,t,x l,v l+shift T*t^2)
  let S := fun l=>selected T.1 0 (ell l) (t,x l,v l+shift T*t^2)
  have hP : HasDerivWithinAt P (vl,(0,vx,vv)) I L :=
    dl.prodMk ((hasDerivWithinAt_const L I t).prodMk (dx.prodMk (dv.add_const (shift T*t^2))))
  have reg := selected_joint_detuning_smooth (p:=P L) B0 rows hl dom
  have dS := (reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt L hP
  have Sd : DifferentiableWithinAt ℝ S I L := dS.differentiableWithinAt
  have defD : D=fun l=>(S l).1*(S l).1-(S l).2-(shift T*t^2) • (1:Vec n) := by
    funext l i
    change v l-(v l+shift T*t^2-((S l).1 i)^2+(S l).2 i)=_
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    ring
  have DD : DifferentiableWithinAt ℝ D I L := defD ▸ ((Sd.fst.mul Sd.fst).sub Sd.snd).sub_const _
  let Dd := derivWithin D I L
  have hD : HasDerivWithinAt D Dd I L := DD.hasDerivWithinAt
  have aD : HasDerivWithinAt a (-vv) I L := dv.const_sub (1/2)
  have mD : HasDerivWithinAt m (2*vx) I L := dx.const_mul 2
  have dD : HasDerivWithinAt d dd I L := by
    convert dl.sub (mD.mul dv) using 1; unfold dd; ring
  have AD : HasDerivWithinAt (fun l=>A (D l)) (A Dd) I L :=
    A.hasFDerivAt.comp_hasDerivWithinAt L hD
  let E := fun l=>higher T (a l) (v l) (D l)
  let Ed := (-2*a L*vv) • (c*c)+vv • A c+(-2*vv) • (c*A (D L))+
      (2*a L) • (c*A Dd)+A Dd*A (D L)+A (D L)*A Dd-A (A Dd)
  have cD : HasDerivWithinAt (fun l=>c*A (D l)) (c*A Dd) I L := by
    convert (hasDerivWithinAt_const L I c).mul AD using 1
    simp
  have eD : HasDerivWithinAt E Ed I L := by
    have t₁ := ((aD.pow 2).sub_const (1/4)).smul_const (c*c)
    have t₂ := dv.smul_const (A c)
    have t₃ := (aD.const_mul 2).smul cD
    have t₄ := AD.mul AD
    have t₅ := A.hasFDerivAt.comp_hasDerivWithinAt L AD
    convert (((t₁.add t₂).add t₃).add t₄).sub t₅ using 1
    · rfl
    · unfold Ed
      simp only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
      rw [show (2:ℝ)*a L*(-vv)=-2*a L*vv by ring,show (2:ℝ)*(-vv)=-2*vv by ring]
      abel
  let rhs := fun l=>(t*d l) • c+t^2 • mode T+(t*m l) • A (D l)+t^2 • E l
  have rD := ((((dD.const_mul t).smul_const c).add_const (t^2 • mode T)).add
    ((mD.const_mul t).smul AD)).add (eD.const_smul (t^2))
  have rhsD : HasDerivWithinAt rhs ((t*dd) • c+(t*(2*vx)) • A (D L)+(t*m L) • A Dd+t^2 • Ed) I L := by
    convert rD using 1; abel
  have nl : ∀ᶠ l in 𝓝[I] L, |ell l|<1 :=
    dl.continuousWithinAt.abs.eventually_lt continuousWithinAt_const hl
  have nd : ∀ᶠ l in 𝓝[I] L, (P l).2∈domain B 0 :=
    hP.continuousWithinAt.snd.tendsto.eventually ((domain_open B 0).mem_nhds dom)
  have law (l : ℝ) (hL : |ell l|≤1) (hdom : (P l).2∈domain B 0) : D l=rhs l := by
    have f := (selected_spec B0 rows hL hdom).2.1
    have e := (stage_equation (T:=T) o f).2
    simpa only [D,rhs,movingStageMode,a,A,c,m,d,E,add_zero] using e
  have near : D=ᶠ[𝓝[I] L] rhs := by
    filter_upwards [nl,nd] with l nl nd
    exact law l nl.le nd
  have val : D L=rhs L := law L hl.le dom
  have id := (rhsD.congr_of_eventuallyEq near val).derivWithin uid
  exact ⟨Dd,hD,id⟩

set_option maxHeartbeats 5000000 in
/-- Mixed Taylor rates for the actual signed implicit step. The speed
rate derivative has its linear-in-step coefficient subtracted before
estimating it; this is the cancellation needed in the total residual.
The common velocity bound E will have scale r times a polynomial of
the actual retained inverse-source radius. -/
theorem moving_shifted_output_mixed_rates {T : Table n} {I : Set ℝ} {L t B R E vx vv vl : ℝ}
    {x v ell : ℝ→ℝ} (o : orderTwo T) (B1 : 1≤B) (rows : RowBound T.1 B)
    (weights : ∑ i,|T.2.1 i|≤B) (hl : |ell L|<1)
    (hv : |v L|≤1/4) (hW : |v L+shift T*t^2|<1/4)
    (hR : 1+|2*x L|≤R) (small : |t| *B^2*R≤1/32)
    (uid : UniqueDiffWithinAt ℝ I L)
    (dx : HasDerivWithinAt x vx I L) (dv : HasDerivWithinAt v vv I L)
    (dl : HasDerivWithinAt ell vl I L)
    (bx : |vx|≤E) (bv : |vv|≤E) (bl : |vl|≤E) :
    let D := movingStageMode T t x v ell
    let a := 1/2-v L
    let d := ell L-2*x L*v L
    let dd := vl-2*vx*v L-2*x L*vv
    let Y := mean T (D L)
    let O := fun l=>out T 0 (ell l) (t,x l,v l+shift T*t^2)
    ∃ Yd Pd : ℝ,
      HasDerivWithinAt (fun l=>(O l).1) (vx+t*(-vv+Yd)) I L ∧
      HasDerivWithinAt (fun l=>(O l).2) (2*x L*vx+vv+t*(vx-vl)+t^2*(-vv/2+Pd)) I L ∧
      (O L).1=x L+t*(a+Y) ∧
      HasDerivWithinAt (fun l=>mean T (D l)) Yd I L ∧
      HasDerivWithinAt (fun l=>mean T (row T.1 (D l))) Pd I L ∧
      |Y|≤7*B^4*|t| *R ∧ |Y-t*d/2|≤30*B^5*t^2*R^2 ∧
      |Yd|≤36*B^3*|t| *R*E ∧ |Pd|≤36*B^4*|t| *R*E ∧
      |Yd-t*dd/2|≤400*B^6*t^2*R^2*E := by
  let D := movingStageMode T t x v ell
  let a := 1/2-v L
  let m := 2*x L
  let d := ell L-m*v L
  let dd := vl-2*vx*v L-m*vv
  let A := row T.1
  let c := T.2.2
  let W := v L+shift T*t^2
  let S := selected T.1 0 (ell L) (t,x L,W)
  let O := fun l=>out T 0 (ell l) (t,x l,v l+shift T*t^2)
  let Y := mean T (D L)
  have R1 : 1≤R := by linarith only [hR,abs_nonneg (2*x L)]
  have B0 := zero_le_one.trans B1
  have R0 := zero_le_one.trans R1
  have E0 := (abs_nonneg vx).trans bx
  have mR : |m|≤R := by unfold m; linarith only [hR]
  have B2 : B≤B^2 := by nlinarith only [mul_le_mul_of_nonneg_right B1 B0]
  have tBR : |t| *B*R≤1/32 := by
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B2 (abs_nonneg t)) R0
    linarith only [small,e]
  have tB : |t| *B≤1/32 := by
    have e := mul_le_mul_of_nonneg_left R1 (show 0≤|t| *B by positivity)
    linarith only [tBR,e]
  have t1 : |t|≤1 := by
    have e := mul_le_mul_of_nonneg_left B1 (abs_nonneg t)
    linarith only [tB,e]
  have t2B : t^2*B^2≤(1/32:ℝ)^2 := by
    have e := pow_le_pow_left₀ (show 0≤|t| *B by positivity) tB 2
    rwa [mul_pow,sq_abs] at e
  have t2 : t^2≤|t| := by nlinarith only [mul_le_mul_of_nonneg_right t1 (abs_nonneg t),sq_abs t]
  have dom : (t,x L,W)∈domain B 0 := by
    refine ⟨?_,hW⟩
    change |t| *B*(1+|2*x L+0|)<1/16
    rw [add_zero]
    linarith only [mul_le_mul_of_nonneg_left hR (show 0≤|t| *B by positivity),tBR]
  obtain ⟨ss,fixed,_⟩ := selected_spec B0 rows hl.le dom
  change ‖S‖≤size B t (2*x L+0)*3 at ss
  have sN : ‖S‖≤3*|t| *B*R := by
    unfold size at ss
    rw [add_zero] at ss
    linarith only [ss,mul_le_mul_of_nonneg_left hR (show 0≤3*|t| *B by positivity)]
  have s1 : ‖S‖≤1 := by linarith only [sN,tBR]
  obtain ⟨hc,hq,hm⟩ := tableau_bounds o B1 rows weights
  have rowN (u : Vec n) : ‖A u‖≤B*‖u‖ := row_norm B0 rows u
  have Bpow (i j : ℕ) (ij : i≤j) : B^i≤B^j := pow_le_pow_right₀ B1 ij
  have Rpow (i j : ℕ) (ij : i≤j) : R^i≤R^j := pow_le_pow_right₀ R1 ij
  have a1 : |a|≤1 := (abs_sub ..).trans (by norm_num; linarith only [hv])
  have rough : ‖D L‖≤3 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i=>by
    change |v L-excess W S i|≤3
    exact (abs_sub ..).trans (by linarith only [hv,excess_bound hW.le s1 i])
  have dval : D L=S.1*S.1-S.2-(shift T*t^2) • (1:Vec n) := by
    ext i
    change v L-(v L+shift T*t^2-(S.1 i)^2+S.2 i)=_
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    ring
  have Dn : ‖D L‖≤7*B^3*|t| *R := by
    have n1 : ‖S.1*S.1‖≤‖S‖ := (norm_mul_le ..).trans
      (by simpa only [one_mul] using mul_le_mul ((norm_fst_le S).trans s1) (norm_fst_le S) (norm_nonneg _) zero_le_one)
    have n2 := norm_snd_le S
    have n3 : ‖(shift T*t^2) • (1:Vec n)‖≤B^3*|t| := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg t)]
      have one : ‖(1:Vec n)‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _=>by simp)
      calc
        _≤(B^3*|t|)*1 := mul_le_mul (mul_le_mul hq t2 (sq_nonneg _) (by positivity)) one (norm_nonneg _) (by positivity)
        _=_ := by ring
    rw [dval]
    have e := ((norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add n1 n2)) n3))
    have b := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using Bpow 1 3 (by decide)) (show 0≤|t| *R by positivity)
    have q := mul_le_mul_of_nonneg_left R1 (show 0≤B^3*|t| by positivity)
    nlinarith only [e,sN,b,q]
  obtain ⟨first,stage⟩ := stage_equation (T:=T) o fixed
  simp only [add_zero] at stage
  change D L=(t*d) • c+t^2 • mode T+(t*m) • A (D L)+t^2 • higher T a (v L) (D L) at stage
  have Gbd : ‖higher T a (v L) (D L)‖≤19*B^2 := by
    have e := uniform_higher_bound B0 rows hc (D:=D L) rfl a1 rough
    nlinarith only [e,mul_le_mul_of_nonneg_left hv (show 0≤3*B^2 by positivity),
      mul_le_mul_of_nonneg_left rough (show 0≤6*B^2 by positivity),sq_nonneg B]
  have Dlin : ‖D L-(t*d) • c‖≤30*B^4*t^2*R^2 := by
    have id : D L-(t*d) • c=t^2 • mode T+(t*m) • A (D L)+t^2 • higher T a (v L) (D L) := by
      conv_lhs => lhs; rw [stage]
      abel
    rw [id]
    have e1 : ‖t^2 • mode T‖≤2*B^3*t^2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
      exact (mul_le_mul_of_nonneg_left hm (sq_nonneg t)).trans_eq (by ring)
    have e2 : ‖(t*m) • A (D L)‖≤7*B^4*t^2*R^2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul]
      calc
        _≤(|t| *R)*(B*(7*B^3*|t| *R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left mR (abs_nonneg t))
            ((rowN _).trans (mul_le_mul_of_nonneg_left Dn B0)) (norm_nonneg _) (by positivity)
        _=_ := by rw [←sq_abs t]; ring
    have e3 : ‖t^2 • higher T a (v L) (D L)‖≤19*B^2*t^2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
      exact (mul_le_mul_of_nonneg_left Gbd (sq_nonneg t)).trans_eq (by ring)
    have e := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add e1 e2)) e3)
    have b3 := mul_le_mul (Bpow 3 4 (by decide)) (Rpow 0 2 (by decide)) (by norm_num) (by positivity)
    have b2 := mul_le_mul (Bpow 2 4 (by decide)) (Rpow 0 2 (by decide)) (by norm_num) (by positivity)
    simp only [pow_zero,mul_one] at b3 b2
    nlinarith only [e,mul_le_mul_of_nonneg_right b3 (sq_nonneg t),mul_le_mul_of_nonneg_right b2 (sq_nonneg t),
      show 0≤B^4*t^2*R^2 by positivity]
  obtain ⟨Dd,hDd,eq⟩ := moving_stage_mode_differential o B0 rows hl dom uid dx dv dl
  change HasDerivWithinAt D Dd I L at hDd
  let Gd := (-2*a*vv) • (c*c)+vv • A c+(-2*vv) • (c*A (D L))+
    (2*a) • (c*A Dd)+A Dd*A (D L)+A (D L)*A Dd-A (A Dd)
  change Dd=(t*dd) • c+(t*(2*vx)) • A (D L)+(t*m) • A Dd+t^2 • Gd at eq
  have ddB : |dd|≤3*R*E := by
    unfold dd
    refine ((abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have e := mul_le_mul bx hv (abs_nonneg _) E0
    have f := mul_le_mul mR bv (abs_nonneg _) R0
    nlinarith only [e,f,bl,E0,mul_le_mul_of_nonneg_right R1 E0]
  have Ac := (rowN c).trans (mul_le_mul_of_nonneg_left hc B0)
  have AD0 := (rowN (D L)).trans (mul_le_mul_of_nonneg_left rough B0)
  have ADd := rowN Dd
  have GdB : ‖Gd‖≤9*B^2*(E+‖Dd‖) := by
    have b1 : ‖(-2*a*vv) • (c*c)‖≤2*B^2*E := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0)]
      norm_num
      calc
        _≤(2*1*E)*(B*B) := mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) bv (abs_nonneg _) (by positivity))
          ((norm_mul_le ..).trans (mul_le_mul hc hc (norm_nonneg _) B0))
          (norm_nonneg _) (by positivity)
        _=_ := by ring
    have b2 : ‖vv • A c‖≤B^2*E := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul bv Ac (norm_nonneg _) E0).trans_eq (by ring)
    have b3 : ‖(-2*vv) • (c*A (D L))‖≤6*B^2*E := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0)]
      norm_num
      calc
        _≤(2*E)*(B*(B*3)) := mul_le_mul (mul_le_mul_of_nonneg_left bv (by norm_num))
          ((norm_mul_le ..).trans (mul_le_mul hc AD0 (norm_nonneg _) B0)) (norm_nonneg _) (by positivity)
        _=_ := by ring
    have b4 : ‖(2*a) • (c*A Dd)‖≤2*B^2*‖Dd‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _≤(2*1)*(B*(B*‖Dd‖)) := mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num))
          ((norm_mul_le ..).trans (mul_le_mul hc ADd (norm_nonneg _) B0)) (norm_nonneg _) (by positivity)
        _=_ := by ring
    have b5 : ‖A Dd*A (D L)‖≤3*B^2*‖Dd‖ := (norm_mul_le ..).trans
      ((mul_le_mul ADd AD0 (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have b6 : ‖A (D L)*A Dd‖≤3*B^2*‖Dd‖ := (norm_mul_le ..).trans
      ((mul_le_mul AD0 ADd (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have b7 : ‖A (A Dd)‖≤B^2*‖Dd‖ := (rowN _).trans
      ((mul_le_mul_of_nonneg_left ADd B0).trans_eq (by ring))
    unfold Gd
    exact ((norm_sub_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (add_le_add b1 b2)) b3)) b4)) b5)) b6)) b7)).trans_eq (by ring)
  have q1 : ‖(t*dd) • c‖≤3*B*|t| *R*E := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ddB (abs_nonneg t)) hc (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have q2 : ‖(t*(2*vx)) • A (D L)‖≤6*B*|t| *E := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bx (by norm_num)) (abs_nonneg t))
      AD0 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have q3 : ‖(t*m) • A Dd‖≤|t| *R*B*‖Dd‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left mR (abs_nonneg t)) ADd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have q4 : ‖t^2 • Gd‖≤t^2*9*B^2*(E+‖Dd‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_left GdB (sq_nonneg t)).trans_eq (by ring)
  have total : ‖Dd‖≤3*B*|t| *R*E+6*B*|t| *E+|t| *R*B*‖Dd‖+t^2*9*B^2*(E+‖Dd‖) := by
    conv_lhs=>rw [eq]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add q1 q2)) q3)) q4)
  have damp : |t| *R*B+9*t^2*B^2≤1/2 := by nlinarith only [tBR,t2B]
  have dDn : ‖Dd‖≤36*B^2*|t| *R*E := by
    have e := mul_le_mul_of_nonneg_right damp (norm_nonneg Dd)
    have b1 := mul_le_mul_of_nonneg_right B2 (show 0≤|t| *R*E by positivity)
    have b2 := mul_le_mul B1 R1 zero_le_one B0
    have b3 := mul_le_mul B2 R1 zero_le_one (by positivity : 0≤B^2)
    have b4 := mul_le_mul_of_nonneg_right t2 (show 0≤B^2*R*E by positivity)
    have b5 := mul_le_mul_of_nonneg_right R1 (show 0≤B^2*t^2*E by positivity)
    have b6 : B≤B^2*R := by
      simpa only [mul_one] using b3
    have b7 := mul_le_mul_of_nonneg_right b6 (show 0≤|t| *E by positivity)
    nlinarith only [total,e,b1,b4,b5,b7]
  have dDlin : ‖Dd-(t*dd) • c‖≤400*B^5*t^2*R^2*E := by
    have id : Dd-(t*dd) • c=(t*(2*vx)) • A (D L)+(t*m) • A Dd+t^2 • Gd := by
      conv_lhs=>lhs; rw [eq]
      abel
    have e2 : ‖(t*(2*vx)) • A (D L)‖≤14*B^4*t^2*R*E := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _≤(|t| *(2*E))*(B*(7*B^3*|t| *R)) := mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bx (by norm_num)) (abs_nonneg t))
          ((rowN _).trans (mul_le_mul_of_nonneg_left Dn B0)) (norm_nonneg _) (by positivity)
        _=_ := by rw [←sq_abs t]; ring
    have e3 := q3.trans (mul_le_mul_of_nonneg_left dDn (show 0≤|t| *R*B by positivity))
    have e4 := q4.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl E) dDn) (show 0≤t^2*9*B^2 by positivity))
    rw [id]
    have tot := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add e2 e3)) e4)
    have b4 := Bpow 4 5 (by decide)
    have b3 := Bpow 3 5 (by decide)
    have b2 := Bpow 2 5 (by decide)
    have R2 : R≤R^2 := by simpa only [pow_one] using Rpow 1 2 (by decide)
    have R02 : 1≤R^2 := one_le_pow₀ R1
    have c1 := mul_le_mul b4 R2 R0 (by positivity : 0≤B^5)
    have c2 := mul_le_mul_of_nonneg_right b3 (sq_nonneg R)
    have c3 := mul_le_mul b2 R02 zero_le_one (by positivity : 0≤B^5)
    simp only [mul_one] at c3
    have c4 := mul_le_mul t1 c1 (by positivity : 0≤B^4*R) zero_le_one
    rw [one_mul] at c4
    have ee : |t| *R*B*(36*B^2*|t| *R*E)=36*B^3*t^2*R^2*E := by rw [←sq_abs t]; ring
    rw [ee] at tot
    nlinarith only [tot,mul_le_mul_of_nonneg_right c1 (show 0≤t^2*E by positivity),
      mul_le_mul_of_nonneg_right c2 (show 0≤t^2*E by positivity),
      mul_le_mul_of_nonneg_right c3 (show 0≤t^2*E by positivity),
      mul_le_mul_of_nonneg_right c4 (show 0≤t^2*E by positivity),show 0≤B^5*t^2*R^2*E by positivity]
  let Yd := mean T Dd
  let Pd := mean T (A Dd)
  have hY : HasDerivWithinAt (fun l=>mean T (D l)) Yd I L :=
    (mean T).hasFDerivAt.comp_hasDerivWithinAt L hDd
  have hP : HasDerivWithinAt (fun l=>mean T (A (D l))) Pd I L :=
    ((mean T).comp A).hasFDerivAt.comp_hasDerivWithinAt L hDd
  have domNear : ∀ᶠ l in 𝓝[I] L,(t,x l,v l+shift T*t^2)∈domain B 0 := by
    have c := (continuousWithinAt_const (b:=t)).prodMk (dx.continuousWithinAt.prodMk (dv.add_const (shift T*t^2)).continuousWithinAt)
    exact c.tendsto.eventually ((domain_open B 0).mem_nhds dom)
  have ellNear := dl.continuousWithinAt.abs.eventually_lt continuousWithinAt_const hl
  have output (l : ℝ) (hL : |ell l|≤1) (dom : (t,x l,v l+shift T*t^2)∈domain B 0) :
      (O l).1=x l+t*(1/2-v l+mean T (D l)) ∧
      (O l).2=x l^2-1/2+v l+shift T*t^2+t*(x l-ell l)+t^2*((1/2-v l)/2+mean T (A (D l))) := by
    have fixed := (selected_spec B0 rows hL dom).2.1
    have e := output_equations (T:=T) o (stage_equation (T:=T) o fixed).1
    simp only [add_zero,zero_div,A05.graph,zero_mul] at e
    refine ⟨?_,?_⟩
    · simpa only [D,movingStageMode] using e.1
    · rw [e.2]; unfold D A movingStageMode; ring
  have outNear : ∀ᶠ l in 𝓝[I] L,
      (O l).1=x l+t*(1/2-v l+mean T (D l)) ∧
      (O l).2=x l^2-1/2+v l+shift T*t^2+t*(x l-ell l)+t^2*((1/2-v l)/2+mean T (A (D l))) := by
    filter_upwards [domNear,ellNear] with l hd hl
    exact output l hl.le hd
  have ov := output L hl.le dom
  have d1 : HasDerivWithinAt (fun l=>(O l).1) (vx+t*(-vv+Yd)) I L := by
    have e := dx.add (((dv.const_sub (1/2)).add hY).const_mul t)
    exact e.congr_of_eventuallyEq (outNear.mono fun l h=>h.1) ov.1
  have d2 : HasDerivWithinAt (fun l=>(O l).2) (2*x L*vx+vv+t*(vx-vl)+t^2*(-vv/2+Pd)) I L := by
    have e := (((((dx.pow 2).sub_const (1/2)).add dv).add_const (shift T*t^2)).add
      ((dx.sub dl).const_mul t)).add ((((dv.const_sub (1/2)).div_const 2).add hP).const_mul (t^2))
    have e' := e.congr_of_eventuallyEq (outNear.mono fun l h=>h.2) ov.2
    convert e' using 1
    norm_num
  refine ⟨Yd,Pd,d1,d2,ov.1,hY,hP,?_,?_,?_,?_,?_⟩
  · exact ((mean_norm weights _).trans (mul_le_mul_of_nonneg_left Dn B0)).trans_eq (by ring)
  · have e := (mean_norm weights (D L-(t*d) • c)).trans (mul_le_mul_of_nonneg_left Dlin B0)
    rw [map_sub,map_smul,mean_nodes o,smul_eq_mul] at e
    change |Y-t*d/2|≤_
    rw [show mean T (D L)-t*d*(1/2)=Y-t*d/2 by unfold Y; ring] at e
    exact e.trans_eq (by ring)
  · exact ((mean_norm weights _).trans (mul_le_mul_of_nonneg_left dDn B0)).trans_eq (by ring)
  · exact ((mean_norm weights _).trans (mul_le_mul_of_nonneg_left ((rowN _).trans
      (mul_le_mul_of_nonneg_left dDn B0)) B0)).trans_eq (by ring)
  · have e := (mean_norm weights (Dd-(t*dd) • c)).trans (mul_le_mul_of_nonneg_left dDlin B0)
    rw [map_sub,map_smul,mean_nodes o,smul_eq_mul] at e
    change |Yd-t*dd/2|≤_
    rw [show mean T Dd-t*dd*(1/2)=Yd-t*dd/2 by unfold Yd; ring] at e
    exact e.trans_eq (by ring)

end
end RKPilot.SmallStep.FoldResidual

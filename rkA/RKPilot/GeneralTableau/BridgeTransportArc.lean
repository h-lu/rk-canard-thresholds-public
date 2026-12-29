module
public import RKPilot.GeneralTableau.BridgeTransportEstimates
public import RKPilot.GeneralTableau.BridgeTransportSelection

/-! Uniform prefix estimates on each retained image of a closed fundamental arc. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

variable {n N : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r h L K C M P Kt ℓ a t F : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

/-- Every fixed inner target from the section to the outer launch is on
a retained chart. Consecutive projected intervals share their endpoint. -/
theorem inner_target_cover (arc : SectionArc T J φ U w d r h L C S a N)
    (la : 3*U.δ/4 ≤ a)
    (reg : ∀ i ≤ N+1, ∀ s ∈ Icc (3*U.δ/4) a,
      ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (s,L)) :
    ∀ z ∈ Icc 0 (a/r), ∃ i ≤ N+1, ∃ s ∈ Icc (3*U.δ/4) a,
      (phaseImage T J φ w d r h S i (s,L)).1/r = z := by
  let lo := 3*U.δ/4
  let q := phaseImage T J φ w d r h S
  let x := fun i s => (q i (s,L)).1/r
  have cont (i) (hi : i ≤ N+1) : ContinuousOn (x i) (Icc lo a) := fun s hs =>
    (((reg i hi s hs).continuousAt.comp (f := fun t : ℝ => (t,L))
      (continuousAt_id.prodMk continuousAt_const)).fst.div_const r).continuousWithinAt
  have cover (j) (hj : j ≤ N+1) : ∀ z ∈ Icc (x j lo) (a/r), ∃ i ≤ j, ∃ s ∈ Icc lo a, x i s = z := by
    induction j with
    | zero =>
      intro z hz
      have initial : x 0 a = a/r := congrArg (fun u => u/r) (radius_base w L a)
      exact ⟨0,le_rfl,intermediate_value_Icc la (cont 0 hj) ⟨hz.1,initial ▸ hz.2⟩⟩
    | succ j ih =>
      intro z hz
      by_cases high : x j lo ≤ z
      · obtain ⟨i,hi,pt⟩ := ih (by omega) z ⟨high,hz.2⟩
        exact ⟨i,by omega,pt⟩
      · have seam : x (j+1) a = x j lo := congrArg (fun p => radius w p/r) (arc.seam j (by omega))
        exact ⟨j+1,le_rfl,intermediate_value_Icc la (cont _ hj) ⟨hz.1,seam ▸ (le_of_not_ge high)⟩⟩
  exact fun z hz => cover (N+1) le_rfl z ⟨arc.cover.2.1.trans hz.1,hz.2⟩

/-- All products use the selected stage Jacobian and the outgoing graph slope.
The second product includes two inverse *spatial* base factors at fixed L. -/
def ArcTransport (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (d r h : ℝ) (S : Plane → ℝ) (b : Plane) (N : ℕ) (B : ℝ) : Prop :=
  let q := phaseImage T J φ w d r h S
  let z := fun i => (q i b).1/r
  let H := h*r
  let m := fun i => phaseMultiplier (cell T J w d (r^2) h) (q i) (q (i+1)) b
  let D := fun i => baseFactor (q i) (q (i+1)) b
  let v := fun i => phaseDetuning J φ w r (q i) b
  (∀ i ≤ N+1, |phaseDetuning J φ w r (q i) b| ≤ B*r) ∧
    ∀ i j, i ≤ j → j ≤ N+1 →
      transported (fun k => |m k|) (fun k => H*(1+z k)) 16 i j ≤ 144 ∧
      transported (fun k => |m k/(D k)^2|) (fun k => H*(1+z k)) 16 i j ≤ 144 ∧
      transported (fun k => |m k|) (fun k => |v (k+1)-m k*v k|) 0 i j ≤ B*r

theorem retained_arc_transport (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (valid : U.valid) (hl : L ∈ Icc U.Llo U.Lhi)
    (cp : 0 ≤ C) (mp : 0 ≤ M) (fp : 0 ≤ F) (kt : 0 ≤ Kt) (kp : 0 ≤ K)
    (small : (P*(1+C)+20*C)*r ≤ 1/64) (travel : 3*(h*r^2) ≤ U.δ)
    (collar : CollarChoice T J φ U w d r h ℓ S e)
    (stage : BranchRegular T J U w d (r^2) h L)
    (coeff : ∀ x y, |x| < 2*U.δ → |y| < 2*U.δ → x ≠ 0 →
      |referenceSlope J φ x-referenceSlope J φ y| ≤ M*|x-y|)
    (force : ForcingOnTube T J φ U w d r h L F)
    (ord : StrictMono (inward w e L)) (ended : inward w e L a = 3*U.δ/4)
    (interval : a ∈ Ioc (3*U.δ/4) (7*U.δ/8)) (ht : t ∈ Icc (3*U.δ/4) a)
    (ret : ArcRetention T J φ U w d r h L Kt S e) (kr : Kt*r ≤ 1/128)
    (jets : JetTube T J φ U w d r h L Kt P)
    (arc : SectionArc T J φ U w d r h L C S a N)
    (domain : ∀ i ≤ N, EdgeDomain J φ U w (r^2) L (point T J φ w d r h S i (t,L))
      (point T J φ w d r h S (i+1) (t,L)))
    (entry : EntranceJet J φ S (outward w*t) L (r^2) K)
    (curve : ContDiffAt ℝ 2 φ (outward w*t)) :
    ArcTransport T J φ w d r h S (t,L) N (144*(K+forcingCost C M F Kt)) := by
  let q := phaseImage T J φ w d r h S
  let b := (t,L)
  let p := fun i => point T J φ w d r h S i b
  let u := fun i => (q i b).1
  let z := fun i => u i/r
  let H := h*r
  let m := fun i => phaseMultiplier (cell T J w d (r^2) h) (q i) (q (i+1)) b
  let D := fun i => baseFactor (q i) (q (i+1)) b
  let v := fun i => phaseDetuning J φ w r (q i) b
  let B := K+forcingCost C M F Kt
  have Bp : 0 ≤ B := by dsimp [B,forcingCost]; positivity
  have Hp : 0 < H := mul_pos hp rp
  have H1 : H ≤ 1 := (mul_le_of_le_one_right hp.le r1).trans h1
  obtain ⟨a',_,ea,keep⟩ := ret
  have ae : a' = a := ord.injective (ea.trans ended.symm)
  subst a'
  obtain ⟨len,_,kept,_⟩ := keep t ht
  have live : N ≤ len := by
    by_contra! fail
    exact (not_lt_of_ge kept.crossing.2) (div_pos (arc.positive (len+1) (by omega) _ ht) rp)
  have mesh (i) (hi : i ≤ N) : z i-z (i+1) ∈ Icc (H/8) (3*H) := (kept.edge i (hi.trans live)).2
  have physical (i) (hi : i ≤ N) : u i-u (i+1) ∈ Icc (h*r^2/8) (3*(h*r^2)) := by
    have dr := mesh i hi
    change u i/r-u (i+1)/r ∈ _ at dr
    rw [← sub_div] at dr
    exact ⟨by nlinarith only [(le_div_iff₀ rp).mp dr.1],by nlinarith only [(div_le_iff₀ rp).mp dr.2]⟩
  have pos (i) (hi : i ≤ N) : 0 < u i := arc.positive i hi t ht
  have upper (i) (hi : i ≤ N+1) : u i < U.δ := by
    induction i with
    | zero => have atLaunch : u 0 = t := radius_base w L t
              linarith only [atLaunch,ht.2,interval.2,valid.1]
    | succ i ih => linarith only [ih (by omega),(physical i (by omega)).1,mul_pos hp (sq_pos_of_pos rp)]
  have floor (i) (hi : i ≤ N+1) : -(3:ℝ) ≤ z i := by
    cases i with
    | zero => exact le_trans (by norm_num) (div_nonneg (pos 0 (Nat.zero_le _)).le rp.le)
    | succ i =>
      have nonneg : 0 ≤ z i := div_nonneg (pos i (by omega)).le rp.le
      linarith only [(mesh i (by omega)).2,H1,nonneg]
  have reg (i) (hi : i ≤ N+1) : ContDiffAt ℝ 2 (q i) b := image_regular stage collar curve arc hi ht
  have upwards (i) (hi : i ≤ N+1) := projection_positive arc hi ht (reg i hi)
  have hx (i : ℕ) : outward w*u i = (p i).1 := signed_distance ..
  let cost := P*(1+C)
  have budget : cost*r ≤ 1/64 := by
    dsimp [cost]; nlinarith only [small,mul_nonneg cp rp.le]
  have edges (i) (hi : i ≤ N) :
      |m i| ≤ 1-H*z i/4+H/64 ∧ |m i/(D i)^2| ≤ 1-H*z i/4+H/64 ∧
      |v (i+1)-m i*v i| ≤ B*r*(H*(1+z i)) := by
    have rsrc := reg i (by omega)
    have rdest := reg (i+1) (by omega)
    obtain ⟨g⟩ := target_chart rsrc (upwards i (by omega))
    obtain ⟨k⟩ := target_chart rdest (upwards (i+1) (by omega))
    have ed := domain i hi
    have cen := (retained_step stage collar curve arc hi ht ed rp valid.2.1 hl force g k).2
    have physSmooth := (cell_smooth (i := i) (b := b) (stage _ _ ((arc.edge i hi t ht _).mpr rfl)).2).differentiableAt (by decide)
    have sc := dividedSlope_bound rp interval.1 ht arc (by omega) k rdest
      (ed.target_curve.differentiableAt (by decide))
    have height : |excess J φ (r^2) L (p i)| ≤ Kt*r :=
      (kept.height i (hi.trans live)).trans (min_le_right ..)
    have jet := jets (coordinates φ w r (p i)) ⟨pos i hi,upper i (by omega)⟩
      (by
        change |dividedHeight φ (r^2) (p i)-collarGamma J φ (outward w*u i,L)| ≤ _
        rw [hx]; exact le_min (height.trans kr) height)
    have fit : ((q i b).1,((q i b).2-φ (outward w*(q i b).1))/r^2) = coordinates φ w r (p i) := by
      change (u i,(_-φ (outward w*u i))/r^2) = _
      rw [hx]; rfl
    have curve' : DifferentiableAt ℝ φ (outward w*(q (i+1) b).1) := hx (i+1) ▸ ed.target_curve.differentiableAt (by decide)
    have mult := multiplier_bound rp k (image_succ i b) physSmooth curve' (fit ▸ jet) sc
    have eqm : m i = normalMultiplier (cell T J w d (r^2) h) (q i) k :=
      phaseMultiplier_eq _ k rdest (upwards (i+1) (by omega))
    have Hz : H*z i = h*u i := by dsimp [H,z]; field_simp
    have loss : cost*h*r^2 = H*(cost*r) := by dsimp [H]; ring
    have dm : |m i| ≤ 1-H*z i/4+H*(cost*r) := by rw [eqm,Hz,← loss]; exact mult
    have first := dm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left budget Hp.le))
    have ratio (j) (smooth : ContDiffAt ℝ 2 (q j) b) : deriv (fun s => (arcCoordinates T J φ w d r h L S j s).1) t =
        (fderiv ℝ (q j) b (1,0)).1 :=
      (by
        have der := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L)))
        exact der.deriv)
    have dist := (arc.distortion i hi t ht).2
    change |deriv _ t/deriv _ t-1| ≤ C*H*r ∧ deriv _ t/deriv _ t ∈ Icc (1/2:ℝ) (3/2) at dist
    rw [ratio _ rdest,ratio _ rsrc] at dist
    have inv := two_inverse_bound (mul_nonneg Hp.le (div_nonneg (pos i hi).le rp.le))
      (show H*(cost*r) ≤ 1 by nlinarith only [mul_le_mul_of_nonneg_left budget Hp.le,H1]) dm dist.1 dist.2
    refine ⟨by linarith only [first],inv.trans ?_,?_⟩
    · dsimp only [cost] at *
      nlinarith only [mul_le_mul_of_nonneg_left small Hp.le]
    · have signU (i) : |outward w*u i| = |u i| := by cases w <;> simp [outward]
      have srcx : |outward w*u i| < 2*U.δ := by rw [signU,abs_of_pos (pos i hi)]; linarith only [upper i (by omega),valid.1]
      have dstx : |outward w*u (i+1)| < 2*U.δ := by
        rw [signU]; apply abs_lt.mpr
        exact ⟨by linarith only [(physical i hi).2,travel,pos i hi,valid.1],
          by linarith only [upper (i+1) (by omega),valid.1]⟩
      have nx : outward w*u i ≠ 0 := mul_ne_zero (by cases w <;> norm_num [outward]) (pos i hi).ne'
      have diff := coeff _ _ srcx dstx nx
      rw [← mul_sub,abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,
        abs_of_nonneg (le_trans (by positivity) (physical i hi).1)] at diff
      have ref := diff.trans (mul_le_mul_of_nonneg_left (physical i hi).2 mp)
      have hh : |((q i b).2-φ (outward w*u i))/r^2-collarGamma J φ (outward w*u i,b.2)| ≤ Kt*r := by
        rw [hx]; exact height
      have bound := centered_error rp r1 hp.le h1 cp mp fp kt g k cen (pos i hi).le
        (ref.trans_eq (by ring)) sc hh
      rw [show v (i+1) = _ from phaseDetuning_eq k rdest (upwards (i+1) (by omega)),eqm,
        show v i = _ from phaseDetuning_eq g rsrc (upwards i (by omega))]
      apply bound.trans
      have fc : forcingCost C M F Kt ≤ B := by dsimp [B]; linarith only [kp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fc rp.le)
        (mul_nonneg Hp.le (add_nonneg zero_le_one (div_nonneg (pos i hi).le rp.le)))
  have mass {i j : ℕ} (ij : i ≤ j) (jn : j ≤ N+1) :
      transported (fun k => |m k|) (fun k => H*(1+z k)) 16 i j ≤ 144 ∧
      transported (fun k => |m k/(D k)^2|) (fun k => H*(1+z k)) 16 i j ≤ 144 := by
    constructor
    · exact transport_mass ij Hp.le (floor j jn) fun k _ kj =>
        ⟨div_nonneg (pos k (by omega)).le rp.le,(mesh k (by omega)).1,(edges k (by omega)).1⟩
    · exact transport_mass (m := fun k => m k/(D k)^2) ij Hp.le (floor j jn) fun k _ kj =>
        ⟨div_nonneg (pos k (by omega)).le rp.le,(mesh k (by omega)).1,(edges k (by omega)).2.1⟩
  have errors {i j : ℕ} (ij : i ≤ j) (jn : j ≤ N+1) :
      transported (fun k => |m k|) (fun k => |v (k+1)-m k*v k|) 0 i j ≤ 144*B*r := by
    exact (forcing_sum_of_mass (mul_nonneg Bp rp.le) (mass ij jn).1 fun k hk =>
      (edges k (by have := (Finset.mem_Ico.mp hk).2; omega)).2.2).trans_eq (by ring)
  refine ⟨?_,fun _ _ ij jn => ⟨(mass ij jn).1,(mass ij jn).2,errors ij jn⟩⟩
  intro j jn
  obtain ⟨g⟩ := target_chart (reg 0 (by omega)) (upwards 0 (by omega))
  have positive_t : 0 < t := by linarith only [ht.1,valid.1]
  have seed := launch_column_bound rp (mul_ne_zero (by cases w <;> norm_num [outward]) positive_t.ne') entry g (reg 0 (by omega))
  have init : |v 0| ≤ 16*(B*r) := by
    rw [show v 0 = _ from phaseDetuning_eq g (reg 0 (by omega)) (upwards 0 (by omega))]
    have fpos : 0 ≤ forcingCost C M F Kt := by unfold forcingCost; positivity
    have kB : K ≤ B := le_add_of_nonneg_right fpos
    have shrink := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right rp.le r1) kp
    exact seed.trans (by nlinarith only [shrink,mul_le_mul_of_nonneg_right kB rp.le,mul_nonneg Bp rp.le])
  exact (transport_bound Hp.le (mul_nonneg Bp rp.le) (floor j jn) init (m := m) fun k kj =>
    ⟨div_nonneg (pos k (by omega)).le rp.le,(mesh k (by omega)).1,(edges k (by omega)).1,
      (edges k (by omega)).2.2⟩).trans_eq (by dsimp [B]; ring)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

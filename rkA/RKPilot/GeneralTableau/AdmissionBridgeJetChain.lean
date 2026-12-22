module
public import RKPilot.GeneralTableau.AdmissionBridgeTransport

/-! Uniform finite-order jet transport on a retained inward graph path.
The highest derivative bound is a conclusion of induction on order;
only the first columns are needed to start it. Finite length may
diverge as r or h tends to zero. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Physical ReferenceJets
open scoped ContDiff Topology
noncomputable section

/-- An exact first-column identity at fixed target detuning. The
longitudinal target slope is known independently of its L column. -/
theorem graph_detuning_step {s t : Plane→ℝ} {T : BaseInput→Plane} {V : BaseInput→ℝ}
    {p : Plane} {H Q C P D : ℝ}
    (Hp : 0≤H) (Q0 : 0≤Q) (C0 : 0≤C) (P0 : 0≤P) (D0 : 0≤D) (zp : 0≤p.1)
    (sr : DifferentiableAt ℝ s p) (tr : DifferentiableAt ℝ t (T (p,s p)))
    (Tr : DifferentiableAt ℝ T (p,s p)) (Vr : DifferentiableAt ℝ V (p,s p))
    (law : (fun a => t (T (a,s a))) =ᶠ[𝓝 p] fun a => V (a,s a))
    (base : ∀ q, (T q).2=q.1.2)
    (small : ‖fderiv ℝ (fun q => T q-q.1) (p,s p)‖≤Q*H)
    (slope : |fderiv ℝ t (T (p,s p)) (1,0)|≤C)
    (normal : |fderiv ℝ V (p,s p) (0,1)|≤1-H*p.1/4+P*H)
    (detuning : |fderiv ℝ V (p,s p) ((0,1),0)|≤D*H*(1+p.1)) :
    let K := P+C*Q+D
    0≤1-H*p.1/4+K*H ∧
      |fderiv ℝ t (T (p,s p)) (0,1)|≤
        (1-H*p.1/4+K*H)*|fderiv ℝ s p (0,1)|+K*H*(1+p.1) := by
  let d := fderiv ℝ t (T (p,s p))
  let A := fderiv ℝ T (p,s p)
  let B := fderiv ℝ V (p,s p)
  let q := fun a : Plane => (a,s a)
  let K := P+C*Q+D
  let a := fderiv ℝ s p (0,1)
  let b := d (1,0)
  let c := d (0,1)
  let u := A ((0,1),0)
  let v := A (0,1)
  have eq := (((tr.hasFDerivAt.comp p (Tr.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk sr.hasFDerivAt)))).unique
    ((Vr.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk sr.hasFDerivAt)).congr_of_eventuallyEq law))
  have ee := congrArg (fun L : Plane→L[ℝ] ℝ => L (0,1)) eq
  change d (A ((0,1),a))=B ((0,1),a) at ee
  have e2 (z : BaseInput) : (A z).2=z.1.2 := by
    have law := Tr.hasFDerivAt.snd.unique
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q => base q))
    exact congrArg (fun L : BaseInput→L[ℝ] ℝ => L z) law
  have uv : u.2=1 ∧ v.2=0 := ⟨e2 ((0,1),0),e2 (0,1)⟩
  have baseD : fderiv ℝ (fun q => T q-q.1) (p,s p)=A-ContinuousLinearMap.fst ℝ Plane ℝ :=
    (Tr.hasFDerivAt.sub (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt).fderiv
  have smallU : |u.1|≤Q*H := by
    have b := (fderiv ℝ (fun q => T q-q.1) (p,s p)).le_of_opNorm_le small (((0,1),0):BaseInput)
    rw [baseD] at b
    have z := (norm_fst_le _).trans b
    change |u.1-0|≤Q*H*‖(((0,1),0):BaseInput)‖ at z
    simpa [Prod.norm_def] using z
  have smallV : |v.1|≤Q*H := by
    have b := (fderiv ℝ (fun q => T q-q.1) (p,s p)).le_of_opNorm_le small ((0,1):BaseInput)
    rw [baseD] at b
    have z := (norm_fst_le _).trans b
    change |v.1-0|≤Q*H*‖((0,1):BaseInput)‖ at z
    simpa [Prod.norm_def] using z
  have ident : c=(B (0,1)-b*v.1)*a+B ((0,1),0)-b*u.1 := by
    rw [show (((0,1),a):BaseInput)=((0,1),0)+a • ((0,1):BaseInput) by ext <;> simp,
      map_add,map_smul,map_add,map_smul,map_add,map_smul] at ee
    have split (z : Plane) : d z=z.1*b+z.2*c := by
      conv_lhs => rw [show z=z.1 • ((1,0):Plane)+z.2 • ((0,1):Plane) by ext <;> simp,map_add,map_smul,map_smul]
      rfl
    change d u+a*d v=B ((0,1),0)+a*B (0,1) at ee
    rw [split u,split v,uv.1,uv.2] at ee
    linarith only [ee]
  have coeff : |B (0,1)-b*v.1|≤1-H*p.1/4+K*H := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have e := mul_le_mul slope smallV (abs_nonneg _) C0
    dsimp [K]
    nlinarith only [normal,e,mul_nonneg D0 Hp]
  have force : |B ((0,1),0)-b*u.1|≤K*H*(1+p.1) := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have e := mul_le_mul slope smallU (abs_nonneg _) C0
    dsimp [K]
    nlinarith only [detuning,e,mul_nonneg (mul_nonneg P0 Hp) (show 0≤1+p.1 by linarith),
      mul_nonneg (mul_nonneg (mul_nonneg C0 Q0) Hp) zp]
  refine ⟨(abs_nonneg _).trans coeff,?_⟩
  change |c|≤_
  rw [ident]
  -- Group the inhomogeneous term before applying the triangle inequality.
  rw [show (B (0,1)-b*v.1)*a+B ((0,1),0)-b*u.1=
      (B (0,1)-b*v.1)*a+(B ((0,1),0)-b*u.1) by ring]
  exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right coeff (abs_nonneg a)) force)

structure InwardGraphPath (T : BaseInput→Plane) (V : BaseInput→ℝ)
    (p : ℕ→Plane) (s : ℕ→Plane→ℝ) (N : ℕ) (H C B D : ℝ) : Prop where
  smooth : ∀ i≤N, ContDiffAt ℝ 7 (s i) (p i)
  floor : ∀ i≤N, -3≤(p i).1
  seed : ∀ k≤7, ‖iteratedFDeriv ℝ k (s 0) (p 0)‖≤B
  first : ∀ i≤N, ‖fderiv ℝ (s i) (p i)‖≤D
  mesh : ∀ i < N, 0≤(p i).1 ∧ H/8≤(p i).1-(p (i+1)).1
  target : ∀ i < N, T (p i,s i (p i))=p (i+1)
  graph : ∀ i < N, (fun a => s (i+1) (T (a,s i a))) =ᶠ[𝓝 (p i)] fun a => V (a,s i a)
  base_reg : ∀ i < N, ContDiffAt ℝ 7 T (p i,s i (p i))
  normal_reg : ∀ i < N, ContDiffAt ℝ 7 V (p i,s i (p i))
  base_small : ∀ i < N, ∀ k, 1≤k → k≤7 →
    ‖iteratedFDeriv ℝ k (fun q => T q-q.1) (p i,s i (p i))‖≤C*H
  normal_high : ∀ i < N, ∀ k, 2≤k → k≤7 →
    ‖iteratedFDeriv ℝ k V (p i,s i (p i))‖≤C*H
  normal : ∀ i < N, ∀ a : ℝ, |fderiv ℝ V (p i,s i (p i)) (0,a)|≤
    (1-H*(p i).1/4+C*H)*|a|

set_option maxHeartbeats 1800000 in
/-- Uniform high derivatives along every actual retained segment to
which the local step estimates apply. The step upper face is reduced
only by constants chosen at earlier derivative orders. -/
theorem uniform_inward_path_jets {C B D₀ : ℝ} (C1 : 1≤C) (_B0 : 0≤B) (_D0 : 0≤D₀)
    (m : ℕ) (m7 : m≤7) :
    ∃ H₀>0, ∃ D≥(1:ℝ), ∀ H∈Ioc 0 H₀, ∀ T V p s N,
      InwardGraphPath T V p s N H C B D₀ →
        ∀ i≤N, ∀ k, 1≤k → k ≤ m → ‖iteratedFDeriv ℝ k (s i) (p i)‖≤D := by
  induction m with
  | zero =>
    exact ⟨1,zero_lt_one,1,le_rfl,fun H h T V p s N path i hi k k1 k0 => by omega⟩
  | succ m ih =>
    by_cases hm : m=0
    · subst m
      refine ⟨1,zero_lt_one,max 1 D₀,le_max_left ..,?_⟩
      intro H h T V p s N path i hi k k1 k7
      have e : k=1 := by omega
      rw [e,norm_iteratedFDeriv_one]
      exact (path.first i hi).trans (le_max_right ..)
    obtain ⟨H₁,hp,D,D1,lower⟩ := ih (by omega)
    let j := m+1
    let H₂ := min H₁ (min 1 (1/(2*C*D)))
    have H₂p : 0<H₂ := lt_min hp (lt_min zero_lt_one (by positivity))
    let F₀ := graphForcingBudget j C C D D
    have C0 := zero_le_one.trans C1
    have DD := zero_le_one.trans D1
    let L := partitionBudget j
    have L0 := partitionBudget_nonneg j
    have Fp : 0≤F₀ := by unfold F₀ graphForcingBudget baseJetBudget; positivity
    let A := 2*((2:ℝ)^j-1)*C*D
    have A0 : 0≤A := by
      have a : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
      dsimp [A]; positivity
    let K := C+D*C+(1+C+D*C)*A+F₀*2^j
    have K0 : 0≤K := by dsimp [K]; positivity
    let D₂ := max D (inwardJetBudget (1/4) K B)
    refine ⟨H₂,H₂p,D₂,D1.trans (le_max_left ..),?_⟩
    intro H h T V p s N path i hi k k1 km
    have old (i : ℕ) (hi : i≤N) := lower H ⟨h.1,h.2.trans (min_le_left ..)⟩ T V p s N path i hi
    by_cases oldk : k ≤ m
    · exact (old i hi k k1 oldk).trans (le_max_left ..)
    have kj : k=j := by dsimp [j]; omega
    subst k
    have H0 := h.1.le
    have H1 : H≤1 := (h.2.trans (min_le_right .. : H₂≤_)).trans (min_le_left ..)
    have tiny : C*H*D≤1/2 := by
      have b := (le_div_iff₀ (by positivity : 0<2*C*D)).mp
        ((h.2.trans (min_le_right .. : H₂≤_)).trans (min_le_right ..))
      nlinarith only [b]
    have beta := inverse_power_bound (show 0≤C*H*D from by positivity) tiny j
    have BB : ((1-C*H*D)⁻¹)^j≤2^j := by
      have bp : 0<1-C*H*D := by linarith
      apply pow_le_pow_left₀ (inv_nonneg.mpr bp.le) _ _
      rw [inv_le_comm₀ bp (by norm_num : (0:ℝ)<2)]; norm_num; linarith
    have bpos : 0≤((1-C*H*D)⁻¹)^j := by
      have bp : 0<1-C*H*D := by linarith
      exact pow_nonneg (inv_nonneg.mpr bp.le) _
    let z := fun i => (p i).1
    let v := fun i => ‖iteratedFDeriv ℝ j (s i) (p i)‖
    have step (a : ℕ) (ha : a < i) : 0≤z a ∧ H/8≤z a-z (a+1) ∧
        0≤1-(1/4:ℝ)*H*z a+K*H ∧
        v (a+1)≤(1-(1/4:ℝ)*H*z a+K*H)*v a+K*H*(1+z a) := by
      have an : a < N := by omega
      obtain ⟨za,drop⟩ := path.mesh a an
      let μ := 1-H*z a/4+C*H
      have μ0 : 0≤μ := by
        have b := path.normal a an 1
        exact (abs_nonneg _).trans (by simpa [μ,z] using b)
      have c : D*C*H≥0 := by positivity
      have base := bridge_graph_higher_step (n := j) (by dsimp [j]; omega) C0 H0 H1 D1 μ0 tiny
        ((path.smooth a an.le).of_le (by exact_mod_cast (show j≤7 from m7)))
        (by rw [path.target a an]; exact (path.smooth (a+1) (by omega)).of_le (by exact_mod_cast (show j≤7 from m7)))
        ((path.base_reg a an).of_le (by exact_mod_cast (show j≤7 from m7)))
        ((path.normal_reg a an).of_le (by exact_mod_cast (show j≤7 from m7)))
        (fun k k1 kj => path.base_small a an k k1 (kj.trans m7))
        (fun k k2 kj => path.normal_high a an k k2 (kj.trans m7))
        (path.normal a an) (fun k k1 kj => old a an.le k k1 (by dsimp [j] at kj; omega))
        (fun k k1 kj => by rw [path.target a an]; exact old (a+1) (by omega) k k1 (by dsimp [j] at kj; omega))
        (path.graph a an)
      rw [path.target a an] at base
      change v (a+1)≤((μ+D*C*H)*v a+F₀*H)*((1-C*H*D)⁻¹)^j at base
      let b := ((1-C*H*D)⁻¹)^j
      have muB : μ+D*C*H≤1+C+D*C := by
        dsimp [μ]
        nlinarith only [mul_nonneg H0 za,mul_le_of_le_one_right C0 H1,mul_le_of_le_one_right (mul_nonneg DD C0) H1]
      have mulB : (μ+D*C*H)*b≤1-H*z a/4+K*H := by
        have e := mul_le_mul_of_nonneg_left beta (show 0≤μ+D*C*H by positivity)
        change (μ+D*C*H)*b≤_ at e
        calc
          _ ≤ (μ+D*C*H)*(1+A*H) := e.trans_eq (by dsimp [A]; ring)
          _ = (μ+D*C*H)+(μ+D*C*H)*(A*H) := by ring
          _ ≤ (μ+D*C*H)+(1+C+D*C)*(A*H) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right muB (mul_nonneg A0 H0))
          _ = 1-H*z a/4+(C+D*C+(1+C+D*C)*A)*H := by dsimp [μ]; ring
          _ ≤ _ := by dsimp [K]; linarith only [mul_nonneg (mul_nonneg Fp (pow_nonneg (by norm_num : (0:ℝ)≤2) j)) H0]
      have pos : 0≤1-H*z a/4+K*H := (mul_nonneg (by positivity) bpos).trans mulB
      have bb := mul_le_mul_of_nonneg_left BB (mul_nonneg Fp H0)
      have force : F₀*H*b≤K*H*(1+z a) := by
        have kB : F₀*2^j≤K := by dsimp [K]; exact le_add_of_nonneg_left (by positivity)
        calc
          _≤F₀*2^j*H := by nlinarith only [bb]
          _≤K*H := mul_le_mul_of_nonneg_right kB H0
          _≤_ := le_mul_of_one_le_right (mul_nonneg K0 H0) (by linarith)
      refine ⟨za,drop,by linarith only [pos],?_⟩
      have v0 : 0≤v a := norm_nonneg _
      have e := mul_le_mul_of_nonneg_right mulB v0
      linarith only [base,e,force]
    have est := inward_jet_bound (α := (1/4:ℝ)) (K := K) (v := v) (z := z) (S := B)
      H0 (by norm_num) K0 (path.seed j m7) (path.floor i hi) step
    exact est.trans (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold.AdmissionJets

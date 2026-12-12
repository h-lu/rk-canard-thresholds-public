module
public import RKPilot.GeneralTableau.DotMatchedShiftedColumns

/-! The recurrence of AdmissionBridgeActualTransport now runs on
the shifted section certificate, including its actual last edge. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning AdmissionJets ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q B : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

set_option maxHeartbeats 2200000 in
theorem ShiftedSeed.phase_jet_path (g : ShiftedSeed T J φ U w d r h A E M C K Q B S e a N y)
    (valid : U.valid) (δ1 : U.δ≤1) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h6 : h≤1/6)
    (rδ : r≤U.δ/8) (E1 : 1≤E) (A1 : 1≤A) (M0 : 0≤M) (W0 : 0≤W) (C0 : 0≤C)
    (K0 : 0≤K) (Q1 : 1≤Q) (small : 18*E*h≤1/4)
    (cap : M*(1+W)+1≤A) (width : ∀ l∈Icc U.Llo U.Lhi, |l|≤W)
    {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) :
    let q := scaledPhase T J φ w d r h S
    let p := fun i => target (q i) (t,L)
    ∃ s : ℕ→Plane→ℝ,
      (∀ i≤N L+1, ∃ c : TargetChart (q i) (t,L), s i=c.height ∧
        ContDiffAt ℝ 7 c.phase (p i)) ∧
      (∀ i≤N L+1, |s i (p i)|≤A+E) ∧
      InwardGraphPath (bridgeBase T J φ w d r h) (bridgeNormal T J φ w d r h)
        p s (N L+1) (h*r) (bridgeNormalBudget E M W K Q) B
        (bridgeFirstBudget A E M W C K Q B (U.Lhi-U.Llo)) := by
  classical
  let q := scaledPhase T J φ w d r h S
  let b : Plane := (t,L)
  let p := fun i => target (q i) b
  let X := bridgeBase T J φ w d r h
  let V := bridgeNormal T J φ w d r h
  let H := h*r
  let P := projectionConstant E (M*(1+W)) K
  let D := detuningCost A E M W (U.Lhi-U.Llo)
  let K₁ := P+C*Q+D
  let D₁ := C+inwardJetBudget (1/4) K₁ B
  let E₁ := bridgeNormalBudget E M W K Q
  let I := N L+1
  have h1 : h≤1 := h6.trans (by norm_num)
  have H0 : 0≤H := (mul_pos hp rp).le
  have H1 : H≤1 := (mul_le_of_le_one_right hp.le r1).trans h1
  have Q0 := zero_le_one.trans Q1
  have E0 := zero_le_one.trans E1
  have P0 : 0≤P := by dsimp [P,projectionConstant]; positivity
  have D0 : 0≤D := by dsimp [D,detuningCost]; have := sub_pos.mpr valid.2.1; positivity
  have K₁0 : 0≤K₁ := by dsimp [K₁]; positivity
  have ac := (g.launch L hl).1
  let arc := g.family.arc L hl
  have reg (i : ℕ) (hi : i ≤ I) : ContDiffAt ℝ 7 (q i) b :=
    g.phase_high_regular valid rp hp M0 cap width hl ht i hi
  have pos (i : ℕ) (hi : i ≤ I) : 0<(fderiv ℝ (q i) b (1,0)).1 :=
    scaled_projection_positive rp arc hi ht (reg i hi)
  have data (i : ℕ) : ∃ s : Plane→ℝ, i ≤ I →
      ∃ c : TargetChart (q i) b, s=c.height ∧ ContDiffAt ℝ 7 c.phase (p i) := by
    by_cases hi : i ≤ I
    · obtain ⟨c,cr⟩ := target_chart_c7 (reg i hi) (pos i hi)
      exact ⟨c.height,fun _ => ⟨c,rfl,cr⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose s charts using data
  have sr (i : ℕ) (hi : i ≤ I) : ContDiffAt ℝ 7 (s i) (p i) := by
    obtain ⟨c,eq,cr⟩ := charts i hi
    rw [eq]
    exact target_height_c7 c (reg i hi) cr
  have height (i : ℕ) (hi : i ≤ I) : s i (p i)=(q i b).2 := by
    obtain ⟨c,eq,cr⟩ := charts i hi
    rw [eq]
    exact target_height_value c
  have seed (k : ℕ) (hk : k≤7) : ‖iteratedFDeriv ℝ k (s 0) (p 0)‖≤B := by
    obtain ⟨c,eq,cr⟩ := charts 0 (Nat.zero_le _)
    rw [eq]
    exact scaled_launch_jet rp r1 g.joint c k hk
  have slope (i : ℕ) (hi : i ≤ I) : |fderiv ℝ (s i) (p i) (1,0)|≤C := by
    obtain ⟨c,eq,_⟩ := charts i hi
    rw [eq]
    exact (scaled_spatial_column rp ac arc hi ht (reg i hi) c).trans (mul_le_of_le_one_right C0 r1)
  obtain ⟨m,mlive,ret⟩ := g.retained L hl t ht
  have floor (i : ℕ) (hi : i ≤ I) : -3≤(p i).1 := by
    by_cases him : i≤m
    · exact (by norm_num : (-3:ℝ)≤0).trans (ret.positive i him).le
    · have e : i=m+1 := by dsimp [I] at hi; omega
      subst i
      have b := ret.crossing.1
      change -(3*(h*r))<(p (m+1)).1 at b
      linarith only [b,H1]
  have mesh (i : ℕ) (hi : i < I) : 0≤(p i).1 ∧ H/8≤(p i).1-(p (i+1)).1 :=
    ⟨(ret.positive i (by dsimp [I] at hi; omega)).le,(ret.edge i (by dsimp [I] at hi; omega)).2.1⟩
  have step (i : ℕ) (hi : i < I) : X (p i,s i (p i))=p (i+1) ∧ V (p i,s i (p i))=s (i+1) (p (i+1)) := by
    rw [height i hi.le,height (i+1) (by omega)]
    exact scaled_phase_step rp i b
  have graph (i : ℕ) (hi : i < I) :
      (fun a => s (i+1) (X (a,s i a))) =ᶠ[𝓝 (p i)] fun a => V (a,s i a) := by
    obtain ⟨c,eq,_⟩ := charts i hi.le
    obtain ⟨c',eq',_⟩ := charts (i+1) (by omega)
    rw [eq,eq']
    exact scaled_graph_law rp c c'
  have amb (i : ℕ) (hi : i < I) : BridgeAmbient T J φ w d r h Q 7 (p i,s i (p i)) := by
    rw [height i hi.le]
    exact g.phase_ambient valid rp hp M0 cap width hl ht (i := i) (by dsimp [I] at hi; omega)
  have Xreg (i : ℕ) (hi : i < I) : ContDiffAt ℝ 7 X (p i,s i (p i)) := by
    have r := (amb i hi).base_increment.regular.of_le (by simp : (7:ℕ∞ω)≤ω)
    have eq : X=fun q => (X q-q.1)+q.1 := by funext a; abel
    rw [eq]
    exact r.add contDiffAt_fst
  have Vreg (i : ℕ) (hi : i < I) : ContDiffAt ℝ ω V (p i,s i (p i)) := (amb i hi).normal_regular
  have columns (i : ℕ) (hi : i < I) :
      (∀ v : ℝ, |fderiv ℝ V (p i,s i (p i)) (0,v)|≤(1-H*(p i).1/4+P*H)*|v|) ∧
      |fderiv ℝ V (p i,s i (p i)) ((0,1),0)|≤D*H*(1+(p i).1) := by
    let z := point T J φ w d r h S i b
    let u := OverlapOrbit.radius w z
    let v := dividedHeight φ (r^2) z
    obtain ⟨loc,vb,ex⟩ := g.source_bounds valid rp hp M0 cap width hl ht (i := i) (by dsimp [I] at hi; omega)
    have xr : base w L u=(z.1,L) := Prod.ext (signed_distance w z) rfl
    have vc : |v-collarGamma J φ (base w L u)|≤min (1/64) (K*r) := by
      rw [xr]
      exact ex
    have eq : (p i,s i (p i))=((u/r,L),v) := Prod.ext rfl (height i hi.le)
    have col := scaled_normal_columns g.raw g.reference valid rp hp r1 h6 E1
      (zero_le_one.trans A1) M0 W0 K0 small width (u := u) (v := v) (L := L) loc.1
      (loc.2.trans (by linarith only [δ1])) (by linarith only [loc.2,rδ]) vb hl
      (vc.trans (min_le_right ..)) (vc.trans ((min_le_left (1/64:ℝ) (K*r)).trans (by norm_num)))
      (eq ▸ Vreg i hi)
    rw [eq]
    have zz : h*u=H*(p i).1 := by change h*u=h*r*(u/r); field_simp [rp.ne']
    have err : P*h*r^2≤P*H := by dsimp [H]; nlinarith only [mul_le_of_le_one_right (mul_nonneg (mul_nonneg P0 hp.le) rp.le) r1]
    constructor
    · intro a
      exact (col.1 a).trans (mul_le_mul_of_nonneg_right (by linarith only [zz,err]) (abs_nonneg a))
    · exact col.2
  have detStep (i : ℕ) (hi : i < I) :
      0≤1-H*(p i).1/4+K₁*H ∧
      |fderiv ℝ (s (i+1)) (p (i+1)) (0,1)|≤
        (1-H*(p i).1/4+K₁*H)*|fderiv ℝ (s i) (p i) (0,1)|+K₁*H*(1+(p i).1) := by
    have bs := (amb i hi).base_increment.bound 1 (by decide)
    rw [norm_iteratedFDeriv_one] at bs
    have col := columns i hi
    have rec₀ := graph_detuning_step H0 Q0 C0 P0 D0 (mesh i hi).1
      ((sr i hi.le).differentiableAt (by decide))
      (by rw [(step i hi).1]; exact (sr (i+1) (by omega)).differentiableAt (by decide))
      ((Xreg i hi).differentiableAt (by decide)) ((Vreg i hi).differentiableAt (by simp))
      (graph i hi) (fun _ => rfl) (by change ‖fderiv ℝ (fun q => X q-q.1) (p i,s i (p i))‖≤Q*(h*r); exact bs.trans_eq (by ring))
      (by rw [(step i hi).1]; exact slope (i+1) (by omega))
      (by simpa only [abs_one,mul_one] using col.1 1) col.2
    dsimp only at rec₀
    rw [(step i hi).1] at rec₀
    exact rec₀
  have Dcol (i : ℕ) (hi : i ≤ I) :
      |fderiv ℝ (s i) (p i) (0,1)|≤ inwardJetBudget (1/4) K₁ B := by
    let z := fun i => (p i).1
    let v := fun i => |fderiv ℝ (s i) (p i) (0,1)|
    have v0 : v 0≤B := by
      have b := seed 1 (by decide)
      rw [norm_iteratedFDeriv_one] at b
      simpa [v,Prod.norm_def] using (fderiv ℝ (s 0) (p 0)).le_of_opNorm_le b ((0,1):Plane)
    exact inward_jet_bound (z := z) (v := v) (α := (1/4:ℝ)) H0 (by norm_num) K₁0 v0
      (floor i hi) (fun j hj =>
        ⟨(mesh j (lt_of_lt_of_le hj hi)).1,(mesh j (lt_of_lt_of_le hj hi)).2,
          by linarith only [(detStep j (lt_of_lt_of_le hj hi)).1],
          by have b := (detStep j (lt_of_lt_of_le hj hi)).2; dsimp [z,v]; convert b using 1; ring⟩)
  have D₁0 : 0≤D₁ := by dsimp [D₁,inwardJetBudget]; positivity
  have first (i : ℕ) (hi : i ≤ I) : ‖fderiv ℝ (s i) (p i)‖≤D₁ := by
    apply ContinuousLinearMap.opNorm_le_bound _ D₁0
    intro z
    let A := fderiv ℝ (s i) (p i)
    change |A z|≤_
    have eq : z=z.1 • ((1,0):Plane)+z.2 • ((0,1):Plane) := by ext <;> simp
    conv_lhs => rw [eq,map_add,map_smul,map_smul]
    change |z.1*A (1,0)+z.2*A (0,1)|≤_
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have b := mul_le_mul (norm_fst_le z) (slope i hi) (abs_nonneg _) (norm_nonneg z)
    have c := mul_le_mul (norm_snd_le z) (Dcol i hi) (abs_nonneg _) (norm_nonneg z)
    exact (add_le_add b c).trans_eq (by dsimp [D₁]; ring)
  have val (i : ℕ) (hi : i ≤ I) : |s i (p i)|≤A+E := by
    by_cases hin : i≤N L
    · rw [height i hi]
      exact (g.source_bounds valid rp hp M0 cap width hl ht hin).2.1.trans (le_add_of_nonneg_right E0)
    have eq : i=N L+1 := by dsimp [I] at hi; omega
    subst i
    let j := N L
    let a := bridgeInput w r (p j,s j (p j))
    have hj : j<I := by dsimp [j,I]; omega
    have law := (step j hj).2
    have aeq : a.2=(q j b).2 := height j hj.le
    have bb := g.source_bounds valid rp hp M0 cap width hl ht (le_refl (N L))
    have src : (p j,s j (p j))=phaseInput (q j) b := Prod.ext rfl (height j hj.le)
    have xa : a.1∈chartRectangle U := by
      dsimp only [a]
      rw [src,scaled_input_recovers rp]
      have ub : |(point T J φ w d r h S j b).1|≤5*U.δ/2 := by
        have := signed_distance w (point T J φ w d r h S j b)
        rw [← this,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,
          abs_of_nonneg bb.1.1.le]
        linarith only [bb.1.2,valid.1]
      exact ⟨abs_le.mp ub,⟨by linarith only [hl.1],by linarith only [hl.2]⟩⟩
    have vb : |a.2|≤A := by rw [aeq]; exact bb.2.1
    have n := (g.raw.displacement a.1 xa a.2 (vb.trans (by linarith))).2.1
    change |V (p j,s j (p j))-a.2|≤E*h at n
    rw [law] at n
    have t := norm_le_norm_sub_add (s (j+1) (p (j+1))) a.2
    exact t.trans ((add_le_add n vb).trans (by linarith only [mul_le_of_le_one_right E0 h1]))
  refine ⟨s,charts,val,⟨sr,floor,seed,first,mesh,fun i hi => (step i hi).1,graph,Xreg,
    fun i hi => (Vreg i hi).of_le (by simp),?_,?_,?_⟩⟩
  · intro i hi k k1 k7
    exact ((amb i hi).base_increment.bound k k7).trans (by
      change Q*h*r≤E₁*H
      exact (show Q*h*r=Q*H by dsimp [H]; ring).le.trans (mul_le_mul_of_nonneg_right (le_max_left Q P) H0))
  · intro i hi k k2 k7
    exact ((amb i hi).normal_high k k2 k7).trans (by
      change Q*h*r≤E₁*H
      exact (show Q*h*r=Q*H by dsimp [H]; ring).le.trans (mul_le_mul_of_nonneg_right (le_max_left Q P) H0))
  · intro i hi a
    exact ((columns i hi).1 a).trans
      (mul_le_mul_of_nonneg_right (by dsimp [E₁,bridgeNormalBudget]; gcongr; exact le_max_right Q P) (abs_nonneg a))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

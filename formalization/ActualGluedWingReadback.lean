module
public import RKPilot.GeneralTableau.ActualGluedWing
import all RKPilot.GeneralTableau.ActualGluedWing
import all RKPilot.GeneralTableau.BridgeGlueMesh
import all RKPilot.GeneralTableau.BridgeGlueOrder
import all RKPilot.GeneralTableau.BridgeGlueInterface
import all RKPilot.GeneralTableau.BridgeGlueGerm
import all RKPilot.GeneralTableau.BridgeDetuningSeam
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.Collar
import Lean.Util.CollectAxioms

/-! Read the actual pasted RK graphs in StatementA's physical coordinates
and in the outward numbering of the paper's stopped chains. -/
@[expose] public section
namespace ActualGluedWingReadback
open Set Filter Metric RKPilot RKPilot.SmallStep RKPilot.SmallStep.CompactFold Physical
open CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection BridgeDetuning
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ : ℝ} {S : Wing → Plane → ℝ} {e : Wing → Plane ≃ₜ Plane}
  {a : Wing → ℝ → ℝ} {N : Wing → ℝ → ℕ} {y : Wing → ℝ → ℝ}

def chainPoint (M : Selection) (U : Uniform) (w : Wing) (r L z : ℝ) : Plane :=
  (outward w*(r*z),M.paste U.δ w (outward w*(r*z)) L)

/-- A genuine stopped chain of the pasted graph, numbered outward from
the common section (or any supplied inner target). It stops at the *first*
crossing of the fixed overlap cut. Both original continued branches are
specified, not merely the height equation at isolated vertices. -/
structure PaperStoppedChain (T : Table n) (J : Data ρ) (U : Uniform) (w : Wing)
    (d r h L u : ℝ) (M : Selection) (k : ℕ) (z : ℕ → ℝ) : Prop where
  positive : 0 < k
  node0 : z 0 = u/r
  first : ∀ i < k, z i < (3*U.δ/4)/r
  terminal : z k ∈ Icc ((3*U.δ/4)/r) ((3*U.δ/4)/r+3*(h*r))
  nodes : ∀ i ≤ k, z i ∈ Icc 0 ((7*U.δ/8)/r)
  room : ∀ i ≤ k, ‖chainPoint M U w r L (z i)‖ ≤ d/2
  mesh : ∀ i < k, z (i+1)-z i ∈ Icc (h*r/8) (3*(h*r))
  inward : ∀ i < k, ∀ out,
    branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h
      (chainPoint M U w r L (z (i+1))) out ↔ out = chainPoint M U w r L (z i)
  return_branch : ∀ i < k, ∀ pre,
    branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L)) U.stageRegion (-w.sign) h
      (chainPoint M U w r L (z i)) pre ↔ pre = chainPoint M U w r L (z (i+1))

/-- On a seam use the representation with the smaller number of images.
This removes the one possible extra terminal cell, with no change in
the physical target or its height. -/
theorem first_stopped_phase (w : Wing)
    (g : GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) {L u : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (hu : u ∈ Icc 0 (U.δ/2)) :
    ∃ k ∈ Icc 1 (N w L+1), ∃ t ∈ Ico (3*U.δ/4) (a w L),
      (phaseImage T J φ w d r h (S w) k (t,L)).1 = u := by
  let lo := 3*U.δ/4
  let f := g.hessian.mixed.family
  let q := phaseImage T J φ w d r h (S w)
  obtain ⟨j,hj,t,ht,hit⟩ := g.hessian.mixed.reads rp (b := (u,L)) hl
    ⟨hu.1,by linarith [hu.2,f.length_pos L hl,valid.1]⟩
  change j ≤ N w L+1 at hj
  change t ∈ Icc lo (a w L) at ht
  change (q j (t,L)).1 = u at hit
  have nonzero {i : ℕ} {v : ℝ} (hv : lo ≤ v) (eq : (q i (v,L)).1 = u) : 0 < i := by
    by_contra! fail
    obtain rfl := Nat.eq_zero_of_le_zero fail
    change (phaseImage T J φ w d r h (S w) 0 (v,L)).1 = u at eq
    rw [launch_radius] at eq
    dsimp [lo] at hv
    linarith [hv,hu.2,valid.1]
  rcases lt_or_eq_of_le ht.2 with h|h
  · exact ⟨j,⟨nonzero ht.1 hit,hj⟩,t,⟨ht.1,h⟩,hit⟩
  · subst t
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (nonzero ht.1 hit).ne'
    have seam := congrArg Prod.fst ((f.stack rp hl).seam i (by omega))
    change (q (i+1) (a w L,L)).1 = (q i (lo,L)).1 at seam
    have same := seam.symm.trans hit
    exact ⟨i,⟨nonzero le_rfl same,by omega⟩,lo,⟨le_rfl,f.length_pos L hl⟩,same⟩

theorem paper_stopped_chain (w : Wing)
    (g : GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) {L u : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (hu : u ∈ Icc 0 (U.δ/2)) :
    ∃ k ∈ Icc 1 (N w L+1), ∃ z : ℕ → ℝ,
      PaperStoppedChain T J U w d r h L u (gluedSelection T J φ U d r h S a N) k z := by
  let M := gluedSelection T J φ U d r h S a N
  let lo := 3*U.δ/4
  let f := g.hessian.mixed.family
  let q := phaseImage T J φ w d r h (S w)
  obtain ⟨k,hk,t,ht,hit⟩ := first_stopped_phase w g valid rp hl hu
  have kp := hk.1
  have kn := hk.2
  have ht' : t ∈ Icc lo (a w L) := ⟨ht.1,ht.2.le⟩
  let p := fun i => point T J φ w d r h (S w) i (t,L)
  let z := fun j : ℕ => (q (k-j) (t,L)).1/r
  have st := f.stack rp hl
  have launch := launch_radius (T := T) (J := J) (φ := φ) (w := w) (d := d) (r := r) (h := h) (S := S w) t L
  have phys (j : ℕ) (hj : j ≤ k) : chainPoint M U w r L (z j) = p (k-j) := by
    have read := g.readings L hl (k-j) (by omega) t ht'
    have cancel : r*z j = radius w (p (k-j)) := by dsimp [z,q,p,phaseImage]; field_simp [rp.ne']
    unfold chainPoint
    rw [cancel]
    have sign : outward w*(outward w*radius w (p (k-j))) = radius w (p (k-j)) := by
      cases w <;> simp [outward]
    rw [gluedSelection_paste,sign]
    exact read.symm
  have edge (i : ℕ) (hi : i ≤ N w L) := g.mesh.edges L hl t ht' i hi
  have lastBand : a w L ≤ 7*U.δ/8 := (g.launch_band L hl).2.le
  refine ⟨k,hk,z,⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp [z]; rw [hit]
  · intro j hj
    have i1 : 1 ≤ k-j := by omega
    have ord := st.earlier (i := 1) (j := k-j) i1 (by omega) ht'
    have strict := st.ordered 1 (by omega) ht' st.right_mem ht.2
    have same := congrArg Prod.fst (st.seam 0 (Nat.zero_le _))
    change (q 1 (a w L,L)).1 = (q 0 (lo,L)).1 at same
    rw [launch_radius] at same
    exact div_lt_div_of_pos_right (ord.trans_lt (strict.trans_eq same)) rp
  · have e0 := (g.mesh.edges L hl (a w L) ⟨(f.length_pos L hl).le,le_rfl⟩ 0 (Nat.zero_le _)).1.2
    have same := congrArg Prod.fst (st.seam 0 (Nat.zero_le _))
    change (q 1 (a w L,L)).1 = (q 0 (lo,L)).1 at same
    change (q 0 (a w L,L)).1-(q 1 (a w L,L)).1 ≤ _ at e0
    rw [same,launch_radius,launch_radius] at e0
    change ((q (k-k) (t,L)).1/r) ∈ _
    rw [Nat.sub_self,launch_radius]
    refine ⟨div_le_div_of_nonneg_right ht.1 rp.le,?_⟩
    apply (div_le_iff₀ rp).mpr
    have c : (lo/r+3*(h*r))*r = lo+3*(h*r^2) := by field_simp [rp.ne']
    rw [c]; linarith only [ht.2,e0]
  · intro j hj
    have low := st.earlier (i := k-j) (j := k) (Nat.sub_le ..) hk.2 ht'
    have up := st.earlier (i := 0) (j := k-j) (Nat.zero_le _) (by omega) ht'
    change (q k (t,L)).1 ≤ (q (k-j) (t,L)).1 at low
    rw [hit] at low
    change (q (k-j) (t,L)).1 ≤ (q 0 (t,L)).1 at up
    rw [launch] at up
    exact ⟨div_nonneg (hu.1.trans low) rp.le,div_le_div_of_nonneg_right (up.trans (ht'.2.trans lastBand)) rp.le⟩
  · intro j hj
    rw [phys j hj]
    by_cases ii : k-j ≤ N w L
    · exact (edge (k-j) ii).2.1
    · have eq : k-j = N w L+1 := by omega
      rw [eq]; exact (edge (N w L) le_rfl).2.2.1
  · intro j hj
    have i : k-(j+1) ≤ N w L := by omega
    have eq : k-j = (k-(j+1))+1 := by omega
    have dd := (edge (k-(j+1)) i).1
    change (q (k-(j+1)) (t,L)).1-(q (k-(j+1)+1) (t,L)).1 ∈ _ at dd
    change (q (k-(j+1)) (t,L)).1/r-(q (k-j) (t,L)).1/r ∈ _
    rw [eq,← sub_div]
    exact ⟨(le_div_iff₀ rp).mpr (by nlinarith only [dd.1]),(div_le_iff₀ rp).mpr (by nlinarith only [dd.2])⟩
  · intro j hj out
    have i : k-(j+1) ≤ N w L := by omega
    have eq : k-j = (k-(j+1))+1 := by omega
    rw [phys _ (by omega),phys _ (by omega),eq]
    exact (f.arc L hl).edge (k-(j+1)) i t ht' out
  · intro j hj pre
    have i : k-(j+1) ≤ N w L := by omega
    have eq : k-j = (k-(j+1))+1 := by omega
    rw [phys _ (by omega),phys _ (by omega),eq]
    exact (edge (k-(j+1)) i).2.2.2 pre

/-- The return branch is unique at each physical target, so two first
stops with the same target cannot select different nodes or a different
terminal cell. -/
theorem PaperStoppedChain.unique {M : Selection} {w : Wing} {L u : ℝ}
    {k k' : ℕ} {z z' : ℕ → ℝ} (rp : 0 < r)
    (c : PaperStoppedChain T J U w d r h L u M k z)
    (c' : PaperStoppedChain T J U w d r h L u M k' z') :
    k = k' ∧ ∀ j ≤ k, z j = z' j := by
  have same (i : ℕ) (hi : i ≤ k) (hi' : i ≤ k') : z i = z' i := by
    induction i with
    | zero => exact c.node0.trans c'.node0.symm
    | succ i ih =>
      have prev := ih (by omega) (by omega)
      have actual := (c'.return_branch i (by omega) _).mpr rfl
      rw [← prev] at actual
      have p := (c.return_branch i (by omega) _).mp actual
      have x := congrArg Prod.fst p
      change outward w*(r*z' (i+1)) = outward w*(r*z (i+1)) at x
      have nz : outward w ≠ 0 := by cases w <;> norm_num [outward]
      exact (mul_left_cancel₀ rp.ne' (mul_left_cancel₀ nz x)).symm
  have count : k = k' := by
    rcases lt_trichotomy k k' with lt|eq|gt
    · have b := c'.first k lt
      rw [← same k le_rfl lt.le] at b
      exact (not_lt_of_ge c.terminal.1 b).elim
    · exact eq
    · have b := c.first k' gt
      rw [same k' gt.le le_rfl] at b
      exact (not_lt_of_ge c'.terminal.1 b).elim
  exact ⟨count,fun j hj => same j hj (count ▸ hj)⟩

/-- Read the step directions as the original positive-step RK branch and
its true contained inverse, for each of the two wings. -/
theorem PaperStoppedChain.original_directions {M : Selection} {w : Wing} {L u : ℝ}
    {k : ℕ} {z : ℕ → ℝ} (c : PaperStoppedChain T J U w d r h L u M k z)
    {i : ℕ} (hi : i < k) :
    let p := chainPoint M U w r L (z (i+1))
    let q := chainPoint M U w r L (z i)
    let V := vector J (r^2) (r^2*L)
    match w with
    | .attracting => branch T V U.stageRegion 1 h p q ∧ branch (inverseTable T) V U.stageRegion (-1) h q p
    | .repelling => branch T V U.stageRegion 1 h q p ∧ branch (inverseTable T) V U.stageRegion (-1) h p q := by
  have fw := (c.inward i hi _).mpr rfl
  have bw := (c.return_branch i hi _).mpr rfl
  cases w
  · exact ⟨fw,by simpa only [oriented,Wing.sign] using bw⟩
  · exact ⟨by simpa only [oriented,Wing.sign,twice_inverse,neg_neg] using bw,fw⟩

/-- The number of cells has the natural inverse-mesh bound. -/
theorem PaperStoppedChain.length_bound {M : Selection} {w : Wing} {L u : ℝ}
    {k : ℕ} {z : ℕ → ℝ} (c : PaperStoppedChain T J U w d r h L u M k z)
    (rp : 0 < r) :
    (k:ℝ)*(h*r/8) ≤ z k-z 0 ∧ z k-z 0 ≤ (k:ℝ)*(3*(h*r)) ∧
      (k:ℝ)*(h*r) ≤ 7*U.δ/r := by
  have sum (i : ℕ) (hi : i ≤ k) :
      (i:ℝ)*(h*r/8) ≤ z i-z 0 ∧ z i-z 0 ≤ (i:ℝ)*(3*(h*r)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := c.mesh i (by omega)
      have p := ih (by omega)
      simp only [Nat.cast_succ]
      exact ⟨by linarith only [e.1,p.1],by linarith only [e.2,p.2]⟩
  have v := sum k le_rfl
  have endpt := (c.nodes k le_rfl).2
  have zero := (c.nodes 0 (Nat.zero_le _)).1
  refine ⟨v.1,v.2,?_⟩
  linarith only [v.1,endpt,zero,show ((7*U.δ/8)/r)*8 = 7*U.δ/r by field_simp [rp.ne']]

/-- At every physical point of the paper's pasted domain, both original
zero-step continuations exist uniquely in the common stage region. -/
theorem pasted_branches (w : Wing)
    (g : GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    {x L : ℝ} (hx : x ∈ collar U.δ w ∪ bridge U.δ w) (hl : L ∈ Icc U.Llo U.Lhi) :
    let M := gluedSelection T J φ U d r h S a N
    let p := (x,M.paste U.δ w x L)
    let V := vector J (r^2) (r^2*L)
    p ∈ U.stageRegion ∧ (∃! q, branch T V U.stageRegion 1 h p q) ∧
      (∃! q, branch (inverseTable T) V U.stageRegion (-1) h p q) := by
  have range : outward w*x ∈ Icc 0 (2*U.δ) := by
    rcases hx with hx|hx <;> cases w <;> simp only [collar,bridge,outward,neg_one_mul,one_mul,mem_Icc] at hx ⊢ <;>
      constructor <;> linarith only [hx.1,hx.2]
  have eq : outward w*(outward w*x) = x := by cases w <;> simp [outward]
  have br := g.branches L hl (outward w*x) range
  dsimp only at br
  rw [eq,← gluedSelection_paste (T := T) (J := J) (φ := φ) (U := U) (d := d) (r := r) (h := h)
    (S := S) (a := a) (N := N) w x L] at br
  exact br

/-- The chosen section split is literally StatementA.split, in physical
height units. The two-jet bound needed later in the root argument is now
a bound on this one pasted Selection, with no assumption of matching. -/
theorem pasted_split_bounds
    (g : ∀ w, GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) :
    let M := gluedSelection T J φ U d r h S a N
    let I := Icc U.Llo U.Lhi
    let Δ := fun L : ℝ => split M r (r^2*L)
    ContDiffOn ℝ 2 Δ I ∧ ∀ L ∈ I,
      Δ L = y .repelling L-y .attracting L ∧
      |derivWithin Δ I L| ≤ 2*B*r^3 ∧
      |derivWithin (derivWithin Δ I) I L| ≤ 2*Bₗₗ*r^3 := by
  let M := gluedSelection T J φ U d r h S a N
  let I := Icc U.Llo U.Lhi
  let Δ := fun L : ℝ => split M r (r^2*L)
  have eq : EqOn Δ (y .repelling-y .attracting) I := by
    intro L hl
    have cancel : r^2*L/r^2 = L := by field_simp [rp.ne']
    unfold Δ split
    rw [cancel]
    change gluedHeight T J φ U .repelling d r h (S .repelling) (a .repelling) (N .repelling) (outward .repelling*0,L) -
      gluedHeight T J φ U .attracting d r h (S .attracting) (a .attracting) (N .attracting) (outward .attracting*0,L) = _
    rw [mul_zero,mul_zero,(g _).section_eq L hl,(g _).section_eq L hl]
    rfl
  have reg (w : Wing) := (g w).hessian.mixed.smooth
  have first : EqOn (derivWithin Δ I) (derivWithin (y .repelling) I-derivWithin (y .attracting) I) I := by
    intro L hl
    exact (derivWithin_congr eq (eq hl)).trans
      (derivWithin_sub ((reg _).differentiableOn (by decide) L hl) ((reg _).differentiableOn (by decide) L hl))
  have der (w : Wing) := (reg w).derivWithin (m := 1) (uniqueDiffOn_Icc valid.2.1) (by decide)
  refine ⟨((reg _).sub (reg _)).congr eq,?_⟩
  intro L hl
  have b (w) := (g w).hessian.mixed.section_bounds L hl
  have second := (derivWithin_congr first (first hl)).trans
    (derivWithin_sub ((der _).differentiableOn (by decide) L hl) ((der _).differentiableOn (by decide) L hl))
  refine ⟨eq hl,?_,?_⟩
  · rw [first hl]; exact (abs_sub ..).trans (by linarith only [(b .repelling).1,(b .attracting).1])
  · rw [second]; exact (abs_sub ..).trans (by linarith only [(b .repelling).2.1,(b .attracting).2.1])

/-- Uniform paper-numbered chains and the split Hessian on both actual
wings, all before any choice of a flow comparator or a matched rule. -/
theorem uniform_stopped_matching_interface {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ Bₘ > (0:ℝ), ∃ Bᵥ > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H,
        ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
          (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
          let T := F.atParam θ
          let M := gluedSelection T J (φ J) U d r h S a N
          let I := Icc U.Llo U.Lhi
          (∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w) ∧
            (∀ x ∈ collar U.δ w ∩ bridge U.δ w, ∀ L ∈ I, M.m w x L = M.u w x L) ∧
            ContDiffOn ℝ 2 (Function.uncurry (M.u w)) (bridge U.δ w ×ˢ I) ∧
            ∀ L ∈ I, ∀ u ∈ Icc 0 (U.δ/2),
              ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j) ∧
          let Δ := fun L : ℝ => split M r (r^2*L)
          ContDiffOn ℝ 2 Δ I ∧ ∀ L ∈ I,
            Δ L = y .repelling L-y .attracting L ∧
            |derivWithin Δ I L| ≤ 2*B*r^3 ∧
            |derivWithin (derivWithin Δ I) I L| ≤ 2*Bₗₗ*r^3 := by
  obtain ⟨R,rp,H,hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,sel⟩ :=
    uniform_actual_glued_wings hΩ hn F CW A₀ ℓ₀
  refine ⟨R,rp,H,hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,?_⟩
  intro J hj θ r hr h ht
  obtain ⟨S,e,a,N,y,spec⟩ := sel J hj θ r hr h ht
  have wings := fun w => (spec w).1
  refine ⟨S,e,a,N,y,?_,pasted_split_bounds wings valid hr.1⟩
  intro w
  refine ⟨wings w,(spec w).2.1,(spec w).2.2.1,?_⟩
  intro L hl u hu
  obtain ⟨k,_,z,c⟩ := paper_stopped_chain w (wings w) valid hr.1 hl hu
  exact ⟨k,z,c,fun _ _ c' => c.unique hr.1 c'⟩

#check uniform_stopped_matching_interface
#check GluedWing.mesh
#check GluedWing.branches
#check GluedWing.centered
#check PaperStoppedChain.terminal
#check PaperStoppedChain.mesh
#check PaperStoppedChain.original_directions
#check PaperStoppedChain.unique
#check PaperStoppedChain.length_bound
#check pasted_branches
#check pasted_split_bounds

#print axioms continued_endpoint_error
#print axioms collar_choice_height
#print axioms launch_inward_drop
#print axioms actual_launch_excess
#print axioms retained_mesh
#print axioms contained_reverse
#print axioms SectionFamily.glued_germ
#print axioms HessianWing.glued_hessian_at
#print axioms uniform_actual_glued_wings
#print axioms paper_stopped_chain
#print axioms PaperStoppedChain.unique
#print axioms pasted_split_bounds
#print axioms uniform_stopped_matching_interface

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`RKPilot.GeneralTableau.BridgeGlueOrder, `RKPilot.GeneralTableau.BridgeGlueGerm,
    `RKPilot.GeneralTableau.BridgeGlueInterface, `RKPilot.GeneralTableau.BridgeGlueMesh,
    `RKPilot.GeneralTableau.ActualGluedWing]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    let owned := match env.getModuleIdxFor? name with
      | some i => modules.contains env.header.moduleNames[i.toNat]!
      | none => (`ActualGluedWingReadback : Name).isPrefixOf name
    unless owned do continue
    if info.isAxiom then throwError "New axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if info matches .thmInfo _ then count := count + 1
  let required := [``uniform_actual_glued_wings, ``uniform_actual_centered_hessian,
    ``SectionFamily.stack, ``ArcStack.fibre, ``SectionFamily.overlap_point, ``SectionFamily.launch_band,
    ``SectionFamily.glued_eq, ``SectionFamily.glued_germ, ``seam_germ, ``seam_target_jet,
    ``MixedWing.glued_regular, ``HessianWing.glued_hessian_at, ``iteratedFDerivWithin_eq_iteratedFDeriv,
    ``continued_endpoint_error, ``collar_choice_height, ``launch_inward_drop, ``actual_launch_excess,
    ``retained_mesh, ``contained_reverse, ``ActualInnerTube.physical_step, ``ActualInnerTube.center_step,
    ``ActualInnerTube.retain, ``bounded_actual_step, ``arc_edge_mesh, ``StagePath.reverse, ``stage_path,
    ``paper_stopped_chain, ``first_stopped_phase, ``PaperStoppedChain.unique, ``gluedSelection_agrees,
    ``gluedSelection_paste, ``pasted_split_bounds]
  let mut pending := [``uniform_stopped_matching_interface]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some i := env.getModuleIdxFor? name then
      unless (`RKPilot : Name).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    if let some info := env.find? name then pending := info.getUsedConstantsAsSet.toList ++ pending
  let missing := required.filter (!seen.contains ·)
  unless missing.isEmpty do throwError "Missing proof dependencies {missing}"
  logInfo m!"Audited {count} new theorem declarations and {required.length} essential dependencies of the uniform stopped matching interface."

end
end ActualGluedWingReadback

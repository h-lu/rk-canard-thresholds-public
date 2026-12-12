module
public import RKPilot.GeneralTableau.BridgeGlueInterface
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.ActualTangent

/-! Recover the physical mesh on the very same Hessian witnesses. The
public Hessian theorem packages the collar and section family, not the
internal retention certificate. We re-establish that certificate using
the true branch, the collar drift and the normal balance; no new
selection of an invariant graph is made. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {T : Table n} {J : Data ρ}
  {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
  {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ} {d r h C ℓ : ℝ}

/-- First-order consistency on a contained branch, without requiring a new
stage path centered in a smaller ball. The given path supplies its actual
endpoint rows. -/
theorem continued_endpoint_error {V : Plane → Plane} {q p : Plane} {B K σ : ℝ}
    (br : branch T V (ball 0 d) σ h q p) (hp : 0 ≤ h)
    (rows : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B) (one : ∑ j, T.2.1 j = 1)
    (Kp : 0 ≤ K) (small : |σ*h| * B*K ≤ 1/2)
    (lip : ∀ s t, ‖s‖ ≤ d → ‖t‖ ≤ d → ‖V s-V t‖ ≤ K*‖s-t‖) :
    ‖p-q-(σ*h) • V q‖ ≤ 2*B^2*K*(σ*h)^2*‖V q‖ := by
  have bn : 0 ≤ B := (show 0 ≤ ∑ j, |T.2.1 j| by positivity).trans wt
  have nn : Nonempty (Fin n) := by
    by_contra hn
    have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    simp at one
  obtain ⟨j⟩ := nn
  obtain ⟨s,_,init,path,out⟩ := br
  have qd : ‖q‖ ≤ d := by
    have b := (path 0 ⟨le_rfl,hp⟩).2.1 j
    rw [init j,mem_ball_zero_iff] at b
    exact b.le
  let τ := σ*h
  let b := s h
  let m := ‖b-(fun _ : Fin n => q)‖
  have bd (i) : ‖b i‖ ≤ d := (mem_ball_zero_iff.mp ((path h ⟨hp,le_rfl⟩).2.1 i)).le
  have dist (i : Fin n) : ‖b i-q‖ ≤ m := norm_le_pi_norm (b-(fun _ : Fin n => q)) i
  have rate (i : Fin n) : ‖V (b i)‖ ≤ ‖V q‖+K*m :=
    (norm_le_norm_sub_add (V (b i)) (V q)).trans
      (by linarith only [(lip _ _ (bd i) qd).trans (mul_le_mul_of_nonneg_left (dist i) Kp)])
  have row (i : Fin n) : ‖b i-q‖ ≤ |τ| *(B*(‖V q‖+K*m)) := by
    have eq := (path h ⟨hp,le_rfl⟩).1 i
    change b i = q+τ • ∑ j, T.1 i j • V (b j) at eq
    rw [eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (weighted_sum _ _ (rows i) (by positivity) rate) (abs_nonneg _)
  have mb : m ≤ |τ| *(B*(‖V q‖+K*m)) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact row
  have ms : m ≤ 2*|τ| * B*‖V q‖ := by
    nlinarith only [mb,mul_le_mul_of_nonneg_right small (norm_nonneg (b-(fun _ : Fin n => q)))]
  have cst : ∑ j, T.2.1 j • V q = V q := by rw [← Finset.sum_smul,one,one_smul]
  have form : p-q-τ • V q = τ • ∑ j, T.2.1 j • (V (b j)-V q) := by
    rw [out]
    simp only [stepOutput,add_sub_cancel_left,smul_sub,Finset.sum_sub_distrib,cst,b,τ]
  rw [form,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |τ| *(B*(K*m)) := mul_le_mul_of_nonneg_left
      (weighted_sum _ _ wt (by positivity) (fun i => (lip _ _ (bd i) qd).trans (mul_le_mul_of_nonneg_left (dist i) Kp))) (abs_nonneg _)
    _ ≤ |τ| *(B*(K*(2*|τ| * B*‖V q‖))) := by gcongr
    _ = _ := by rw [show (σ*h)^2 = |τ|^2 by simp only [τ,sq_abs]]; ring

/-- A uniform divided height on the actual collar follows from its true
forward drift, even though the parent's existential cutoff strip budget
is not exported as a uniform constant. -/
theorem collar_choice_height {a₀ K B W L : ℝ}
    (box : FieldBox Ω ρ G a₀ K (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (hj : J ∈ G)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid) (crit : critical J U φ)
    (region : U.stageRegion = ball 0 d) (da : d ≤ a₀)
    (rv : r^2 ∈ Ioc 0 1) (hp : 0 < h) (vp : r^2 ≤ a₀) (la : |r^2*L| ≤ a₀)
    (width : |L| ≤ W) (rows : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (one : ∑ j, T.2.1 j = 1) (small : h*B*K ≤ 1/2) (err : 2*B^2*K*h ≤ 1/2)
    {x : ℝ} (hx : x ∈ collar U.δ w) (hl : L ∈ Icc U.Llo U.Lhi) :
    |S (x,L)| ≤ 4*U.driftHi+2*K+2*(1+W) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := c
  let z : Plane := (x,L)
  let ν := r^2
  have Kp := zero_le_one.trans box.bound_one
  have Wp := (abs_nonneg L).trans width
  have νp : 0 < ν := rv.1
  let p := collarGraphPoint φ ν S z
  let dest := collarGraphPoint φ ν S (forwardCollarBase w e z)
  let V := vector J ν (ν*L)
  have hz : z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi := ⟨hx,hl⟩
  have pd : ‖p‖ ≤ d := (mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 (g.region _ hz))).le
  have bd : ‖coords p ν (ν*L)‖ ≤ a₀ := coords_le (pd.trans da) (by rwa [abs_of_nonneg rv.1.le]) la
  have hb : (x,φ x) ∈ U.stageRegion := valid.2.2.2.2.2.2.2
    ((crit.2.2 x (by cases w <;> simp only [collar,mem_Icc] at hx ⊢ <;> constructor <;> linarith [hx.1,hx.2,valid.1])).2)
  have cd : ‖((x,φ x):Plane)‖ ≤ a₀ := (mem_ball_zero_iff.mp (region ▸ hb)).le.trans da
  have pos := box.radius_pos
  have lip := (field_slice hΩ hn box (by norm_num) hj ⟨rv.1.le,rv.2⟩ vp la).lip
  have br : branch T V U.stageRegion 1 h p dest := ((g.location.physical_branches hz).2.2.2.2.1 _).mpr rfl
  rw [region] at br
  have raw := continued_endpoint_error (T := T) (V := V) (σ := 1)
    br hp.le rows wt one
      (zero_le_one.trans box.bound_one) (by simpa [abs_of_pos hp] using small)
      (fun s t hs ht => lip s t (hs.trans da) (ht.trans da))
  have er : |dest.1-p.1-h*(parts J ν (ν*L) p).1| ≤ 2*B^2*K*h^2*‖V p‖ := by
    simpa [V,vector] using (norm_fst_le _).trans raw
  let f := (parts J ν (ν*L) p).1
  have drift := g.drift _ hz
  have ab : |dest.1-p.1| ≤ U.driftHi*h*ν := by
    have lo : 0 ≤ dest.1-p.1 := (mul_nonneg (mul_nonneg valid.2.2.2.1.le hp.le) rv.1.le).trans drift.1
    rw [abs_of_nonneg lo]
    exact drift.2
  have speed : ‖V p‖ ≤ |f|+ν*K := by
    have b := (norm_snd_le _).trans (box.bounded J hj _ _ _ bd)
    apply norm_prod_le_iff.mpr
    refine ⟨le_add_of_nonneg_right (mul_nonneg νp.le Kp),?_⟩
    change |ν*(parts J ν (ν*L) p).2| ≤ _
    rw [abs_mul,abs_of_pos rv.1]
    exact (mul_le_mul_of_nonneg_left b rv.1.le).trans (le_add_of_nonneg_left (abs_nonneg f))
  have fbd : |f| ≤ (2*U.driftHi+K)*ν := by
    have tri := (abs_sub_le (h*f) (dest.1-p.1) 0)
    rw [sub_zero,sub_zero,abs_sub_comm (h*f),abs_mul,abs_of_pos hp] at tri
    change |dest.1-p.1-h*f| ≤ _ at er
    have t : h*|f| ≤ U.driftHi*h*ν+2*B^2*K*h^2*‖V p‖ := by
      linarith only [tri,er,ab]
    have t' : |f| ≤ U.driftHi*ν+(2*B^2*K*h)*‖V p‖ :=
      le_of_mul_le_mul_left (by nlinarith only [t]) hp
    nlinarith only [t',mul_le_mul_of_nonneg_right err (norm_nonneg (V p)),speed]
  have crit0 : (parts J 0 0 (x,φ x)).1 = 0 := (crit.2.2 x (by
    cases w <;> simp only [collar,mem_Icc] at hx ⊢ <;> constructor <;> linarith [hx.1,hx.2,valid.1])).1
  let b := p.2-φ x
  have transverse := box.transverse J hj p (x,φ x) ν 0 (ν*L) 0 rfl bd
    (coords_le cd (by simp [pos.le]) (by simp [pos.le]))
  rw [crit0,add_zero] at transverse
  have dist : ‖coords p ν (ν*L)-coords (x,φ x) 0 0‖ ≤ |b|+ν*(1+W) := by
    rw [coords_sub,sub_zero,sub_zero]
    apply coords_le
    · apply norm_prod_le_iff.mpr
      exact ⟨by change |x-x| ≤ _; rw [sub_self,abs_zero]; exact add_nonneg (abs_nonneg b) (mul_nonneg νp.le (by linarith)),
        le_add_of_nonneg_right (mul_nonneg νp.le (by linarith))⟩
    · rw [abs_of_nonneg rv.1.le]; nlinarith only [abs_nonneg b,mul_nonneg rv.1.le ((abs_nonneg L).trans width)]
    · rw [abs_mul,abs_of_nonneg rv.1.le]; nlinarith only [mul_le_mul_of_nonneg_left width rv.1.le,abs_nonneg b]
  have tb : |b+f| ≤ (1/128:ℝ)*(|b|+ν*(1+W)) := by
    have t := transverse.trans (mul_le_mul_of_nonneg_left dist (by norm_num))
    have eq : b+f = p.2+(parts J ν (ν*L) p).1-φ x := by dsimp [b,f]; ring
    rw [eq]; exact t
  have tb' : |b| ≤ (4*U.driftHi+2*K+2*(1+W))*ν := by
    have tri := abs_add_le (b+f) (-f)
    rw [add_neg_cancel_right,abs_neg] at tri
    nlinarith only [tb,tri,fbd,abs_nonneg b,
      mul_nonneg rv.1.le (show 0 ≤ 1+W by linarith only [(abs_nonneg L).trans width])]
  have eq : b = ν*S z := by dsimp [b,p,collarGraphPoint,chartInput,liftHeight,z]; ring
  rw [eq,abs_mul,abs_of_pos rv.1] at tb'
  exact le_of_mul_le_mul_left (by nlinarith only [tb']) rv.1

/-- An inward step from the actual launch arc stays on the physical
collar, with the same drift bound as the forward branch. -/
theorem launch_inward_drop (f : SectionFamily T J φ U w d r h C S e a N y)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid)
    (small : U.driftHi*h*r^2 < U.δ/8)
    {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc (3*U.δ/4) (a L)) :
    inward w e L t ∈ Icc (U.δ/2) U.δ ∧
      t-inward w e L t ∈ Icc (U.driftLo*h*r^2) (U.driftHi*h*r^2) := by
  have band := f.launch_band c valid small hl
  have dp := valid.1
  have ht' := in_collar (U := U) w dp (u := t) ⟨by linarith [ht.1],ht.2.trans (band.2.le.trans (by linarith))⟩ hl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := c
  have top : inward w e L t ≤ 3*U.δ/4 := (f.order L hl).monotone ht.2 |>.trans_eq (f.endpoint L hl)
  cases w with
  | attracting =>
    have drift := g.drift _ ht'
    simp only [forwardCollarBase, base, outward, neg_one_mul, sub_neg_eq_add] at drift
    change -1*(e (base .attracting L t)).1 ∈ Icc (U.δ/2) U.δ ∧
      t-(-1*(e (base .attracting L t)).1) ∈ Icc _ _
    change -1*(e (base .attracting L t)).1 ≤ _ at top
    simp only [base,outward,neg_one_mul] at top ⊢
    exact ⟨⟨by linarith only [ht.1,drift.2,small,dp],by linarith⟩,
      ⟨by linarith only [drift.1],by linarith only [drift.2]⟩⟩
  | repelling =>
    have b0 := in_collar (U := U) .repelling dp (u := U.δ/2)
      (show U.δ/2 ∈ Icc (U.δ/2) U.δ by constructor <;> linarith) hl
    have drift0 := (g.drift _ b0).2
    simp only [forwardCollarBase,base,outward,one_mul] at drift0
    have before : predecessor .repelling e (U.δ/2,L) ≤ t := by
      change 1*(e.symm (base .repelling L (U.δ/2))).1 ≤ t
      simp only [base,outward,one_mul]
      linarith only [drift0,small,ht.1,dp]
    have lower : U.δ/2 ≤ inward .repelling e L t :=
      ((predecessor_inward (w := .repelling)
        (show CollarChoice T J φ U .repelling d r h ℓ S e from ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩) (U.δ/2,L)).2).symm.trans_le
        ((f.order L hl).monotone before)
    have range : inward .repelling e L t ∈ Icc (U.δ/2) U.δ := ⟨lower,top.trans (by linarith)⟩
    have dt := g.drift _ (in_collar .repelling dp range hl)
    have hb : base .repelling L (inward .repelling e L t) = e (base .repelling L t) :=
      rebase (g.location.endpoint _ (g.location.chart.fixed.normal.2.1 ht')).1
    rw [hb,show forwardCollarBase .repelling e = e.symm from rfl,e.symm_apply_apply] at dt
    exact ⟨range, by simpa only [base, inward, OverlapOrbit.radius, outward, one_mul,mem_Icc] using dt⟩

/-- The raw physical-step estimate on a fixed bounded divided strip.
This will be obtained from physical_step, with a common small-stage ball,
not postulated on a glued graph. -/
def BoundedActualStep (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d r h L A E : ℝ) : Prop :=
  ∀ p, radius w p ∈ Ioc 0 U.δ → |dividedHeight φ (r^2) p| ≤ A →
    let dest := advance T J d (r^2) h L w p
    (∀ q, branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h p q ↔ q = dest) ∧
      StepBounds J φ (p.1,L) (dividedHeight φ (r^2) p) (r^2) h (w.sign*h) E dest

private theorem bounded_actual_step {a₀ K D B A L : ℝ}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (box : FieldBox Ω ρ G a₀ K (1/128)) (hj : J ∈ G) (dp : 0 < d) (da : d ≤ a₀)
    (region : U.stageRegion = ball 0 d) (geo : ActualTangent.StripGeometry J φ U.δ d D)
    (valid : U.valid) (rv : r^2 ∈ Ioc 0 1) (hh : h ∈ Ioc 0 1)
    (A1 : 1 ≤ A) (width : |L| ≤ A) (Dp : 0 ≤ D) (B1 : 1 ≤ B)
    (room : r^2*(2*A) ≤ d/8) (small : h*B*K ≤ 1/2) (stay : h*B*K ≤ U.δ/2)
    (reg : ∀ p, ‖p‖ ≤ a₀ → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ∀ p, ‖p‖ < a₀ → ‖fderiv ℝ (physicalRates J) p‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a₀/4 → ‖q‖ ≤ 3*a₀/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (row : A06.RowBound (oriented T w).1 B) (wt : ∑ j, |(oriented T w).2.1 j| ≤ B)
    (one : ∑ j, (oriented T w).2.1 j = 1) :
    BoundedActualStep T J φ U w d r h L A (stepConstant B D K A) := by
  intro p loc size
  let v := dividedHeight φ (r^2) p
  let z := (p.1,L)
  have dir : ‖(((0,v),(1,L)) : Plane × Plane)‖ ≤ A := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨by simpa using (zero_le_one.trans A1),size⟩,
      norm_prod_le_iff.mpr ⟨by simpa using A1,width⟩⟩
  have hx := (radius_abs w p loc.1.le).trans_le loc.2
  obtain ⟨actual,est⟩ := physical_step (w := w) (z := z) hΩ hn box (by norm_num) hj dp da region geo valid.1 hx
    dir A1 Dp B1 rv hh room small stay reg db lip row wt one
  have src : chartInput φ (r^2) v z = p := by
    refine Prod.ext rfl ?_
    change φ p.1+r^2*((p.2-φ p.1)/r^2) = p.2
    have nz : r ≠ 0 := by intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at rv; exact (lt_irrefl 0) rv.1
    field_simp [nz]; ring
  have dest : chartOutput (oriented T w) J φ d (r^2) (w.sign*h) v z =
      advance T J d (r^2) h L w p := by
    simp only [chartOutput,chartStages,advance,src]; rfl
  rw [dest] at actual est
  rw [src] at actual
  exact ⟨actual,est⟩

/-- The sharp entrance value follows from the true collar step and
the already established first graph jet, with no h-dependent inverse
normal gap. -/
theorem actual_launch_excess {A E M L t : ℝ}
    (f : SectionFamily T J φ U w d r h C S e a N y)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid)
    (rp : 0 < r) (hp : 0 < h) (ℓp : 0 ≤ ℓ)
    (small : U.driftHi*h*r^2 < U.δ/8) (absorb : E*h ≤ 1/2)
    (ref : InnerReference.Bounds J φ U.δ M)
    (raw : BoundedActualStep T J φ U w d r h L A E)
    (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc (3*U.δ/4) (a L))
    (size : |S (base w L t)| ≤ A) :
    |S (base w L t)-collarGamma J φ (base w L t)| ≤
      (8*(ℓ*U.driftHi+E)/U.δ)*r^2 := by
  let z := base w L t
  let p := collarGraphPoint φ (r^2) S z
  let ν := r^2
  have dp := valid.1
  have band := f.launch_band c valid small hl
  have loc : t ∈ Ioc 0 U.δ := ⟨by linarith [ht.1],ht.2.trans (band.2.le.trans (by linarith))⟩
  have good := in_collar (U := U) w dp (u := t) ⟨by linarith [ht.1],loc.2⟩ hl
  have dr := (launch_inward_drop f c valid small hl ht).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := c
  have law := g.location.endpoint z (g.location.chart.fixed.normal.2.1 good)
  have v : dividedHeight φ ν p = S z := by
    change (φ z.1+ν*S z-φ z.1)/ν = S z
    dsimp only [ν]
    field_simp [rp.ne']; ring
  have cell := raw p (show radius w p ∈ Ioc 0 U.δ by rw [show radius w p = t from radius_base w L t]; exact loc)
    (v ▸ size : |dividedHeight φ ν p| ≤ A)
  have out : advance T J d ν h L w p = collarGraphPoint φ ν S (e z) :=
    (law.2.1 _).mp (cell.1 _ |>.mpr rfl)
  have height : dividedHeight φ ν (collarGraphPoint φ ν S (e z)) = S (e z) := by
    change (φ (e z).1+ν*S (e z)-φ (e z).1)/ν = _
    dsimp only [ν]
    field_simp [rp.ne']; ring
  have Ψ := cell.2.normal
  change |dividedHeight φ ν (advance T J d ν h L w p)-dividedHeight φ ν p -
    (w.sign*h)*imbalance J φ (p.1,L) (dividedHeight φ ν p)| ≤ _ at Ψ
  rw [out,height,v] at Ψ
  change |S (e z)-S z-(w.sign*h)*imbalance J φ z (S z)| ≤ E*h*(ν+h*|imbalance J φ z (S z)|) at Ψ
  have width : ‖e z-z‖ ≤ U.driftHi*h*ν := by
    have pe : (e z).2 = z.2 := law.1
    have eq : ‖e z-z‖ = |t-inward w e L t| := by
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,pe,sub_self,norm_zero,
        max_eq_left (norm_nonneg ((e z).1-z.1)),Real.norm_eq_abs]
      cases w
      · simp only [z,base,inward,OverlapOrbit.radius,outward,neg_one_mul]; congr 1; ring
      · simp only [z,base,inward,OverlapOrbit.radius,outward,one_mul]; exact abs_sub_comm _ _
    rw [eq,abs_of_nonneg ((mul_nonneg (mul_nonneg valid.2.2.2.1.le hp.le) (sq_nonneg r)).trans dr.1)]
    exact dr.2
  have sdiff : |S (e z)-S z| ≤ ℓ*(U.driftHi*h*ν) :=
    (g.location.slope (e z) z).trans (mul_le_mul_of_nonneg_left width ℓp)
  let m := imbalance J φ z (S z)
  have sb := abs_sub_le ((w.sign*h)*m) (S (e z)-S z) 0
  rw [sub_zero,sub_zero,abs_sub_comm ((w.sign*h)*m),abs_mul,abs_mul,
    show |w.sign| = 1 by cases w <;> norm_num [Wing.sign],one_mul,abs_of_pos hp] at sb
  have msize : |m| ≤ 2*(ℓ*U.driftHi+E)*ν := by
    have b : h*|m| ≤ h*((ℓ*U.driftHi+E)*ν+E*h*|m|) := by
      change |S (e z)-S z-(w.sign*h)*m| ≤ _ at Ψ
      nlinarith only [sb,Ψ,sdiff]
    have pay : |m| ≤ (ℓ*U.driftHi+E)*ν+E*h*|m| := le_of_mul_le_mul_left b hp
    nlinarith only [pay,mul_le_mul_of_nonneg_right absorb (abs_nonneg m)]
  obtain ⟨k,kb,normal⟩ := normal_rate ref w L loc
  have val := congrArg abs (normal (S z))
  change |w.sign*m| = |-(k*t)*(S z-collarGamma J φ z)| at val
  rw [abs_mul,show |w.sign| = 1 by cases w <;> norm_num [Wing.sign],one_mul,abs_mul,abs_neg,
    abs_of_nonneg (mul_nonneg (by linarith only [kb.1]) loc.1.le)] at val
  have kl : U.δ/4 ≤ k*t := by
    nlinarith only [mul_le_mul_of_nonneg_right kb.1 loc.1.le,ht.1,dp]
  have final : (U.δ/4)*|S z-collarGamma J φ z| ≤ 2*(ℓ*U.driftHi+E)*ν :=
    (mul_le_mul_of_nonneg_right kl (abs_nonneg _)).trans (val ▸ msize)
  -- Write the quotient in the stated physical scale.
  calc
    _ ≤ (2*(ℓ*U.driftHi+E)*ν)/(U.δ/4) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [final])
    _ = _ := by dsimp [ν]; field_simp [dp.ne']; ring

/-- Use the re-established tube and sharp entrance on each actual phase.
The new count is the individual positive lifetime; the common count from
the parent cannot exceed it. Thus the mesh is attached to the old points. -/
theorem retained_mesh {A E M L W F K₀ Ht : ℝ}
    (f : SectionFamily T J φ U w d r h C S e a N y)
    (c : CollarChoice T J φ U w d r h ℓ S e) (valid : U.valid)
    (rp : 0 < r) (rv : r^2 ≤ r) (hp : 0 < h) (Ep : 0 ≤ E) (ℓp : 0 ≤ ℓ) (Mp : 0 ≤ M)
    (small : U.driftHi*h*r^2 < U.δ/8) (δ1 : U.δ ≤ 1) (vcap : E*r^2 ≤ 1/32)
    (hcap : E*h ≤ 1/32) (hs : h ≤ 1/6)
    (cap : M*(1+W)+1 ≤ A) (width : |L| ≤ W)
    (ref : InnerReference.Bounds J φ U.δ M)
    (raw : BoundedActualStep T J φ U w d r h L A E)
    (force : E+3*(M*(1+W)) ≤ F) (Fp : 0 ≤ F)
    (entry : 8*(ℓ*U.driftHi+E)/U.δ ≤ K₀)
    (budget : K₀+12*F ≤ Ht) (HtSmall : Ht*r ≤ 1/64)
    (hl : L ∈ Icc U.Llo U.Lhi) {t : ℝ} (ht : t ∈ Icc (3*U.δ/4) (a L))
    (size : |S (base w L t)| ≤ A) :
    ∃ m, N L ≤ m ∧ Retained T J φ U w d r h L Ht (point T J φ w d r h S 0 (t,L)) m := by
  let ν := r^2
  let seed := collarGraphPoint φ ν S (base w L t)
  let b := Ht-8*F
  have bp : 4*F ≤ b := by
    have kp : 0 ≤ K₀ := le_trans (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg ℓp valid.2.2.2.2.1.le) Ep)) valid.1.le) entry
    dsimp [b]; linarith
  have cell : PhysicalTube T J φ U w d r h L F := by
    intro p loc inside
    have x := radius_abs w p loc.1.le
    have nx : p.1 ≠ 0 := by intro e; rw [e,abs_zero] at x; linarith only [loc.1,x]
    have vb : |dividedHeight φ ν p| ≤ A := by
      have t := norm_le_norm_sub_add (dividedHeight φ ν p) (collarGamma J φ (p.1,L))
      have refbd := (ref.height p.1 L (x.trans_le loc.2) nx).trans (mul_le_mul_of_nonneg_left
        (show 1+|L| ≤ 1+W by linarith) Mp)
      change |dividedHeight φ ν p| ≤ |excess J φ ν L p|+|collarGamma J φ (p.1,L)| at t
      linarith only [cap,inside,t,refbd]
    obtain ⟨law,estimate⟩ := raw p loc vb
    have fc : E+3*(M*(1+|L|)) ≤ F := by
      have m := mul_le_mul_of_nonneg_left (show 1+|L| ≤ 1+W by linarith) Mp
      linarith only [m,force]
    exact center_step ref (sq_pos_of_pos rp) hp δ1 Ep Mp vcap hcap hs fc loc inside law estimate
  have start : radius w seed = t := radius_base w L t
  have lim := f.launch_band c valid small hl
  have startRange : radius w seed ∈ Ioc 0 U.δ := start ▸ (show t ∈ Ioc 0 U.δ from
    ⟨by linarith [ht.1,valid.1],by linarith [ht.2,lim.2,valid.1]⟩)
  have initial := (actual_launch_excess f c valid rp hp ℓp small (hcap.trans (by norm_num)) ref raw hl ht size).trans
    (mul_le_mul_of_nonneg_right entry (sq_nonneg r))
  have excess_eq : excess J φ ν L seed = S (base w L t)-collarGamma J φ (base w L t) := by
    change (φ (base w L t).1+ν*S (base w L t)-φ (base w L t).1)/ν-collarGamma J φ (base w L t) = _
    dsimp only [ν]
    field_simp [rp.ne']; ring
  have initbd : |excess J φ ν L seed| ≤ b*r := by
    rw [excess_eq]
    exact initial.trans (mul_le_mul (by dsimp [b]; linarith only [budget,Fp]) rv (sq_nonneg r) (by linarith [bp,Fp]))
  obtain ⟨m,cert⟩ := retain rp hp Fp bp (by
    have eq : b+8*F = Ht := by dsimp [b]; ring
    simpa only [eq] using HtSmall)
    hs δ1 startRange initbd cell
  have eq : b+8*F = Ht := by dsimp [b]; ring
  rw [eq] at cert
  have live : N L ≤ m := by
    by_contra! fail
    have pos := (f.arc L hl).positive (m+1) (by omega) t ht
    exact (not_lt_of_ge cert.crossing.2) (div_pos pos rp)
  exact ⟨m,live,cert⟩

/-- At a contained physical edge, reverse the original RK rows using the
adjoint tableau, and construct the continuous zero-step branch there.
The stage ball is precisely the one used on the inward edge. -/
theorem contained_reverse {V : Plane → Plane} {p q : Plane} {B K σ : ℝ}
    (actual : branch T V (ball 0 d) σ h p q) (sign : |σ| = 1) (hp : 0 ≤ h) (dp : 0 < d)
    (B1 : 1 ≤ B) (K1 : 1 ≤ K) (row : A06.RowBound T.1 B)
    (inv : A06.RowBound (inverseTable T).1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (small : h*B*K ≤ 1/2) (travel : h*B*K ≤ d/32) (src : ‖p‖ ≤ 15*d/32)
    (bound : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖) :
    ‖q‖ ≤ d/2 ∧ ∀ pre, branch (inverseTable T) V (ball 0 d) (-σ) h q pre ↔ pre = p := by
  have room : h*B*K ≤ d/4 := travel.trans (by linarith)
  obtain ⟨path⟩ := stage_path T V dp hp B1 K1 row small room bound lip p (src.trans (by linarith))
  have eq := (path.branch_iff sign hp le_rfl q).mp actual
  have time : |σ*h| ≤ h := by simp [abs_mul,sign,abs_of_nonneg hp]
  have move := path.output_bound time (zero_le_one.trans K1) wt bound
  have near : ‖q‖ ≤ d/2 := by
    have b := norm_le_norm_sub_add (path.out (σ*h)) p
    rw [← eq] at move b
    have t := mul_le_mul_of_nonneg_right time (mul_nonneg (zero_le_one.trans B1) (zero_le_one.trans K1))
    linarith only [move,b,src,travel,t]
  obtain ⟨rev⟩ := stage_path (inverseTable T) V dp hp B1 K1 inv small room bound lip q near
  have back := path.reverse sign hp le_rfl (eq ▸ rev)
  rw [← eq] at back
  have uniq := rev.branch_iff (by simpa using sign : |-σ| = 1) hp le_rfl
  refine ⟨near,fun pre => (uniq pre).trans ?_⟩
  rw [← (uniq p).mp back]

/-- Physical spacing, stage room and contained inverse on all retained
edges of the old closed stack. In particular the bound applies even to
the full last crossing cell, before restricting its image to the section. -/
structure ArcMesh (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h : ℝ) (S : Plane → ℝ) (a : ℝ → ℝ) (N : ℝ → ℕ) : Prop where
  edges : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3*U.δ/4) (a L), ∀ i ≤ N L,
    let p := point T J φ w d r h S i (t,L)
    let q := point T J φ w d r h S (i+1) (t,L)
    radius w p-radius w q ∈ Icc (h*r^2/8) (3*(h*r^2)) ∧
      ‖p‖ ≤ d/2 ∧ ‖q‖ ≤ d/2 ∧
      ∀ pre, branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L))
        U.stageRegion (-w.sign) h q pre ↔ pre = p

/-- The mesh and return assertion on a supplied actual retention
certificate. The tube gives the modulus of the divided height; the
small stage and radius faces put both endpoints inside the original ball. -/
private theorem arc_edge_mesh {D A M W B K Ht L t : ℝ} {m : ℕ}
    (f : SectionFamily T J φ U w d r h C S e a N y) (valid : U.valid)
    (geo : ActualTangent.StripGeometry J φ U.δ d D) (ref : InnerReference.Bounds J φ U.δ M)
    (rp : 0 < r) (hp : 0 < h) (dp : 0 < d) (region : U.stageRegion = ball 0 d)
    (cap : a L ≤ 7*U.δ/8) (room : r^2*A ≤ d/32)
    (width : |L| ≤ W) (Mp : 0 ≤ M) (budget : M*(1+W)+1 ≤ A)
    (B1 : 1 ≤ B) (K1 : 1 ≤ K) (row : A06.RowBound (oriented T w).1 B)
    (inv : A06.RowBound (inverseTable (oriented T w)).1 B)
    (wt : ∑ j, |(oriented T w).2.1 j| ≤ B) (small : h*B*K ≤ 1/2) (travel : h*B*K ≤ d/32)
    (bound : ∀ u, ‖u‖ ≤ d → ‖vector J (r^2) (r^2*L) u‖ ≤ K)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d →
      ‖vector J (r^2) (r^2*L) u-vector J (r^2) (r^2*L) v‖ ≤ K*‖u-v‖)
    (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc (3*U.δ/4) (a L))
    (live : N L ≤ m) (cert : Retained T J φ U w d r h L Ht (point T J φ w d r h S 0 (t,L)) m)
    {i : ℕ} (hi : i ≤ N L) :
    let p := point T J φ w d r h S i (t,L)
    let q := point T J φ w d r h S (i+1) (t,L)
    radius w p-radius w q ∈ Icc (h*r^2/8) (3*(h*r^2)) ∧
      ‖p‖ ≤ d/2 ∧ ‖q‖ ≤ d/2 ∧
      ∀ pre, branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L))
        U.stageRegion (-w.sign) h q pre ↔ pre = p := by
  let p := point T J φ w d r h S i (t,L)
  let q := point T J φ w d r h S (i+1) (t,L)
  have st := f.stack rp hl
  have u : radius w p ≤ 7*U.δ/8 := by
    have b := st.earlier (i := 0) (j := i) (by omega) (by omega) ht
    change radius w p ≤ (phaseImage T J φ w d r h S 0 (t,L)).1 at b
    rw [launch_radius] at b
    exact b.trans (ht.2.trans cap)
  have up : 0 < radius w p := (f.arc L hl).positive i hi t ht
  have x := radius_abs w p up.le
  have xd : |p.1| ≤ U.δ := x.trans_le (u.trans (by linarith only [valid.1]))
  have nx : p.1 ≠ 0 := by intro z; rw [z,abs_zero] at x; linarith only [up,x]
  have start : point T J φ w d r h S 0 (t,L) = collarGraphPoint φ (r^2) S (base w L t) := rfl
  have keep : |excess J φ (r^2) L p| ≤ 1/64 := (cert.height i (hi.trans live)).trans (min_le_left ..)
  let v := dividedHeight φ (r^2) p
  have vb : |v| ≤ A := by
    have tr := norm_le_norm_sub_add v (collarGamma J φ (p.1,L))
    have g := (ref.height p.1 L xd nx).trans (mul_le_mul_of_nonneg_left
      (show 1+|L| ≤ 1+W by linarith) Mp)
    change |v| ≤ |excess J φ (r^2) L p|+|collarGamma J φ (p.1,L)| at tr
    linarith only [tr,g,keep,budget]
  have vEq : p.2 = φ p.1+r^2*v := by dsimp [v,dividedHeight]; field_simp [rp.ne']; ring
  have src : ‖p‖ ≤ 15*d/32 := norm_prod_le_iff.mpr ⟨
    x.trans_le (u.trans (by linarith only [geo.room,dp])),
    by change |p.2| ≤ _; rw [vEq]; exact (abs_add_le ..).trans (by
      rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      linarith only [geo.height p.1 xd,mul_le_mul_of_nonneg_left vb (sq_nonneg r),room])⟩
  have edge := cert.edge i (hi.trans live)
  have step : radius w p/r-radius w q/r ∈ Icc (h*r/8) (3*(h*r)) := edge.2
  have mesh : radius w p-radius w q ∈ Icc (h*r^2/8) (3*(h*r^2)) := by
    rw [← sub_div] at step
    exact ⟨by nlinarith only [(le_div_iff₀ rp).mp step.1],by nlinarith only [(div_le_iff₀ rp).mp step.2]⟩
  have br : branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h p q :=
    (edge.1 _).mpr rfl
  obtain ⟨near,back⟩ := contained_reverse (region ▸ br)
    (by cases w <;> norm_num [Wing.sign]) hp.le dp B1 K1 row inv wt small travel src bound lip
  exact ⟨mesh,src.trans (by linarith),near,fun pre => region.symm ▸ back pre⟩

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning

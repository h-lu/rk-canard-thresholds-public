module
public import RKPilot.GeneralTableau.ActualInnerTube
public import RKPilot.GeneralTableau.SecondJetChart
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.OverlapOrbit
import RKPilot.StoppedSelectedWing

/-! Read transverse stage derivatives on the open physical plateau of a
supplied selected collar, including at the two detuning faces. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CollarDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family}

def referenceBox (U : Uniform) (δ a : ℝ) : Uniform := { U with
  δ := δ, stageRegion := ball 0 a, graphRegion := ball 0 (a/2), driftLo := 1/16, driftHi := 1 }

/-- The reference curve and field ball are fixed before the selection. The
height and detuning buffers for the stage solve may then be fitted to it. -/
theorem reference_jets {U : Uniform} {ψ : Data ρ → ℝ → ℝ} {δ a K A : ℝ}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family)
    (box : FieldBox Ω ρ G a K (1/128)) (δp : 0 < δ) (room : 3*δ < a/2) (d8 : δ ≤ 1/8)
    (curve : ∀ J ∈ G, ∀ x, |x| ≤ 3*δ → |ψ J x| ≤ a/4 ∧ (parts J 0 0 (x,ψ J x)).1 = 0 ∧
      ContDiffAt ℝ ω (ψ J) x ∧ |deriv (ψ J) x-2*x| ≤ δ/8) (valid : U.valid) (a1 : 1 ≤ A) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ C₂ > (0:ℝ),
      ∀ J ∈ G, ∀ (θ : F.Param) w r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H,
        rawSecondOnBox (F.atParam θ) J (ψ J) (referenceBox U δ a) w a (r^2) h A C₂ := by
  let V := referenceBox U δ a
  let W := 2+|U.Llo|+|U.Lhi|
  have w1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg U.Llo,abs_nonneg U.Lhi]
  have ap := box.radius_pos
  have kp := zero_lt_one.trans_le box.bound_one
  obtain ⟨B,b1,tbl⟩ := A06.family_bounds F
  have bp := zero_lt_one.trans_le b1
  let N := A+W+2
  have Np : 0 < N := by dsimp [N]; linarith
  obtain ⟨R,rp,_,_,_,_,radii,_⟩ := ActualTangent.parameter_rectangle zero_lt_one zero_lt_one
    ap δp bp kp Np
  let H := δ/(16*B*K)
  have hp : 0 < H := by dsimp [H]; positivity
  have v : V.valid := ⟨δp,valid.2.1,valid.2.2.1,by norm_num [V,referenceBox],by norm_num [V,referenceBox],
    isOpen_ball,isOpen_ball,ball_subset_ball (by linarith)⟩
  have geo : CollarChartBounds Ω G F V ψ R H A a K (1/128) B W := {
    field := box, tolerance := ⟨by norm_num,le_rfl⟩, budget := b1, width := w1, region := rfl
    room := room, graph := curve
    tables := fun θ w => by
      obtain ⟨row,inv,wt⟩ := tbl θ
      obtain ⟨rows,_,weights,_⟩ := oriented_bounds (F.atParam θ) w (F.order θ.1 θ.2) row inv wt
      exact ⟨rows,weights⟩
    detuning := fun L hL => by
      change L ∈ Icc (U.Llo-1) (U.Lhi+1) at hL
      dsimp [W]; apply abs_le.mpr; constructor <;>
        linarith only [hL.1,hL.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
    radii := fun r hr => by
      obtain ⟨p,cap⟩ := radii r hr
      refine ⟨p.2,?_,?_⟩ <;> apply le_trans _ cap <;> apply mul_le_mul_of_nonneg_left _ (sq_nonneg r) <;>
        dsimp [N] <;> linarith only [a1,w1]
    steps := by change H*B*K ≤ δ/16; exact le_of_eq (by dsimp [H]; field_simp)
    physical := ⟨rfl,rfl,rfl⟩ }
  obtain ⟨C₂,c₂p,jets⟩ := uniform_divided_transverse_second hΩ hn geo v d8
  exact ⟨R,rp,H,hp,C₂,c₂p,fun J hJ θ w r hr h hh => jets J hJ θ r hr h ⟨hh.1.le,hh.2⟩ w⟩

/-- Both critical curves solve the same fast equation inside the fixed field
box. Keep their equality on a neighbourhood of source and target abscissae. -/
theorem critical_agreement {J : Data ρ} {φ ψ : ℝ → ℝ} {a K δ d : ℝ} {U : Uniform}
    (box : FieldBox Ω ρ G a K (1/128)) (hJ : J ∈ G) (valid : U.valid) (reg : U.stageRegion = ball 0 d)
    (crit : critical J U φ) (room : 3*δ < a/2) (inside : d/2 < δ/4)
    (graph : ∀ x, |x| ≤ 3*δ → |ψ x| ≤ a/4 ∧ (parts J 0 0 (x,ψ x)).1 = 0) :
    U.δ ≤ δ ∧ ∀ x, |x| < 2*U.δ → φ x = ψ x := by
  have here {x : ℝ} (hx : |x| ≤ 2*U.δ) :
      (parts J 0 0 (x,φ x)).1 = 0 ∧ ‖((x,φ x) : Plane)‖ < d := by
    obtain ⟨f,p⟩ := crit.2.2 x ⟨by linarith only [(abs_le.mp hx).1],(abs_le.mp hx).2⟩
    exact ⟨f,mem_ball_zero_iff.mp (reg ▸ valid.2.2.2.2.2.2.2 p)⟩
  have dp := valid.1
  have ub : 2*U.δ < d := (le_abs_self _).trans_lt ((norm_fst_le _).trans_lt
    (here (x := 2*U.δ) (by rw [abs_of_pos (by positivity)])).2)
  refine ⟨by linarith,?_⟩
  intro x hx
  obtain ⟨height,zero⟩ := graph x (by linarith)
  exact ActualTangent.critical_eq box (by norm_num) hJ ((here hx.le).2.le.trans (by linarith))
    (norm_prod_le_iff.mpr ⟨by change |x| ≤ a; linarith, height.trans (by linarith)⟩)
    (here hx.le).1 zero

/-- Transfer the transverse stage jet through equality on an open set of
(x,L,v). The physical branch is the one used to select S, also when L is a
face of the prescribed closed interval. -/
theorem selected_transverse {T : Table n} {J : Data ρ} {φ ψ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {d a δ ν h A κ C ℓ M B B₂ C₂ K σ L u : ℝ} {a1 : 1 ≤ A} {χ Q E P D S e}
    (c : actualNumericalCollar T J φ U w d ν h A κ C ℓ M B B₂ a1 χ Q E P D S e)
    (cut : ChartCutoff U w χ K) (patch : PhysicalOverlap T J φ U w ν h σ L S e)
    (raw : rawSecondOnBox T J ψ (referenceBox U δ a) w a ν h A C₂)
    (reg : U.stageRegion = ball 0 d) (da : d ≤ a) (valid : U.valid) (room : U.δ ≤ δ)
    (agree : ∀ x, |x| < 2*U.δ → φ x = ψ x)
    (sp : 0 ≤ σ) (pos : 0 ≤ h*ν) (travel : 3*(h*ν) ≤ U.δ/8)
    (hL : L ∈ Icc U.Llo U.Lhi) (hu : u ∈ Ioo (U.δ/2) U.δ) :
    let z := base w L u
    transverseSecondJet (fun s : Plane × ℝ => (E s.2 s.1).1) (fun s => P s.1 s.2) (z,S z) ν h C₂ := by
  let z := base w L u
  let s₀ := (z,S z)
  let X := fun s : Plane × ℝ => (E s.2 s.1).1
  let p := fun s : Plane × ℝ => chartOutput (oriented T w) J ψ a ν (w.sign*h) s.2 s.1
  let V := referenceBox U δ a
  have dp := valid.1
  have source : z ∈ normalBase U w := cut.collar_base (in_collar w dp ⟨hu.1.le,hu.2.le⟩ hL)
  have box {v : Plane} (hv : v ∈ normalBase U w) : v ∈ chartRectangle V := by
    obtain ⟨side,det⟩ := cut.support v ((cut.plateau v hv) ▸ one_ne_zero)
    exact ⟨abs_le.mp (side.1.trans (by change 5*U.δ/2 ≤ 5*δ/2; linarith)),det⟩
  have height := c.location.invariant.1 z
  have jr := (raw z (box source) (S z) (by linarith)).2
  have cx : Continuous X := by
    have eq : X = fun s => (D s).1.1 := by funext s; rw [show D s = _ from c.location.chart.forward s.1 s.2]
    rw [eq]; fun_prop
  have source_x : |z.1| < 2*U.δ := by
    change |outward w*u| < _
    rw [abs_mul,sign_abs,one_mul,abs_of_pos (by linarith only [hu.1,dp])]
    linarith only [hu.2,dp]
  obtain ⟨drift,step,_⟩ := patch.exact_step u ⟨by linarith only [hu.1,sp],hu.2.le⟩
  have target_x : |X s₀| < 2*U.δ := by
    change |(E (S z) z).1| < _
    rw [show E (S z) z = e z from (c.location.step.inverse.forward z).symm]
    change |(e (base w L u)).1| < _
    rw [step]
    change |outward w*inward w e L u| < _
    rw [abs_mul,sign_abs,one_mul]
    exact abs_lt.mpr ⟨by linarith only [drift.2,travel,hu.1,dp],by linarith only [drift.1,hu.2,pos,dp]⟩
  have germ : ∀ᶠ s : Plane × ℝ in 𝓝 s₀,
      X s = (p s).1 ∧ P s.1 s.2 = dividedHeight ψ ν (p s) := by
    have openX : IsOpen {b : ℝ | |b| < 2*U.δ} := isOpen_lt continuous_abs continuous_const
    filter_upwards [(cut.open_base.preimage continuous_fst).mem_nhds (x := s₀) source,
      (openX.preimage (continuous_fst.comp continuous_fst)).mem_nhds (x := s₀) source_x,
      (openX.preimage cx).mem_nhds target_x,
      (isOpen_lt (continuous_abs.comp (continuous_snd (X := Plane))) continuous_const).mem_nhds
        (x := s₀) (show |S z| < A+1/4 by linarith)] with s hs hsx htx hv
    change |s.1.1| < 2*U.δ at hsx
    change |X s| < 2*U.δ at htx
    change |s.2| < A+1/4 at hv
    obtain ⟨out,branch₀,base₀,height₀⟩ := c.location.chart.fixed.agreement s.1 hs s.2 hv.le
    have sub : U.stageRegion ⊆ V.stageRegion := reg ▸ ball_subset_ball da
    have br := branch_mono sub ((branch₀ out).mpr rfl)
    have inp : chartInput φ ν s.2 s.1 = chartInput ψ ν s.2 s.1 :=
      Prod.ext rfl (by simp only [chartInput,liftHeight,agree s.1.1 hsx])
    rw [inp] at br
    have out_eq : out = p s := ((raw s.1 (box hs) s.2 (by linarith only [hv] : |s.2| ≤ A+1)).1 out).mp br
    have xout : X s = out.1 := by change (E s.2 s.1).1 = _; rw [base₀]
    refine ⟨xout.trans (congrArg Prod.fst out_eq),?_⟩
    rw [← out_eq,height₀]
    simp only [dividedHeight,agree _ (xout ▸ htx)]
  have ex : X =ᶠ[𝓝 s₀] fun s => (p s).1 := germ.mono fun _ h => h.1
  have ev : (fun s : Plane × ℝ => P s.1 s.2) =ᶠ[𝓝 s₀] fun s => dividedHeight ψ ν (p s) :=
    germ.mono fun _ h => h.2
  refine ⟨jr.base_regular.congr_of_eventuallyEq ex,jr.normal_regular.congr_of_eventuallyEq ev,?_⟩
  intro i j hi hj hx
  change |secondVariation X s₀ i j| ≤ _ ∧ |secondVariation (fun s : Plane × ℝ => P s.1 s.2) s₀ i j| ≤ _
  rw [SecondVariation.congr ex,SecondVariation.congr ev]
  exact jr.bounds i j hi hj hx

end
end RKPilot.SmallStep.CompactFold.CollarDetuning

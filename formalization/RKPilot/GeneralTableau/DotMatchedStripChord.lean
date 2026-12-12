module
public import RKPilot.GeneralTableau.DotMatchedStripColumns
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ν h A κ C ℓ Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {W S : Plane → ℝ} {e : Plane ≃ₜ Plane}

theorem smaller_joint {n m : ℕ} {D : ℝ} (j : boundedJointJet n B S) (ord : m ≤ n)
    (cap : B ≤ D) : boundedJointJet m D S :=
  ⟨j.1.of_le (by exact_mod_cast ord),fun z i hi => (j.2 z i (hi.trans ord)).trans cap⟩

def stripChord (S W : Plane → ℝ) (t : ℝ) (z : Plane) := W z+t*(S z-W z)

theorem stripChord_bound (s : boundedJointJet 4 B S) (w : boundedJointJet 4 B W)
    (sw : ∀ z, |S z| ≤ A) (ww : ∀ z, |W z| ≤ A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    boundedJointJet 4 B (stripChord S W t) ∧ ∀ z, |stripChord S W t z| ≤ A := by
  have eq : stripChord S W t = (fun z => (1-t)*W z)+(fun z => t*S z) := by
    funext z
    rw [Pi.add_apply,stripChord]
    ring
  rw [eq]
  have t0 := ht.1
  have t1 := sub_nonneg.mpr ht.2
  have a := scale_joint w (1-t)
  have b := scale_joint s t
  rw [abs_of_nonneg t1] at a
  rw [abs_of_nonneg t0] at b
  refine ⟨⟨a.1.add b.1,?_⟩,?_⟩
  · intro z k k4
    have ord : (↑k : ℕ∞ω) ≤ 4 := by exact_mod_cast k4
    rw [iteratedFDeriv_add_apply (a.1.contDiffAt.of_le ord) (b.1.contDiffAt.of_le ord)]
    exact (norm_add_le ..).trans ((add_le_add (a.2 z k k4) (b.2 z k k4)).trans_eq (by ring))
  intro z
  rw [Pi.add_apply]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg t1,abs_of_nonneg t0]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ww z) t1)
    (mul_le_mul_of_nonneg_left (sw z) t0)).trans_eq (by ring)

theorem StripMap.sample_identity (c : StripMap U E P ν h A κ C) (reg : ContDiff ℝ 5 W)
    (z : Plane) (t : ℝ) :
    verticalSample (stripStep E P) W S z t =
      normalColumn E P W (z,stripChord S W t z) :=
  (c.trial_derivative reg z _).deriv

theorem StripMap.sample_regular (c : StripMap U E P ν h A κ C) (reg : ContDiff ℝ 5 W)
    (s : ContDiff ℝ 4 S) : ContDiff ℝ 4 (verticalSample (stripStep E P) W S).uncurry := by
  have w := reg.of_le (by decide : (4:ℕ∞ω) ≤ 5)
  have eq : (verticalSample (stripStep E P) W S).uncurry =
      normalColumn E P W ∘ fun p : Plane × ℝ => (p.1,stripChord S W p.2 p.1) :=
    funext fun p => c.sample_identity reg p.1 p.2
  rw [eq]
  exact (c.normal_four reg).comp (contDiff_fst.prodMk ((w.comp contDiff_fst).add
    (contDiff_snd.mul ((s.comp contDiff_fst).sub (w.comp contDiff_fst)))))

theorem StripMap.sample_bound (c : StripMap U E P ν h A κ C)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 7)
    (cp : 0 ≤ C) (qp : 0 ≤ Q) (b1 : 1 ≤ B) (hp : 0 < h) (h1 : h ≤ 1)
    (v : ν ∈ Icc 0 1) (s : boundedJointJet 4 B S) (w : boundedJointJet 5 B W)
    (sw : ∀ z, |S z| ≤ A) (ww : ∀ z, |W z| ≤ A) (z : Plane) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    positiveFour (fun x => verticalSample (stripStep E P) W S x t) z
      ((24*columnCost B C Q*B^4)*h) := by
  obtain ⟨b,l⟩ := stripChord_bound s (smaller_joint w (by decide) le_rfl) sw ww ht
  let F := fun y => (y,stripChord S W t y)
  have eq : (fun x => verticalSample (stripStep E P) W S x t) = normalColumn E P W ∘ F :=
    funext fun y => c.sample_identity w.1 y t
  rw [eq,show 24*columnCost B C Q*B^4*h = 24*(columnCost B C Q*h)*B^4 by ring]
  have bp := zero_le_one.trans b1
  exact positiveFour.comp (contDiff_id.prodMk b.1) (c.normal_four w.1)
    (by dsimp [columnCost]; positivity) b1 (positiveFour.lift z b1 b)
    (c.column_four w jets cp qp bp hp h1 v (l z))

theorem StripMap.base_displacement (c : StripMap U E P ν h A κ C)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 7)
    (cp : 0 ≤ C) (qp : 0 ≤ Q) (b1 : 1 ≤ B) (hp : 0 < h) (v : ν ∈ Icc 0 1)
    (s : boundedJointJet 4 B S) (sw : ∀ z, |S z| ≤ A)
    (base : ∀ z, e z = baseOnGraph E S z) (z : Plane) :
    positiveFour (fun q => e q-q) z ((24*(2*C+Q)*B^4)*h) := by
  let F := fun y => (y,S y)
  let L := fun p : Plane × ℝ => E p.2 p.1-p.1
  have eq : (fun q => e q-q) = L ∘ F := funext fun y => by
    change e y-y = E (S y) y-y
    rw [base]; rfl
  rw [eq,show 24*(2*C+Q)*B^4*h = 24*((2*C+Q)*h)*B^4 by ring]
  exact positiveFour.comp (contDiff_id.prodMk s.1)
    ((c.reg.fst.of_le (by decide : (4:ℕ∞ω) ≤ 7)).sub contDiff_fst) (by positivity)
    b1 (positiveFour.lift z b1 s) (c.increment_four jets cp qp hp v (sw z))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry

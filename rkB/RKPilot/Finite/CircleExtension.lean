module
public import RKPilot.Finite.CircleFamily

/-! A smooth periodic representative on a full neighborhood, with compact representatives for every source point. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def increment (w : Wing) (a : Source) :=
  (inc a.2 (combined w a),(combined w a).2)
def collar := envelope (-8/10) (-64/100) (-5/100) (1/10)
def extended (w : Wing) (a : Source) :=
  let outer := increment w (a.1,0,a.2.2)
  outer + collar a.2.1 • (increment w a - outer)
def dynamical (w : Wing) (a : Query × Plane) :=
  extended w (a.1.1,phase a.2.1,saturate a.2.2)

variable {x y z : ℝ} {X : Plane} {w : Wing} {a : Params}

theorem extended_off (h : x ≤ -8/10 ∨ 1/10 ≤ x) :
    extended w (a,x,z) = increment w (a,0,z) := by
  have e : collar x = 0 := envelope_off (by norm_num) (by norm_num) h
  simp [extended,e]

theorem extended_patch (h : x ∈ sheet) (w : Wing) (a : Params) (z : ℝ) :
    extended w (a,phase x,z) = extended w (a,x,z) := by
  by_cases g : x ∈ Ico (-1:ℝ) 1
  · rw [phase_on g]
  rw [Set.mem_Ico,not_and_or,not_le,not_lt] at g
  rcases g with l|l
  · have b : x+2 ∈ Ico (-1:ℝ) 1 := ⟨by linarith [h.1],by linarith⟩
    rw [← phase_two x,phase_on b,extended_off (.inr (by linarith [h.1])),
      extended_off (.inl (by linarith))]
  have b : x-2 ∈ Ico (-1:ℝ) 1 := ⟨by linarith,by linarith [h.2]⟩
  have e := phase_two (x-2)
  rw [sub_add_cancel,phase_on b] at e
  rw [e,extended_off (.inl (by linarith [h.2])),extended_off (.inr (by linarith))]

theorem phase_move (x y : ℝ) : phase (y+(phase x-x)) = phase y := by
  have a : Function.Periodic (fun z => phase (y+(z-x))) 2 := fun z => by
    dsimp only
    rw [show y+(z+2-x) = y+(z-x)+2 by ring,phase_two]
  simpa only [sub_self,add_zero] using periodic_phase a x

theorem sat_represent (z : ℝ) :
    ∃ v ∈ fullTurn, ∀ᶠ t in 𝓝 z, saturate t = saturate (t+(v-z)) := by
  rcases le_or_gt z (-1) with l|l
  · refine ⟨-1,by constructor <;> norm_num,?_⟩
    have a : z < 55/1000 := by linarith
    filter_upwards [gt_mem_nhds a,gt_mem_nhds (show z < z+1 by linarith)] with t ht hv
    exact (sat_low ht.le).trans (sat_low (by linarith)).symm
  rcases le_or_gt 1 z with g|g
  · refine ⟨1,by constructor <;> norm_num,?_⟩
    have a : 543/1000 < z := by linarith
    filter_upwards [lt_mem_nhds a,lt_mem_nhds (show z-1/10 < z by linarith)] with t ht hv
    exact (sat_high ht.le).trans (sat_high (by linarith)).symm
  exact ⟨z,⟨l.le,g.le⟩,by simp⟩

theorem dynamical_reduces (w : Wing) :
    Backward.Reduces (fullTurn ×ˢ fullTurn) (dynamical w) := by
  intro X
  obtain ⟨v,hv,e⟩ := sat_represent X.2
  refine ⟨(phase X.1,v),⟨Ico_subset_Icc_self (phase_in _),hv⟩,0,?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually e] with Y hy
  intro q
  simp only [dynamical,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,phase_move,add_zero,← hy]

namespace Setup
variable (r : Setup) {p : ℝ}

theorem extended_eq (hp : p ∈ pBox) (hz : X.2 ∈ tube) :
    extended r.w (r.params p,X) = (inc X (r.mix p X),(r.mix p X).2) := by
  have e : increment r.w (r.params p,X) = (inc X (r.mix p X),(r.mix p X).2) := by
    simp only [increment,r.combined_eq hp hz]
  by_cases h : X.1 ∈ Icc (-64/100:ℝ) (-5/100)
  · have u : collar X.1 = 1 := envelope_on (by norm_num) (by norm_num) h
    simp only [extended,u,one_smul,add_sub_cancel,e]
  have g : X.1 ≤ -64/100 ∨ -5/100 ≤ X.1 := by
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at h; exact h.imp le_of_lt le_of_lt
  have v := r.outer_same hp hz (x := 0) (.inr (by norm_num)) g
  have b : increment r.w (r.params p,0,X.2) = (inc X (r.mix p X),(r.mix p X).2) := by
    simp only [increment,r.combined_eq hp (X := (0,X.2)) hz]
    exact Prod.ext v.1 v.2
  simp only [extended,b,e,sub_self,smul_zero,add_zero]

theorem extended_smooth (hp : p ∈ pBox) (hz : X.2 ∈ tube) :
    ContDiffAt ℝ 2 (extended r.w) (r.params p,X) := by
  have aux (Y : Plane) (h : Y.2 ∈ tube) :
      ContDiffAt ℝ 2 (increment r.w) (r.params p,Y) := by
    have s := r.combined_smooth hp h
    exact (s.fst.sub (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk s.snd
  have c0 : ContDiff ℝ 2 (fun a : Source => (a.1,(0:ℝ),a.2.2)) := by fun_prop
  have u := (aux (0,X.2) hz).comp (r.params p,X) c0.contDiffAt
  have c : ContDiff ℝ 2 (fun a : Source => collar a.2.1) := (envelope_smooth ..).comp (by fun_prop)
  exact u.add (c.contDiffAt.smul ((aux X hz).sub u))

theorem dynamical_smooth (hp : p ∈ pBox) (x : ℝ) (X : Plane) :
    ContDiffAt ℝ 2 (dynamical r.w) (r.query p x,X) := by
  let g := fun a : Query × Plane => (a.1.1,a.2.1+(phase X.1-X.1),saturate a.2.2)
  have c : ContDiff ℝ 2 g := by unfold g; fun_prop
  have h : ContDiffAt ℝ 2 (extended r.w) (g (r.query p x,X)) :=
    r.extended_smooth hp (X := (_,saturate X.2)) (sat_tube _)
  refine (h.comp _ c.contDiffAt).congr_of_eventuallyEq ?_
  have a : Continuous (fun Y : Query × Plane => Y.2.1+(phase X.1-X.1)) := by fun_prop
  have t := phase_in X.1
  have b : X.1+(phase X.1-X.1) ∈ Ioo (-103/100:ℝ) (103/100) :=
    ⟨by linarith [t.1],by linarith [t.2]⟩
  filter_upwards [a.continuousAt.eventually (isOpen_Ioo.mem_nhds b)] with y hy
  have eq := extended_patch (Ioo_subset_Icc_self hy) r.w y.1.1 (saturate y.2.2)
  rw [phase_move] at eq; exact eq

theorem dynamical_eq (hp : p ∈ pBox) (x : ℝ) (X : Plane) :
    dynamical r.w (r.query p x,X) =
      (inc (X.1,saturate X.2) (r.advance p (X.1,saturate X.2)),
        (r.advance p (X.1,saturate X.2)).2) := by
  change extended r.w (r.params p,phase X.1,saturate X.2) = _
  rw [r.extended_eq hp (X := (phase X.1,saturate X.2)) (sat_tube _),r.advance_inc]
  rfl
end Setup

end Circle

end
end RKPilot.Physical.Finite

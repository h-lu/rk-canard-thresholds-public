module
public import RKPilot.Finite.FocusHol

/-! The inner chart of the original affine stage equations. The second rate is stored with weight ten. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

abbrev Pair := ℂ × ℂ
abbrev Rates := Stage → Pair

def rise (x s : ℂ) (v : Pair) := 2*x*v.1-v.2/10+s*v.1^2
def advance (s : ℂ) (p v : Pair) : Pair := (p.1+s*v.1, p.2+rise p.1 s v)
def top (x : ℂ) := 1-x-x/2
def gain (x : ℂ) := top x/(1-x)
def drift (x B : ℂ) := (x-B*top x)/(1-x)
def factor (s : ℂ) (p : Pair) := 1-p.1^2+s*p.2
def velocity (s B : ℂ) (p : Pair) : Pair :=
  (gain p.1*p.2,10*drift p.1 B*factor s p)
def combine (h : ℂ) (r : Stage → ℂ) (X : Rates) : Pair := h • ∑ j, r j • X j
def mix (a : Data ℂ) (X : Rates) (i : Stage) := combine a.h (a.A i) X
def total (a : Data ℂ) (X : Rates) := combine a.h (fun i => weights i) X
def stage (a : Data ℂ) (s : ℂ) (p : Pair) (X : Rates) (i : Stage) :=
  advance s p (mix a X i)
def act (a : Data ℂ) (s B : ℂ) (p : Pair) (X : Rates) : Rates :=
  fun i => velocity s B (stage a s p X i)
def output (a : Data ℂ) (s : ℂ) (p : Pair) (X : Rates) :=
  advance s p (total a X)

structure Room (s B : ℂ) (p : Pair) : Prop where
  slow : ‖s‖ ≤ 23/10^7
  attack : ‖B‖ ≤ 2/100
  x : ‖p.1‖ ≤ 55/1000
  height : ‖p.2‖ ≤ 6

structure Tube (p : Pair) : Prop where
  x : ‖p.1‖ ≤ 56/1000
  height : ‖p.2‖ ≤ 9

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

theorem fst (v : Pair) : ‖v.1‖ ≤ ‖v‖ := le_max_left ..
theorem snd (v : Pair) : ‖v.2‖ ≤ ‖v‖ := le_max_right ..

theorem combine_sub (h : ℂ) (r : Stage → ℂ) (X Y : Rates) :
    combine h r X-combine h r Y = combine h r (X-Y) := by
  simp only [combine,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem combine_le {h : ℂ} {r : Stage → ℂ} (b : ‖h‖ ≤ 101/100)
    (k : ∑ j, ‖r j‖ ≤ 101/100) (X : Rates) :
    ‖combine h r X‖ ≤ 103/100*‖X‖ := by
  have j : ‖∑ i, r i • X i‖ ≤ 101/100*‖X‖ := by
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right k (norm_nonneg _)))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm X i) (norm_nonneg _))
  exact (norm_smul_le ..).trans ((mul_le_mul b j (norm_nonneg _) (by norm_num)).trans
    (by linarith [norm_nonneg X]))

theorem mix_le (b : Params a) (X : Rates) (i : Stage) :
    ‖mix a X i‖ ≤ 103/100*‖X‖ := combine_le b.step (b.table i) X

theorem total_le (b : Params a) (X : Rates) :
    ‖total a X‖ ≤ 103/100*‖X‖ :=
  combine_le b.step (by norm_num [Fin.sum_univ_three,weights,Matrix.cons_val]) X

theorem mix_cap (b : Params a) (h : ‖X‖ ≤ 12) (i : Stage) : ‖mix a X i‖ ≤ 13 :=
  (mix_le b X i).trans (by linarith)

theorem total_cap (b : Params a) (h : ‖X‖ ≤ 12) : ‖total a X‖ ≤ 13 :=
  (total_le b X).trans (by linarith)

theorem rise_le (a : ‖x‖ ≤ 55/1000) (b : ‖s‖ ≤ 23/10^7) (h : ‖v‖ ≤ 13) :
    ‖rise x s v‖ ≤ 3 := by
  have l := (fst v).trans h
  have r := (snd v).trans h
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ (2:ℝ)*(55/1000)*13+13/10+(23/10^7)*13^2 := by gcongr
    _ ≤ _ := by norm_num

theorem Room.shift (e : Room s B p) (h : ‖v‖ ≤ 13) : Tube (advance s p v) := by
  constructor
  · refine (norm_add_le ..).trans ((add_le_add e.x ?_).trans
      (show (55/1000:ℝ)+(23/10^7)*13 ≤ 56/1000 from by norm_num))
    rw [norm_mul]
    exact mul_le_mul e.slow ((fst v).trans h) (norm_nonneg _) (by norm_num)
  exact (norm_add_le ..).trans ((add_le_add e.height (rise_le e.x e.slow h)).trans (by norm_num))
end Inner.Flight


end
end RKPilot.Physical.Finite

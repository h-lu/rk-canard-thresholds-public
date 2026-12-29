module
public import RKPilot.GeneralTableau.IndependentMapStages
import all RKPilot.GeneralTableau.StageMap

/-! Two different admitted histories have distinct stages and generally
distinct output abscissae. Estimate their genuine common-input vertical
secant before aligning at the common output. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open Finset
noncomputable section

theorem fast_slow_pair_secants {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {b K η r L : ℝ} {p q : Plane} (box : FieldBox Ω ρ G b K η) (hj : J ∈ G)
    (η0 : 0 ≤ η) (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b) (pb : ‖p‖ ≤ b) (qb : ‖q‖ ≤ b) :
    let f := fun p : Plane => (parts J (r^2) (r^2*L) p).1
    let g := fun p : Plane => (parts J (r^2) (r^2*L) p).2
    |f p-f q+(p.2-q.2)| ≤ K* |p.1-q.1|+η* |p.2-q.2| ∧
      |g p-g q| ≤ K*‖p-q‖ := by
  let f := fun p : Plane => (parts J (r^2) (r^2*L) p).1
  let g := fun p : Plane => (parts J (r^2) (r^2*L) p).2
  let m : Plane := (p.1,q.2)
  let c := fun u : Plane => coords u (r^2) (r^2*L)
  have K0 := zero_le_one.trans box.bound_one
  have mb : ‖m‖ ≤ b := norm_prod_le_iff.mpr ⟨(norm_fst_le p).trans pb,(norm_snd_le q).trans qb⟩
  have cb (u : Plane) (hu : ‖u‖ ≤ b) : ‖c u‖ ≤ b :=
    coords_le hu (by simpa [abs_of_nonneg (sq_nonneg r)] using ep) lp
  have cd (u v : Plane) : ‖c u-c v‖ ≤ ‖u-v‖ := by
    dsimp [c]
    rw [coords_sub,sub_self,sub_self]
    exact coords_le le_rfl (by simp) (by simp)
  have hf := (box.transverse J hj p m (r^2) (r^2) (r^2*L) (r^2*L) rfl (cb p pb) (cb m mb)).trans
    (mul_le_mul_of_nonneg_left (cd p m) η0)
  have hm := (norm_fst_le _).trans ((box.lipschitz J hj m q (r^2) (r^2) (r^2*L) (r^2*L)
    (cb m mb) (cb q qb)).trans (mul_le_mul_of_nonneg_left (cd m q) K0))
  have hg := (norm_snd_le _).trans ((box.lipschitz J hj p q (r^2) (r^2) (r^2*L) (r^2*L)
    (cb p pb) (cb q qb)).trans (mul_le_mul_of_nonneg_left (cd p q) K0))
  change |p.2+f p-(q.2+f m)| ≤ η*‖p-m‖ at hf
  change |f m-f q| ≤ K*‖m-q‖ at hm
  have h₁ : ‖p-m‖ = |p.2-q.2| := by simp [m,Prod.norm_def,Real.norm_eq_abs]
  have h₂ : ‖m-q‖ = |p.1-q.1| := by simp [m,Prod.norm_def,Real.norm_eq_abs]
  rw [h₁] at hf
  rw [h₂] at hm
  refine ⟨?_,hg⟩
  rw [show f p-f q+(p.2-q.2) = (p.2+f p-(q.2+f m))+(f m-f q) by ring]
  exact (abs_add_le ..).trans (by linarith only [hf,hm])

/-- Perturb the input height, not the tableau or the step. This
estimate is homogeneous in the exact height difference, even if
the input heights coincide. -/
theorem stage_pair_gap {n : ℕ} {T : Table n} {V : Plane → Plane} {p q : Plane} {s t : Fin n → Plane}
    {τ B K d : ℝ} (B0 : 0 ≤ B) (K0 : 0 ≤ K)
    (row : A06.RowBound T.1 B) (small : |τ| *B*K ≤ 1/2)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖)
    (sp : Stages T.1 V τ p s) (tp : Stages T.1 V τ q t)
    (sb : ∀ i, ‖s i‖ ≤ d) (tb : ∀ i, ‖t i‖ ≤ d) :
    ∀ i, ‖s i-t i‖ ≤ 2*‖p-q‖ ∧
      ‖s i-t i-(p-q)‖ ≤ 2* |τ| *B*K*‖p-q‖ := by
  let m := ‖s-t‖
  have each (i : Fin n) : ‖s i-t i-(p-q)‖ ≤ |τ| *B*K*m := by
    rw [sp i,tp i,show p+τ • ∑ j,T.1 i j • V (s j)-(q+τ • ∑ j,T.1 i j • V (t j))-(p-q) =
      τ • ∑ j,T.1 i j • (V (s j)-V (t j)) by simp_rw [smul_sub,sum_sub_distrib]; module,
      norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ (row i) (mul_nonneg K0 (norm_nonneg _))
      (fun j => (lip _ _ (sb j) (tb j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (s-t) j) K0)))
      (abs_nonneg _)).trans_eq (by ring)
  have mb : m ≤ ‖p-q‖+|τ| *B*K*m := by
    apply (pi_norm_le_iff_of_nonneg (by dsimp [m]; positivity)).mpr
    intro i
    exact (norm_le_norm_sub_add (s i-t i) (p-q)).trans (by linarith only [each i])
  have up : m ≤ 2*‖p-q‖ := by
    nlinarith only [mb,mul_le_mul_of_nonneg_right small (norm_nonneg (s-t))]
  intro i
  refine ⟨(norm_le_pi_norm (s-t) i).trans up,?_⟩
  exact (each i).trans ((mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ |τ| *B*K)).trans_eq (by ring))

/-- Actual endpoint difference for two branches of one tableau at
the same abscissa. In the outward horizontal coordinate the
dominant difference is -h times the input height difference.
The vertical output correction has the slow factor r². -/
theorem actual_map_vertical_secant {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)}
    {J : Data ρ} {T : Table n} {U : Uniform} {b K η B d r h L σ u y₁ y₀ : ℝ} {q₁ q₀ : Plane}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (η0 : 0 ≤ η) (B0 : 0 ≤ B)
    (tiny : B*η ≤ 1/128) (da : d ≤ b) (rp : 0 < r) (r1 : r ≤ 1)
    (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b) (sig : |σ| = 1)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (wt : ∑ i, |T.2.1 i| ≤ B) (one : ∑ i, T.2.1 i = 1)
    (br₁ : branch T (vector J (r^2) (r^2*L)) (ball 0 d) σ h (σ*u,y₁) q₁)
    (br₀ : branch T (vector J (r^2) (r^2*L)) (ball 0 d) σ h (σ*u,y₀) q₀) :
    let e := y₁-y₀
    |σ*(q₁.1-q₀.1)+h*e| ≤ (h/2)* |e| ∧
      |q₁.2-q₀.2-e| ≤ 2*B*K*h*r^2* |e| := by
  let e := y₁-y₀
  let p₁ : Plane := (σ*u,y₁)
  let p₀ : Plane := (σ*u,y₀)
  let V := vector J (r^2) (r^2*L)
  let f := fun p : Plane => (parts J (r^2) (r^2*L) p).1
  let g := fun p : Plane => (parts J (r^2) (r^2*L) p).2
  have K0 := zero_le_one.trans box.bound_one
  have hp := small.positive
  have σsq : σ^2 = 1 := by rw [← sq_abs,sig]; norm_num
  have time : |σ*h| = h := by rw [abs_mul,sig,one_mul,abs_of_pos hp]
  have pd : ‖p₁-p₀‖ = |e| := by simp [p₁,p₀,e,Prod.norm_def,Real.norm_eq_abs]
  obtain ⟨s₁,_,_,st₁,out₁⟩ := br₁
  obtain ⟨s₀,_,_,st₀,out₀⟩ := br₀
  let s := s₁ h
  let t := s₀ h
  have hs (i : Fin n) : ‖s i‖ ≤ d := (mem_ball_zero_iff.mp ((st₁ h ⟨hp.le,le_rfl⟩).2.1 i)).le
  have ht (i : Fin n) : ‖t i‖ ≤ d := (mem_ball_zero_iff.mp ((st₀ h ⟨hp.le,le_rfl⟩).2.1 i)).le
  have r2 : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg r,by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]⟩
  have sli := field_slice hΩ hn box η0 hj r2 ep lp
  have D := stage_pair_gap B0 K0 row (by rw [time]; exact small.contraction)
    (fun v u hv hu => sli.lip v u (hv.trans da) (hu.trans da))
    (st₁ h ⟨hp.le,le_rfl⟩).1 (st₀ h ⟨hp.le,le_rfl⟩).1 hs ht
  have each (i : Fin n) :
      |f (s i)-f (t i)+e| ≤ (2*η+2*h*B*K*(1+K))* |e| ∧
      |g (s i)-g (t i)| ≤ 2*K* |e| := by
    have ⟨h₁,h₂⟩ := D i
    change ‖s i-t i‖ ≤ 2*‖p₁-p₀‖ at h₁
    change ‖s i-t i-(p₁-p₀)‖ ≤ 2* |σ*h| *B*K*‖p₁-p₀‖ at h₂
    rw [pd] at h₁
    rw [pd,time] at h₂
    have x := (norm_fst_le _).trans h₂
    have y := (norm_snd_le _).trans h₂
    change |(s i).1-(t i).1-(σ*u-σ*u)| ≤ _ at x
    rw [sub_self,sub_zero] at x
    change |(s i).2-(t i).2-e| ≤ _ at y
    have yb := (norm_snd_le _).trans h₁
    change |(s i).2-(t i).2| ≤ _ at yb
    obtain ⟨fa,sl⟩ := fast_slow_pair_secants box hj η0 ep lp ((hs i).trans da) ((ht i).trans da)
    change |f (s i)-f (t i)+((s i).2-(t i).2)| ≤ _ at fa
    change |g (s i)-g (t i)| ≤ _ at sl
    have e' := abs_add_le (f (s i)-f (t i)+((s i).2-(t i).2)) (e-((s i).2-(t i).2))
    rw [show f (s i)-f (t i)+((s i).2-(t i).2)+(e-((s i).2-(t i).2)) =
      f (s i)-f (t i)+e by ring,abs_sub_comm e ((s i).2-(t i).2)] at e'
    exact ⟨e'.trans (by nlinarith only [fa,y,mul_le_mul_of_nonneg_left x K0,
      mul_le_mul_of_nonneg_left yb η0]),sl.trans (by nlinarith only [mul_le_mul_of_nonneg_left h₁ K0])⟩
  have weighted {v : Fin n → ℝ} {A : ℝ} (A0 : 0 ≤ A) (bd : ∀ i, |v i| ≤ A) :
      |∑ i,T.2.1 i*v i| ≤ B*A := by
    calc
      _ ≤ ∑ i,|T.2.1 i*v i| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i, |T.2.1 i| *A := sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bd i) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right wt A0
  have hor : |∑ i,T.2.1 i*(f (s i)-f (t i)+e)| ≤ |e|/2 := by
    have a := weighted (show 0 ≤ (2*η+2*h*B*K*(1+K))* |e| by positivity) (fun i => (each i).1)
    refine a.trans ?_
    have p : B*(2*η+2*h*B*K*(1+K)) ≤ 1/2 := by nlinarith only [tiny,small.horizontal]
    nlinarith only [mul_le_mul_of_nonneg_right p (abs_nonneg e)]
  have ver := weighted (show 0 ≤ 2*K* |e| by positivity) (fun i => (each i).2)
  have o₁x := congrArg Prod.fst out₁
  have o₀x := congrArg Prod.fst out₀
  have o₁y := congrArg Prod.snd out₁
  have o₀y := congrArg Prod.snd out₀
  have fx : σ*(q₁.1-q₀.1)+h*e = h*∑ i,T.2.1 i*(f (s i)-f (t i)+e) := by
    have x₁ : q₁.1 = σ*u+σ*h*∑ i,T.2.1 i*f (s i) := by
      simpa only [stepOutput,Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul,V,vector,s,f] using o₁x
    have x₀ : q₀.1 = σ*u+σ*h*∑ i,T.2.1 i*f (t i) := by
      simpa only [stepOutput,Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul,V,vector,t,f] using o₀x
    rw [x₁,x₀]
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,one,one_mul]
    calc
      _ = σ^2*h*(∑ i,T.2.1 i*f (s i)-∑ i,T.2.1 i*f (t i))+h*e := by ring
      _ = _ := by rw [σsq]; ring
  have fy : q₁.2-q₀.2-e = σ*h*r^2*∑ i,T.2.1 i*(g (s i)-g (t i)) := by
    have y₁' : q₁.2 = y₁+σ*h*(∑ i,T.2.1 i*(r^2*g (s i))) := by
      simpa only [stepOutput,Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul,V,vector,s,g] using o₁y
    have y₀' : q₀.2 = y₀+σ*h*(∑ i,T.2.1 i*(r^2*g (t i))) := by
      simpa only [stepOutput,Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul,V,vector,t,g] using o₀y
    rw [y₁',y₀']
    simp_rw [show ∀ i, T.2.1 i*(r^2*g (s i))=r^2*(T.2.1 i*g (s i)) by intro i; ring,
      show ∀ i, T.2.1 i*(r^2*g (t i))=r^2*(T.2.1 i*g (t i)) by intro i; ring,← mul_sum,mul_sub,sum_sub_distrib]
    dsimp [e]; ring
  dsimp only
  change |σ*(q₁.1-q₀.1)+h*e| ≤ _ ∧ |q₁.2-q₀.2-e| ≤ _
  rw [fx,fy,abs_mul,abs_of_pos hp,abs_mul,abs_mul,abs_mul,sig,one_mul,abs_of_nonneg (sq_nonneg r)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hor hp.le]
  · rw [abs_of_pos hp]
    change h*r^2* |∑ i,T.2.1 i*(g (s i)-g (t i))| ≤ 2*B*K*h*r^2* |e|
    nlinarith only [mul_le_mul_of_nonneg_left ver (show 0 ≤ h*r^2 by positivity)]

end
end RKPilot.SmallStep.CompactFold.IndependentWings

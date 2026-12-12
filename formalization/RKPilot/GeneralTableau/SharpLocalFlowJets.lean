module
public import RKPilot.GeneralTableau.SharpLocalFlowChord

/-! Bounded spatial jets on the closed cell. This elementary algebra
is used on the normalized error of the *actual* continuous graph,
not on a replacement graph. There are only two differentiations
of the scalar tangency quotient, so two state derivatives of the
original analytic remainder suffice. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Physical FlowLimit CoupledTransport.SelectedWing
noncomputable section

def IntervalJet (I : Set ℝ) : ℕ → (ℝ → ℝ) → ℝ → Prop
  | 0, f, C => ∀ z ∈ I, |f z|≤C
  | n+1, f, C => (∀ z ∈ I, |f z|≤C) ∧
      ∃ g : ℝ → ℝ, (∀ z∈I, HasDerivWithinAt f (g z) I z) ∧ IntervalJet I n g C

namespace IntervalJet

theorem value {I : Set ℝ} {n : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hf : IntervalJet I n f C) : ∀ z∈I, |f z|≤C := by
  cases n with
  | zero => exact hf
  | succ n => exact hf.1

theorem mono {I : Set ℝ} {n : ℕ} {f : ℝ → ℝ} {C D : ℝ}
    (hf : IntervalJet I n f C) (le : C≤D) : IntervalJet I n f D := by
  induction n generalizing f with
  | zero => exact fun z hz => (hf z hz).trans le
  | succ n ih =>
    obtain ⟨fv,g,der,gj⟩ := hf
    exact ⟨fun z hz => (fv z hz).trans le,g,der,ih gj⟩

theorem lower {I : Set ℝ} {n : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hf : IntervalJet I (n+1) f C) : IntervalJet I n f C := by
  induction n generalizing f with
  | zero => exact hf.1
  | succ n ih =>
    obtain ⟨fv,g,der,gj⟩ := hf
    exact ⟨fv,g,der,ih gj⟩

theorem const (I : Set ℝ) (n : ℕ) (a : ℝ) : IntervalJet I n (fun _ => a) |a| := by
  induction n generalizing a with
  | zero => exact fun _ _ => le_rfl
  | succ n ih =>
    refine ⟨fun _ _ => le_rfl,fun _ => 0,fun z _ => (hasDerivAt_const z a).hasDerivWithinAt,?_⟩
    exact (ih 0).mono (by simpa only [abs_zero] using abs_nonneg a)

theorem ident {I : Set ℝ} {n : ℕ} {C : ℝ}
    (C1 : 1≤C) (xb : ∀ z∈I, |z|≤C) :
    IntervalJet I n (fun z => z) C := by
  cases n with
  | zero => exact xb
  | succ n =>
    exact ⟨xb,fun _ => 1,fun z _ => (hasDerivAt_id' z).hasDerivWithinAt,
      (const I n 1).mono (by simpa only [abs_one] using C1)⟩

theorem add {I : Set ℝ} {n : ℕ} {f g : ℝ → ℝ} {C D : ℝ}
    (hf : IntervalJet I n f C) (hg : IntervalJet I n g D) :
    IntervalJet I n (fun z => f z+g z) (C+D) := by
  induction n generalizing f g with
  | zero =>
    exact fun z hz => (abs_add_le ..).trans (add_le_add (hf z hz) (hg z hz))
  | succ n ih =>
    obtain ⟨fv,f',fd,fj⟩ := hf
    obtain ⟨gv,g',gd,gj⟩ := hg
    exact ⟨fun z hz => (abs_add_le ..).trans (add_le_add (fv z hz) (gv z hz)),
      fun z => f' z+g' z,fun z hz => (fd z hz).fun_add (gd z hz),ih fj gj⟩

theorem scale {I : Set ℝ} {n : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (a : ℝ) (hf : IntervalJet I n f C) : IntervalJet I n (fun z => a*f z) (|a| *C) := by
  induction n generalizing f with
  | zero =>
    intro z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf z hz) (abs_nonneg _)
  | succ n ih =>
    obtain ⟨fv,f',fd,fj⟩ := hf
    refine ⟨fun z hz => ?_,fun z => a*f' z,fun z hz => (fd z hz).const_mul a,ih fj⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (fv z hz) (abs_nonneg _)

theorem neg {I : Set ℝ} {n : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hf : IntervalJet I n f C) : IntervalJet I n (fun z => -f z) C := by
  simpa only [neg_one_mul,abs_neg,abs_one,one_mul] using (scale (-1:ℝ) hf)

theorem sub {I : Set ℝ} {n : ℕ} {f g : ℝ → ℝ} {C D : ℝ}
    (hf : IntervalJet I n f C) (hg : IntervalJet I n g D) :
    IntervalJet I n (fun z => f z-g z) (C+D) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul {I : Set ℝ} {n : ℕ} {f g : ℝ → ℝ} {C D : ℝ}
    (C0 : 0≤C) (D0 : 0≤D) (hf : IntervalJet I n f C) (hg : IntervalJet I n g D) :
    IntervalJet I n (fun z => f z*g z) ((2:ℝ)^n*C*D) := by
  induction n generalizing f g with
  | zero =>
    intro z hz
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul (hf z hz) (hg z hz) (abs_nonneg _) C0
  | succ n ih =>
    have fm := hf.lower
    have gm := hg.lower
    obtain ⟨fv,f',fd,fj⟩ := hf
    obtain ⟨gv,g',gd,gj⟩ := hg
    have b := (ih fj gm).add (ih fm gj)
    refine ⟨?_,fun z => f' z*g z+f z*g' z,fun z hz => ?_,?_⟩
    · intro z hz
      rw [abs_mul]
      have a := mul_le_mul (fv z hz) (gv z hz) (abs_nonneg _) C0
      have p := mul_le_mul_of_nonneg_right (show (1:ℝ)≤2^(n+1) from one_le_pow₀ (by norm_num)) (mul_nonneg C0 D0)
      nlinarith only [a,p]
    · convert (fd z hz).mul (gd z hz) using 1
    · exact b.mono (by rw [pow_succ]; ring_nf; exact le_rfl)

theorem mul2 {I : Set ℝ} {n : ℕ} {f g : ℝ → ℝ} {C D : ℝ}
    (hn : n≤2) (C0 : 0≤C) (D0 : 0≤D)
    (hf : IntervalJet I n f C) (hg : IntervalJet I n g D) :
    IntervalJet I n (fun z => f z*g z) (4*C*D) :=
  (mul C0 D0 hf hg).mono (by
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn)
      (mul_nonneg C0 D0)
    norm_num at a
    nlinarith only [a])

def invBudget : ℕ → ℝ → ℝ
  | 0, _ => 8
  | n+1, C => 8+(2:ℝ)^(2*n)*C*(invBudget n C)^2

theorem invBudget_nonneg (n : ℕ) {C : ℝ} (C0 : 0≤C) : 0 ≤ invBudget n C := by
  cases n <;> simp only [invBudget] <;> positivity

theorem inv {I : Set ℝ} {n : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (C0 : 0≤C) (hf : IntervalJet I n f C)
    (low : ∀ z∈I, (1/8:ℝ)≤f z) :
    IntervalJet I n (fun z => (f z)⁻¹) (invBudget n C) := by
  have val (z : ℝ) (hz : z∈I) : |(f z)⁻¹|≤8 := by
    have p : 0<f z := (by norm_num : 0<(1/8:ℝ)).trans_le (low z hz)
    rw [abs_inv,abs_of_pos p,inv_eq_one_div,div_le_iff₀ p]
    linarith only [low z hz]
  induction n with
  | zero => exact val
  | succ n ih =>
    have fi := ih hf.lower
    obtain ⟨fv,g,gd,gj⟩ := hf
    let E := invBudget n C
    have E0 : 0≤E := invBudget_nonneg n C0
    -- derivative -(g/f²) by the true quotient rule
    have bb := mul (show 0≤(2:ℝ)^n*C*E by positivity) E0 (mul C0 E0 gj fi) fi
    have cb : (2:ℝ)^n*((2:ℝ)^n*C*E)*E = (2:ℝ)^(2*n)*C*E^2 := by
      rw [show 2*n=n+n by omega,pow_add]; ring
    refine ⟨fun z hz => (val z hz).trans (by
      dsimp [invBudget]; have := show 0≤(2:ℝ)^(2*n)*C*E^2 by positivity
      change _≤8+(2:ℝ)^(2*n)*C*E^2
      linarith),fun z => -(g z*(f z)⁻¹*(f z)⁻¹),fun z hz => ?_,?_⟩
    · have p : 0<f z := (by norm_num : 0<(1/8:ℝ)).trans_le (low z hz)
      convert (gd z hz).inv p.ne' using 1
      field_simp [p.ne']
    · exact bb.neg.mono (by rw [cb]; dsimp [invBudget]; linarith)

end IntervalJet

def profileLinear {ρ : Radii} (J : Data ρ) (z : ℝ) : ℝ :=
  (J.1 0+J.1 1)*z^3+2*Fold.theta J.1 (center J)*z
def profileLinearSlope {ρ : Radii} (J : Data ρ) (z : ℝ) : ℝ :=
  3*(J.1 0+J.1 1)*z^2+2*Fold.theta J.1 (center J)
def profileSlope {ρ : Radii} (J : Data ρ) (w : Wing) (r z : ℝ) : ℝ :=
  2*z+(outward w*r)*profileLinearSlope J z
def normalizedFlowError {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  (u z-(foldParabola z+r*radiusGraphJet J w z))/r^2
def normalizedSlopeError {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (p : ℝ → ℝ) (z : ℝ) : ℝ :=
  (p z-profileSlope J w r z)/r^2

/-- The normalized tangency equation. The explicit numerator contains
only the original normalized analytic error, normalized height
error, and bounded polynomial coefficients. In particular it has no
negative step power. -/
def normalizedFastError {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ)
    (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  let v := normalizedFlowError J w r u z
  (-v)+(outward w*r)*J.1 1*z*v+J.1 1*z*profileLinear J z+
    outward w*J.1 3*((L-center J)/r)*z+
      (scaledFoldRemainder J w r L (z,u z)).1/r^2

def normalizedSlowError {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ)
    (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  (outward w*r)*J.1 5*normalizedFlowError J w r u z+
    J.1 5*profileLinear J z-outward w*((L-center J)/r)+
      (scaledFoldRemainder J w r L (z,u z)).2/r^2

theorem normalized_flow_fast_identity {ρ : Radii} (J : Data ρ) (w : Wing) {r : ℝ}
    (rp : 0<r) (L : ℝ) (u : ℝ → ℝ) (z : ℝ) (comp : J.1 3+2≠0) :
    (scaledRates J w r L (z,u z)).1 =
      1/2+(outward w*r)*firstFastSlope J*z+r^2*normalizedFastError J w r L u z := by
  have e := congrArg Prod.fst (actual_first_rate_identity J w r L z (u z) comp)
  dsimp [normalizedFastError,normalizedFlowError,profileLinear,radiusGraphJet,firstFlowRate] at *
  cases w <;> simp only [outward] at * <;> field_simp [rp.ne'] at * <;> nlinarith only [e]

theorem normalized_flow_slow_identity {ρ : Radii} (J : Data ρ) (w : Wing) {r : ℝ}
    (rp : 0<r) (L : ℝ) (u : ℝ → ℝ) (z : ℝ) (comp : J.1 3+2≠0) :
    (scaledRates J w r L (z,u z)).2 =
      z+(outward w*r)*((J.1 4+J.1 5)*z^2+Fold.theta J.1 (center J))+
        r^2*normalizedSlowError J w r L u z := by
  have e := congrArg Prod.snd (actual_first_rate_identity J w r L z (u z) comp)
  dsimp [normalizedSlowError,normalizedFlowError,profileLinear,radiusGraphJet,firstFlowRate] at *
  cases w <;> simp only [outward] at * <;> field_simp [rp.ne'] at * <;> nlinarith only [e]

theorem normalized_slope_identity {ρ : Radii} (J : Data ρ) (w : Wing) {r L : ℝ}
    (rp : 0<r) (comp : J.1 3+2≠0) (u p : ℝ → ℝ) (z : ℝ)
    (tan : (scaledRates J w r L (z,u z)).2 = p z*(scaledRates J w r L (z,u z)).1)
    (fast : 0<(scaledRates J w r L (z,u z)).1) :
    normalizedSlopeError J w r p z =
      (normalizedSlowError J w r L u z-profileSlope J w r z*normalizedFastError J w r L u z-
        profileLinearSlope J z*firstFastSlope J*z)/(scaledRates J w r L (z,u z)).1 := by
  have a := normalized_flow_fast_identity J w rp L u z comp
  have b := normalized_flow_slow_identity J w rp L u z comp
  rw [normalizedSlopeError]
  apply (div_eq_div_iff (sq_pos_of_pos rp).ne' fast.ne').mpr
  have h : z+(outward w*r)*((J.1 4+J.1 5)*z^2+Fold.theta J.1 (center J))-
      profileSlope J w r z*(1/2+(outward w*r)*firstFastSlope J*z)=
        -r^2*profileLinearSlope J z*firstFastSlope J*z := by
    unfold profileSlope profileLinearSlope firstFastSlope
    cases w <;> simp only [outward] <;> ring
  -- Use the exact tangency equation and only the two exact rate identities.
  nlinarith only [tan,congrArg (fun x => profileSlope J w r z*x) a,b,h]

theorem IntervalJet.congr_on {I : Set ℝ} {n : ℕ} {f g : ℝ → ℝ} {C : ℝ}
    (hf : IntervalJet I n f C) (eq : ∀ z∈I, g z=f z) :
    IntervalJet I n g C := by
  cases n with
  | zero => exact fun z hz => by rw [eq z hz]; exact hf z hz
  | succ n =>
    obtain ⟨fv,d,der,dj⟩ := hf
    exact ⟨fun z hz => by rw [eq z hz]; exact fv z hz,d,
      fun z hz => (der z hz).congr eq (eq z hz),dj⟩

def profileLinearBudget (S : ℝ) := 32*S^4+2*S^2
def profileLinearSlopeBudget (S : ℝ) := 24*S^3+2*S
def profileSlopeBudget (S : ℝ) := 2*S+profileLinearSlopeBudget S

def normalizedFastBudget (S W E : ℝ) :=
  W+4*S^2*W+4*S^2*profileLinearBudget S+S^3+E
def normalizedSlowBudget (S W E : ℝ) :=
  S*W+S*profileLinearBudget S+S+E
def normalizedSpeedBudget (S W E : ℝ) :=
  1/2+3*S^2+normalizedFastBudget S W E
def normalizedNumeratorBudget (S W E : ℝ) :=
  normalizedSlowBudget S W E+4*profileSlopeBudget S*normalizedFastBudget S W E+
    4*profileLinearSlopeBudget S*(3*S^2)
def normalizedSlopeBudget (n : ℕ) (S W E : ℝ) :=
  4*normalizedNumeratorBudget S W E*IntervalJet.invBudget n (normalizedSpeedBudget S W E)

theorem profile_polynomial_jets {ρ : Radii} {J : Data ρ} {w : Wing}
    {I : Set ℝ} {n : ℕ} {r S : ℝ}
    (rp : 0<r) (r1 : r≤1) (n2 : n≤2) (S1 : 1≤S)
    (coeff : ∀ i, |J.1 i|≤S) (th : |Fold.theta J.1 (center J)|≤S)
    (xb : ∀ z∈I, |z|≤S) :
    IntervalJet I n (profileLinear J) (profileLinearBudget S) ∧
    IntervalJet I n (profileLinearSlope J) (profileLinearSlopeBudget S) ∧
    IntervalJet I n (profileSlope J w r) (profileSlopeBudget S) ∧
    IntervalJet I n (fun z => firstFastSlope J*z) (3*S^2) := by
  have S0 := zero_le_one.trans S1
  have xj : IntervalJet I n (fun z => z) S := IntervalJet.ident S1 xb
  have x2 : IntervalJet I n (fun z => z*z) (4*S*S) := xj.mul2 n2 S0 S0 xj
  have x3 : IntervalJet I n (fun z => (z*z)*z) (4*(4*S*S)*S) :=
    x2.mul2 n2 (by positivity) S0 xj
  have f : |J.1 0+J.1 1|≤2*S := (abs_add_le ..).trans (by linarith only [coeff 0,coeff 1])
  have g : |J.1 4+J.1 5|≤2*S := (abs_add_le ..).trans (by linarith only [coeff 4,coeff 5])
  have a : |firstFastSlope J|≤3*S := by
    unfold firstFastSlope
    rw [abs_div,show |(4:ℝ)|=4 by norm_num]
    have b := abs_sub (2*(J.1 4+J.1 5)) (3*(J.1 0+J.1 1))
    rw [abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,show |(3:ℝ)|=3 by norm_num] at b
    linarith only [b,f,g,S0]
  have u₁ : IntervalJet I n (profileLinear J) (profileLinearBudget S) := by
    have b : IntervalJet I n (fun z => (J.1 0+J.1 1)*((z*z)*z)+
        (2*Fold.theta J.1 (center J))*z)
        (|J.1 0+J.1 1| *(4*(4*S*S)*S)+|2*Fold.theta J.1 (center J)| *S) :=
      (x3.scale (J.1 0+J.1 1)).add (xj.scale (2*Fold.theta J.1 (center J)))
    have e : (fun z => (J.1 0+J.1 1)*((z*z)*z)+(2*Fold.theta J.1 (center J))*z)=profileLinear J := by
      funext z; unfold profileLinear; ring
    rw [e] at b
    apply b.mono
    unfold profileLinearBudget
    rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
    nlinarith only [mul_le_mul_of_nonneg_right f (show 0≤4*(4*S*S)*S by positivity),
      mul_le_mul_of_nonneg_left th (show 0≤2*S by positivity)]
  have v₁ : IntervalJet I n (profileLinearSlope J) (profileLinearSlopeBudget S) := by
    have b := (x2.scale (3*(J.1 0+J.1 1))).add (IntervalJet.const I n (2*Fold.theta J.1 (center J)))
    have e : (fun z => 3*(J.1 0+J.1 1)*(z*z)+2*Fold.theta J.1 (center J))=profileLinearSlope J := by
      funext z; unfold profileLinearSlope; ring
    rw [e] at b
    apply b.mono
    unfold profileLinearSlopeBudget
    rw [abs_mul,abs_mul,show |(3:ℝ)|=3 by norm_num,show |(2:ℝ)|=2 by norm_num]
    nlinarith only [mul_le_mul_of_nonneg_right f (show 0≤3*(4*S*S) by positivity),th]
  have p₁ : IntervalJet I n (profileSlope J w r) (profileSlopeBudget S) := by
    have e := (xj.scale 2).add (v₁.scale (outward w*r))
    change IntervalJet I n (profileSlope J w r) _ at e
    apply e.mono
    rw [abs_mul,outward_abs,one_mul,abs_of_pos rp,show |(2:ℝ)|=2 by norm_num]
    unfold profileSlopeBudget
    have b : 0≤profileLinearSlopeBudget S := by unfold profileLinearSlopeBudget; positivity
    exact add_le_add_right (mul_le_of_le_one_left b r1) (2*S)
  exact ⟨u₁,v₁,p₁,(xj.scale _).mono (by nlinarith only [mul_le_mul_of_nonneg_right a S0])⟩

set_option maxHeartbeats 2400000 in
/-- Bootstrap of the normalized slope using the *actual* scalar
tangency equation. Both orders n=1,2 use the same identity.
E is the bound on the normalized analytic remainder along the
actual graph; W bounds the normalized graph error and its jets. -/
theorem normalized_slope_jet {ρ : Radii} {J : Data ρ} {w : Wing}
    {I : Set ℝ} {u p : ℝ → ℝ} {n : ℕ} {r L S W E : ℝ}
    (rp : 0<r) (r1 : r≤1) (n2 : n≤2) (S1 : 1≤S) (W0 : 0≤W) (E0 : 0≤E)
    (coeff : ∀ i, |J.1 i|≤S) (th : |Fold.theta J.1 (center J)|≤S)
    (xb : ∀ z∈I, |z|≤S) (window : |L-center J|≤S*r) (comp : J.1 3+2≠0)
    (tangent : ∀ z∈I,(scaledRates J w r L (z,u z)).2=p z*(scaledRates J w r L (z,u z)).1)
    (fast : ∀ z∈I, (1/8:ℝ)≤(scaledRates J w r L (z,u z)).1)
    (wj : IntervalJet I n (normalizedFlowError J w r u) W)
    (ex : IntervalJet I n (fun z => (scaledFoldRemainder J w r L (z,u z)).1/r^2) E)
    (ey : IntervalJet I n (fun z => (scaledFoldRemainder J w r L (z,u z)).2/r^2) E) :
    IntervalJet I n (normalizedSlopeError J w r p) (normalizedSlopeBudget n S W E) := by
  let k := outward w*r
  let l := (L-center J)/r
  let v := normalizedFlowError J w r u
  let R := normalizedFastBudget S W E
  let B := normalizedSlowBudget S W E
  let A := normalizedSpeedBudget S W E
  let N := normalizedNumeratorBudget S W E
  let X := fun z => (scaledRates J w r L (z,u z)).1
  have S0 := zero_le_one.trans S1
  have kabs : |k|=r := by unfold k; rw [abs_mul,outward_abs,one_mul,abs_of_pos rp]
  have labs : |l|≤S := by unfold l; rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]; exact window
  have xj : IntervalJet I n (fun z => z) S := IntervalJet.ident S1 xb
  obtain ⟨uj,vj,pj,aj⟩ := profile_polynomial_jets (J := J) (w := w) rp r1 n2 S1 coeff th xb
  have ub0 : 0≤profileLinearBudget S := by unfold profileLinearBudget; positivity
  have vb0 : 0≤profileLinearSlopeBudget S := by unfold profileLinearSlopeBudget; positivity
  have pb0 : 0≤profileSlopeBudget S := by unfold profileSlopeBudget; positivity
  have ku (i : Fin 7) : |k*J.1 i|≤S := by
    rw [abs_mul,kabs]
    exact (mul_le_mul r1 (coeff i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have dl : |outward w*J.1 3*l|≤S^2 := by
    rw [abs_mul,abs_mul,outward_abs,one_mul]
    exact (mul_le_mul (coeff 3) labs (abs_nonneg _) S0).trans_eq (by ring)
  have f1 : IntervalJet I n (fun z => k*J.1 1*(z*v z)) (4*S^2*W) :=
    ((xj.mul2 n2 S0 W0 wj).scale _).mono (by
      have e := mul_le_mul_of_nonneg_right (ku 1) (show 0≤4*S*W by positivity)
      nlinarith only [e])
  have f2 : IntervalJet I n (fun z => J.1 1*(z*profileLinear J z)) (4*S^2*profileLinearBudget S) :=
    ((xj.mul2 n2 S0 ub0 uj).scale _).mono (by
      have e := mul_le_mul_of_nonneg_right (coeff 1) (show 0≤4*S*profileLinearBudget S by positivity)
      nlinarith only [e])
  have f3 : IntervalJet I n (fun z => (outward w*J.1 3*l)*z) (S^3) :=
    (xj.scale _).mono (by nlinarith only [mul_le_mul_of_nonneg_right dl S0])
  have rj : IntervalJet I n (normalizedFastError J w r L u) R := by
    have e := wj.neg.add f1 |>.add f2 |>.add f3 |>.add ex
    have eq : (fun z => -v z+k*J.1 1*(z*v z)+J.1 1*(z*profileLinear J z)+
      (outward w*J.1 3*l)*z+(scaledFoldRemainder J w r L (z,u z)).1/r^2) =
      normalizedFastError J w r L u := by
      funext z
      unfold normalizedFastError v k l
      ring
    rw [eq] at e
    exact e
  have s1 : IntervalJet I n (fun z => (k*J.1 5)*v z) (S*W) :=
    (wj.scale _).mono (mul_le_mul_of_nonneg_right (ku 5) W0)
  have s2 : IntervalJet I n (fun z => J.1 5*profileLinear J z) (S*profileLinearBudget S) :=
    (uj.scale _).mono (mul_le_mul_of_nonneg_right (coeff 5) ub0)
  have s3 : IntervalJet I n (fun _ => -(outward w*l)) S := (IntervalJet.const I n _).mono (by
    rw [abs_neg,abs_mul,outward_abs,one_mul]; exact labs)
  have bj : IntervalJet I n (normalizedSlowError J w r L u) B := by
    have e := s1.add s2 |>.add s3 |>.add ey
    have eq : (fun z => k*J.1 5*v z+J.1 5*profileLinear J z+
        -(outward w*l)+(scaledFoldRemainder J w r L (z,u z)).2/r^2) =
      normalizedSlowError J w r L u := by funext z; unfold normalizedSlowError v k l; ring
    rw [eq] at e
    exact e
  have R0 : 0≤R := by unfold R normalizedFastBudget; positivity
  have B0 : 0≤B := by unfold B normalizedSlowBudget; positivity
  have A0 : 0≤A := by unfold A normalizedSpeedBudget; positivity
  have N0 : 0≤N := by unfold N normalizedNumeratorBudget; positivity
  have aj' : IntervalJet I n (fun z => k*(firstFastSlope J*z)) (3*S^2) := (aj.scale k).mono (by
    rw [kabs]; exact mul_le_of_le_one_left (by positivity) r1)
  have v : IntervalJet I n (fun z => r^2*normalizedFastError J w r L u z) R := (rj.scale (r^2)).mono (by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact mul_le_of_le_one_left R0 (by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]))
  have x : IntervalJet I n X A := by
    have e := (IntervalJet.const I n (1/2:ℝ)).add aj' |>.add v
    have eq : (fun z => 1/2+k*(firstFastSlope J*z)+r^2*normalizedFastError J w r L u z)=X := by
      funext z
      unfold X k
      rw [normalized_flow_fast_identity J w rp L u z comp]
      ring
    rw [eq] at e
    change IntervalJet I n X (1/2+3*S^2+R)
    simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] using e
  have inv := x.inv A0 fast
  have nr := bj.sub (pj.mul2 n2 pb0 R0 rj) |>.sub (vj.mul2 n2 vb0 (by positivity) aj)
  have q := nr.mul2 n2 N0 (IntervalJet.invBudget_nonneg n A0) inv
  apply q.congr_on
  intro z hz
  rw [normalized_slope_identity J w rp comp u p z (tangent z hz) ((by norm_num : (0:ℝ)<1/8).trans_le (fast z hz))]
  unfold X
  rw [div_eq_mul_inv]
  ring

theorem first_profile_derivative {ρ : Radii} (J : Data ρ) (w : Wing) (r z : ℝ) :
    HasDerivAt (fun x => foldParabola x+r*radiusGraphJet J w x) (profileSlope J w r z) z := by
  have x := hasDerivAt_id' z
  have a := (x.pow 2).sub_const (1/2:ℝ)
  have b := (((x.pow 3).const_mul (J.1 0+J.1 1)).add
    (x.const_mul (2*Fold.theta J.1 (center J)))).const_mul (outward w*r)
  convert a.add b using 1
  · funext z
    unfold foldParabola radiusGraphJet
    dsimp
    ring
  · unfold profileSlope profileLinearSlope
    norm_num; ring; simp

theorem profile_slope_eq {ρ : Radii} (J : Data ρ) (w : Wing) (r z : ℝ) :
    profileSlope J w r z=2*z+r*radiusGraphJetSlope J w z := by
  unfold profileSlope profileLinearSlope radiusGraphJetSlope
  ring

def slopeBootstrapBudget (S : ℝ) :=
  normalizedSlopeBudget 1 S S (S^2)
def slopeSecondRemainderBudget (S : ℝ) :=
  S+S^2+S^3+S*(profileSlopeBudget S+slopeBootstrapBudget S)
def actualSlopeRemainderBudget (S : ℝ) :=
  normalizedSlopeBudget 2 S (S+slopeBootstrapBudget S) (slopeSecondRemainderBudget S)

set_option maxHeartbeats 2000000 in
/-- The missing higher spatial order of the *actual* continuous
graph is obtained by bootstrapping the normalized tangency
equation twice. Only the value/slope first-radius profile and the
proved original analytic state jet are used. No differentiability
with respect to r or extension across the section is necessary. -/
theorem actual_flow_normalized_slope_jet {ρ : Radii} {J : Data ρ} {w : Wing}
    {I : Set ℝ} {u p : ℝ → ℝ} {r L P S : ℝ}
    (rp : 0<r) (r1 : r≤1) (S1 : 1≤S)
    (coeff : ∀ i, |J.1 i|≤S) (th : |Fold.theta J.1 (center J)|≤S)
    (window : |L-center J|≤S*r) (comp : J.1 3+2≠0)
    (jet : LocalRemainderJet (scaledFoldRemainder J w r L) P (S*r^2))
    (box : ∀ z∈I, ‖((z,u z):Plane)‖≤P)
    (xb : ∀ z∈I, |z|≤S) (pb : ∀ z∈I, |p z|≤S)
    (state : ∀ z∈I, |u z-(foldParabola z+r*radiusGraphJet J w z)|≤S*r^2)
    (slope : ∀ z∈I, |p z-(2*z+r*radiusGraphJetSlope J w z)|≤S*r^2)
    (der : ∀ z∈I, HasDerivWithinAt u (p z) I z)
    (tangent : ∀ z∈I, (scaledRates J w r L (z,u z)).2=p z*(scaledRates J w r L (z,u z)).1)
    (fast : ∀ z∈I, (1/8:ℝ)≤(scaledRates J w r L (z,u z)).1) :
    IntervalJet I 1 (normalizedSlopeError J w r p) (slopeBootstrapBudget S) ∧
    IntervalJet I 2 (normalizedSlopeError J w r p) (actualSlopeRemainderBudget S) := by
  let W := normalizedFlowError J w r u
  let g := normalizedSlopeError J w r p
  let E := scaledFoldRemainder J w r L
  let q := fun z => ((z,u z):Plane)
  let v := fun z => ((1,p z):Plane)
  let B := slopeBootstrapBudget S
  let C := slopeSecondRemainderBudget S
  have S0 := zero_le_one.trans S1
  have r2 : r^2≤1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have scale {x M : ℝ} (hx : |x|≤M*r^2) : |x/r^2|≤M := by
    rw [abs_div,abs_of_nonneg (sq_nonneg r),div_le_iff₀ (sq_pos_of_pos rp)]
    exact hx
  have W0 (z : ℝ) (hz : z∈I) : |W z|≤S := scale (state z hz)
  have g0 (z : ℝ) (hz : z∈I) : |g z|≤S := by
    apply scale
    rw [profile_slope_eq J w r z]
    exact slope z hz
  have Wd (z : ℝ) (hz : z∈I) : HasDerivWithinAt W (g z) I z :=
    ((der z hz).fun_sub (first_profile_derivative J w r z).hasDerivWithinAt).div_const _
  have Wj : IntervalJet I 1 W S := ⟨W0,g,Wd,g0⟩
  obtain ⟨D,D₂,Ddata⟩ := jet.data
  have vb (z : ℝ) (hz : z∈I) : ‖v z‖≤S := by unfold v; rw [norm_prod_le_iff]; exact ⟨by simpa using S1,pb z hz⟩
  have qd (z : ℝ) (hz : z∈I) : HasDerivWithinAt q (v z) I z :=
    (hasDerivAt_id' z).hasDerivWithinAt.prodMk (der z hz)
  have Ed (z : ℝ) (hz : z∈I) :
      HasDerivWithinAt (fun z => E (q z)) (D (q z) (v z)) I z :=
    (Ddata (q z) (box z hz)).2.1.comp_hasDerivWithinAt z (qd z hz)
  have ev (z : ℝ) (hz : z∈I) : ‖E (q z)‖≤S*r^2 := (Ddata _ (box z hz)).1
  have eb (z : ℝ) (hz : z∈I) : ‖D (q z) (v z)‖≤S^2*r^2 :=
    ((D (q z)).le_opNorm (v z)).trans (by
      have b := mul_le_mul (Ddata _ (box z hz)).2.2.1 (vb z hz) (norm_nonneg _) (by positivity)
      nlinarith only [b])
  have prv (z : ℝ) (hz : z∈I) : ‖E (q z)‖≤S^2*r^2 := (ev z hz).trans (by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S1 S0) (sq_nonneg r)
    nlinarith only [h])
  have exd (z : ℝ) (hz : z∈I) : HasDerivWithinAt (fun x => (E (q x)).1/r^2)
      ((D (q z) (v z)).1/r^2) I z :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z (Ed z hz)).div_const _
  have eyd (z : ℝ) (hz : z∈I) : HasDerivWithinAt (fun x => (E (q x)).2/r^2)
      ((D (q z) (v z)).2/r^2) I z :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z (Ed z hz)).div_const _
  have ex1 : IntervalJet I 1 (fun z => (E (q z)).1/r^2) (S^2) :=
    ⟨fun z hz => scale ((norm_fst_le _).trans (prv z hz)),_,exd,
      fun z hz => scale ((norm_fst_le _).trans (eb z hz))⟩
  have ey1 : IntervalJet I 1 (fun z => (E (q z)).2/r^2) (S^2) :=
    ⟨fun z hz => scale ((norm_snd_le _).trans (prv z hz)),_,eyd,
      fun z hz => scale ((norm_snd_le _).trans (eb z hz))⟩
  have g1 : IntervalJet I 1 g B :=
    normalized_slope_jet rp r1 (by decide) S1 S0 (sq_nonneg _) coeff th xb window comp tangent fast Wj ex1 ey1
  have B0 : 0≤B := by
    unfold B slopeBootstrapBudget normalizedSlopeBudget
    have x : 0≤normalizedNumeratorBudget S S (S^2) := by
      simp only [normalizedNumeratorBudget,normalizedSlowBudget,normalizedFastBudget,
        profileLinearBudget,profileLinearSlopeBudget,profileSlopeBudget]
      positivity
    have y : 0≤normalizedSpeedBudget S S (S^2) := by
      unfold normalizedSpeedBudget normalizedFastBudget profileLinearBudget
      positivity
    have z := IntervalJet.invBudget_nonneg 1 y
    positivity
  have W2 : IntervalJet I 2 W (S+B) := ⟨fun z hz => (W0 z hz).trans (by linarith),
    g,Wd,g1.mono (by linarith)⟩
  have pstar := (profile_polynomial_jets (J := J) (w := w) rp r1 (show 1≤2 by decide)
    S1 coeff th xb).2.2.1
  have pj : IntervalJet I 1 p (profileSlopeBudget S+B) := by
    have gscale : IntervalJet I 1 (fun z => r^2*g z) B := (g1.scale (r^2)).mono (by
      rw [abs_of_nonneg (sq_nonneg r)]; exact mul_le_of_le_one_left B0 r2)
    have e := pstar.add gscale
    apply e.congr_on
    intro z _
    unfold g normalizedSlopeError
    field_simp [rp.ne']
    ring
  obtain ⟨_,p',pd,p'b⟩ := pj
  have vd (z : ℝ) (hz : z∈I) : HasDerivWithinAt v (0,p' z) I z :=
    (hasDerivAt_const z (1:ℝ)).hasDerivWithinAt.prodMk (pd z hz)
  have edd (z : ℝ) (hz : z∈I) :
      HasDerivWithinAt (fun z => D (q z) (v z)) (D₂ (q z) (v z) (v z)+D (q z) (0,p' z)) I z := by
    have d := (Ddata (q z) (box z hz)).2.2.2.1.comp_hasDerivWithinAt z (qd z hz)
    exact d.clm_apply (vd z hz)
  have e2b (z : ℝ) (hz : z∈I) :
      ‖D₂ (q z) (v z) (v z)+D (q z) (0,p' z)‖≤(S^3+S*(profileSlopeBudget S+B))*r^2 := by
    refine (norm_add_le ..).trans ?_
    have a := (bilinear_norm (D₂ (q z)) (v z) (v z)).trans (by
      calc _ ≤ (S*r^2)*S*S := by gcongr <;> first | exact (Ddata (q z) (box z hz)).2.2.2.2 | exact vb z hz
           _ = S^3*r^2 := by ring)
    have bnd : ‖((0,p' z):Plane)‖≤profileSlopeBudget S+B := by
      rw [norm_prod_le_iff]
      exact ⟨by simp; have := p'b z hz; exact (abs_nonneg _).trans this,p'b z hz⟩
    have b := ((D (q z)).le_opNorm ((0,p' z):Plane)).trans (by
      have h := mul_le_mul (Ddata _ (box z hz)).2.2.1 bnd (norm_nonneg _) (by positivity)
      exact h)
    nlinarith only [a,b]
  have ps0 : 0≤profileSlopeBudget S := by unfold profileSlopeBudget profileLinearSlopeBudget; positivity
  have C0 : 0≤C := by unfold C slopeSecondRemainderBudget; positivity
  have BC : S^2≤C := by
    unfold C slopeSecondRemainderBudget
    nlinarith only [ps0,B0,S0,(show 0≤S^3 by positivity),mul_nonneg S0 (add_nonneg ps0 B0)]
  have CC : S^3+S*(profileSlopeBudget S+B)≤C := by unfold C slopeSecondRemainderBudget; nlinarith only [S0,sq_nonneg S]
  have ex2 : IntervalJet I 2 (fun z => (E (q z)).1/r^2) C := by
    refine ⟨fun z hz => (ex1.value z hz).trans BC,_,exd,?_⟩
    refine ⟨fun z hz => (scale ((norm_fst_le _).trans (eb z hz))).trans BC,
      fun z => (D₂ (q z) (v z) (v z)+D (q z) (0,p' z)).1/r^2,?_,?_⟩
    · intro z hz
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z (edd z hz)).div_const _
    · intro z hz
      exact (scale ((norm_fst_le _).trans (e2b z hz))).trans CC
  have ey2 : IntervalJet I 2 (fun z => (E (q z)).2/r^2) C := by
    refine ⟨fun z hz => (ey1.value z hz).trans BC,_,eyd,?_⟩
    refine ⟨fun z hz => (scale ((norm_snd_le _).trans (eb z hz))).trans BC,
      fun z => (D₂ (q z) (v z) (v z)+D (q z) (0,p' z)).2/r^2,?_,?_⟩
    · intro z hz
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt z (edd z hz)).div_const _
    · intro z hz
      exact (scale ((norm_snd_le _).trans (e2b z hz))).trans CC
  exact ⟨g1,normalized_slope_jet rp r1 le_rfl S1 (add_nonneg S0 B0) C0 coeff th xb window comp tangent fast W2 ex2 ey2⟩

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp

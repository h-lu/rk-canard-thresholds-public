module
public import RKPilot.GeneralTableau.MatchedCommonActualHermiteCenterDerivative

/-! R33. Normalize the actual center error only after the
differentiated finite Green identity. Retain the physical moving
launch and the actual characteristic correction, including their
total derivatives and the finite Hermite terminal moment. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The complete normalized center column, with literal terminal
correction, corrected launch, product-remainder and Hermite terms. -/
def hermiteNormalizedCenterColumn (A : RetainedHermiteMotion) (I : Set ℝ)
    (L r h s gamma q : ℝ) (N : ℕ) (v E : ℝ→ℝ) : ℝ :=
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  let H := h*r
  dP N*(v L-q)+P N*derivWithin v I L+
    (dP N*E L+P N*derivWithin E I L)/(h^2*r^4)+
    (∑ k∈range N,(dP k*A.rem k L+P k*derivWithin (A.rem k) I L))/H^2-
      s*H*gamma*derivWithin (retainedHermiteQuadrature A H N) I L

theorem hermite_normalized_center_column {A : RetainedHermiteMotion} {I : Set ℝ}
    {L r h s gamma q Claunch Mv Kmesh δ : ℝ} {N : ℕ} {cn v E : ℝ→ℝ}
    (rp : 0<r) (hp : 0<h) (uid : UniqueDiffWithinAt ℝ I L)
    (center : HermiteCenterReadback A I L (h*r) cn)
    (terminal : HermiteTerminalReadback A I L (h*r) r q Claunch h Mv Kmesh δ N v E)
    (green : RetainedHermiteGreenDerivative A I L (h*r) s gamma N) :
    HasDerivWithinAt cn (hermiteNormalizedCenterColumn A I L r h s gamma q N v E) I L := by
  have e := center.column
  have eq : derivWithin (A.e 0) I L/(h*r)^2=
      hermiteNormalizedCenterColumn A I L r h s gamma q N v E := by
    rw [green.total,terminal.column.derivWithin uid,terminal.value]
    unfold hermiteNormalizedCenterColumn
    dsimp only
    field_simp [rp.ne',hp.ne']
    ring
  exact eq ▸ e

def retainedHermiteTerminalMoment (A : RetainedHermiteMotion) (H s gamma : ℝ)
    (N : ℕ) (l : ℝ) : ℝ :=
  s*H*gamma*(retainedHermitePrefix A N l*A.z N l/2)

/-- Read the actual moving finite endpoint moment in the same
normalization as the R30 signed Hermite value cancellation. -/
theorem retained_hermite_terminal_moment_column {A : RetainedHermiteMotion} {I : Set ℝ}
    {L r h s gamma q Claunch Mv Kmesh δ : ℝ} {N : ℕ} {v E : ℝ→ℝ}
    (rp : 0<r) (hp : 0<h) (h1 : h≤1) (uid : UniqueDiffWithinAt ℝ I L)
    (sabs : |s|=1) (δp : 0<δ) (Km0 : 0≤Kmesh)
    (pp : 0≤retainedHermitePrefix A N L)
    (pD : HasDerivWithinAt (retainedHermitePrefix A N) (retainedHermitePrefixColumn A I L N) I L)
    (endData : HermiteTerminalReadback A I L (h*r) r q Claunch h Mv Kmesh δ N v E) :
    let P := retainedHermitePrefix A N L
    let dP := retainedHermitePrefixColumn A I L N
    let H := h*r
    HasDerivWithinAt (retainedHermiteTerminalMoment A H s gamma N)
      (s*H*gamma*(dP*A.z N L+P*derivWithin (A.z N) I L)/2) I L ∧
    |derivWithin (retainedHermiteTerminalMoment A H s gamma N) I L|≤
      |gamma| *δ/2*(|dP|+P*Kmesh*r) := by
  let P := retainedHermitePrefix A N L
  let dP := retainedHermitePrefixColumn A I L N
  let z := A.z N L
  let dz := derivWithin (A.z N) I L
  let H := h*r
  let F := retainedHermiteTerminalMoment A H s gamma N
  have Hp : 0<H := mul_pos hp rp
  have d := (((pD.mul endData.radiusColumn).div_const 2).const_mul (s*H*gamma))
  have eq : HasDerivWithinAt F (s*H*gamma*(dP*z+P*dz)/2) I L := by
    have a : s*H*gamma*(dP*z+P*dz)/2=s*H*gamma*((dP*z+P*dz)/2) := by ring
    rw [a]
    exact d
  have z0 : 0≤z := (by positivity : 0≤3*δ/(4*r)).trans endData.radiusRoom.1
  have zr : H*z≤δ := by
    have a := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left rp.le h1) z0
    have b := (le_div_iff₀ rp).mp endData.radiusRoom.2
    linarith only [a,b]
  have step : |dP*z+P*dz|≤z*(|dP|+P*Kmesh*r) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg z0,abs_mul,abs_of_nonneg pp]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left endData.radiusRate pp)).trans_eq (by ring)
  refine ⟨eq,?_⟩
  rw [eq.derivWithin uid,abs_div,abs_mul,abs_mul,abs_mul,sabs,one_mul,abs_of_pos Hp,abs_of_pos (by norm_num : 0<(2:ℝ))]
  calc
    _≤H*|gamma| *(z*(|dP|+P*Kmesh*r))/2 := by gcongr
    _=|gamma| /2*(H*z)*(|dP|+P*Kmesh*r) := by ring
    _≤_ := by
      have a := mul_le_mul_of_nonneg_left zr (show 0≤|gamma| /2 by positivity)
      exact (mul_le_mul_of_nonneg_right a (by positivity)).trans_eq (by ring)

structure HermiteNormalizedCenterEstimate (A : RetainedHermiteMotion) (I : Set ℝ)
    (L r h s gamma q Claunch Mv Kmesh δ R Cjoint Cprod Cquad : ℝ) (N : ℕ)
    (cn v E : ℝ→ℝ) : Prop where
  column : HasDerivWithinAt cn (hermiteNormalizedCenterColumn A I L r h s gamma q N v E) I L
  correctionColumn :
    HasDerivWithinAt (fun l=>retainedHermitePrefix A N l*(v l-q))
      (retainedHermitePrefixColumn A I L N*(v L-q)+
        retainedHermitePrefix A N L*derivWithin v I L) I L
  centeredRate :
    let P := retainedHermitePrefix A N L
    let dP := retainedHermitePrefixColumn A I L N
    |derivWithin cn I L-(dP*(v L-q)+P*derivWithin v I L)|≤
      r*(Cjoint+Cprod*R+(h*r)*|gamma| *Cquad)+(P+|dP|)*Claunch*h
  rate :
    let P := retainedHermitePrefix A N L
    let dP := retainedHermitePrefixColumn A I L N
    |derivWithin cn I L|≤r*(Cjoint+Cprod*R+(h*r)*|gamma| *Cquad)+
      P*(Mv*(1+Kmesh*δ)+Claunch*h)+|dP| *(Mv+|q|+Claunch*h)
  terminalMoment :
    let H := h*r
    let P := retainedHermitePrefix A N L
    let dP := retainedHermitePrefixColumn A I L N
    HasDerivWithinAt (retainedHermiteTerminalMoment A H s gamma N)
      (s*H*gamma*(dP*A.z N L+P*derivWithin (A.z N) I L)/2) I L ∧
    |derivWithin (retainedHermiteTerminalMoment A H s gamma N) I L|≤
      |gamma| *δ/2*(|dP|+P*Kmesh*r)

set_option maxHeartbeats 2500000 in
/-- The full derivative estimate with the exact finite terminal
product, not just the absolute mass of R32's derivative forcing. -/
theorem hermite_normalized_center_estimate {A : RetainedHermiteMotion} {I : Set ℝ}
    {L r h s gamma q Claunch Mv Kmesh δ R Cjoint Cprod Cquad : ℝ} {N : ℕ}
    {cn v E : ℝ→ℝ}
    (rp : 0<r) (hp : 0<h) (h1 : h≤1) (uid : UniqueDiffWithinAt ℝ I L)
    (sabs : |s|=1) (δp : 0<δ) (Km0 : 0≤Kmesh)
    (pre : ∀ k≤N,0<retainedHermitePrefix A k L)
    (pD : HasDerivWithinAt (retainedHermitePrefix A N) (retainedHermitePrefixColumn A I L N) I L)
    (center : HermiteCenterReadback A I L (h*r) cn)
    (terminal : HermiteTerminalReadback A I L (h*r) r q Claunch h Mv Kmesh δ N v E)
    (green : RetainedHermiteGreenDerivative A I L (h*r) s gamma N)
    (mass : RetainedHermiteDerivativeMass A I L (h*r) r R Cjoint Cprod Cquad N) :
    HermiteNormalizedCenterEstimate A I L r h s gamma q Claunch Mv Kmesh δ R Cjoint Cprod Cquad N cn v E := by
  let P := fun k=>retainedHermitePrefix A k L
  let dP := retainedHermitePrefixColumn A I L
  let H := h*r
  let vD := derivWithin v I L
  let ED := derivWithin E I L
  let F := (dP N*E L+P N*ED)/(h^2*r^4)
  let Q := (∑ k∈range N,(dP k*A.rem k L+P k*derivWithin (A.rem k) I L))/H^2
  let G := s*H*gamma*derivWithin (retainedHermiteQuadrature A H N) I L
  let T := dP N*(v L-q)+P N*vD
  have Hp : 0<H := mul_pos hp rp
  have pp := (pre N le_rfl).le
  have cl0 : 0≤Claunch := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (terminal.launchValue.trans_eq (by ring : Claunch*h^3*r^4=Claunch*(h^3*r^4)))) (by positivity)
  have col := hermite_normalized_center_column rp hp uid center terminal green
  have te := pD.mul (terminal.correction.sub_const q)
  have launch : |F|≤(P N+|dP N|)*Claunch*h := by
    unfold F
    rw [abs_div,abs_of_nonneg (by positivity : 0≤h^2*r^4)]
    apply (div_le_iff₀ (by positivity : 0<h^2*r^4)).mpr
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg pp]
    exact (add_le_add (mul_le_mul_of_nonneg_left terminal.launchValue (abs_nonneg _))
      (mul_le_mul_of_nonneg_left terminal.launchRate pp)).trans_eq (by ring)
  have qbound : |Q|≤r*(Cjoint+Cprod*R) := by
    unfold Q
    rw [abs_div,abs_of_nonneg (sq_nonneg H)]
    apply (div_le_iff₀ (sq_pos_of_pos Hp)).mpr
    refine (abs_sum_le_sum_abs ..).trans ?_
    have su : (∑ k∈range N,|dP k*A.rem k L+P k*derivWithin (A.rem k) I L|)≤
        (∑ k∈range N,|dP k*A.rem k L|)+(∑ k∈range N,P k*|derivWithin (A.rem k) I L|) := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro k hk
      have e := abs_add_le (dP k*A.rem k L) (P k*derivWithin (A.rem k) I L)
      rw [show |P k*derivWithin (A.rem k) I L|=P k*|derivWithin (A.rem k) I L| by
        rw [abs_mul,abs_of_pos (pre k (mem_range.mp hk).le)]] at e
      exact e
    exact su.trans ((add_le_add mass.productMass mass.jointMass).trans_eq (by ring))
  have gbound : |G|≤H*|gamma| *Cquad*r := by
    unfold G
    rw [abs_mul,abs_mul,abs_mul,sabs,one_mul,abs_of_pos Hp]
    exact (mul_le_mul_of_nonneg_left mass.quadratureRate (by positivity)).trans_eq (by ring)
  have exactCol : derivWithin cn I L=T+F+Q-G := col.derivWithin uid
  have diff : derivWithin cn I L-T=F+Q-G := by linarith only [exactCol]
  have partialBd : |derivWithin cn I L-T|≤r*(Cjoint+Cprod*R+H*|gamma| *Cquad)+(P N+|dP N|)*Claunch*h := by
    rw [diff]
    exact ((abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add launch qbound)) gbound)).trans_eq (by ring)
  have term : |T|≤|dP N| *(Mv+|q|)+P N*(Mv*(1+Kmesh*δ)) := by
    unfold T
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg pp]
    exact add_le_add (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add terminal.correctionValue le_rfl)) (abs_nonneg _)) (mul_le_mul_of_nonneg_left terminal.correctionRate pp)
  have total := (abs_add_le (derivWithin cn I L-T) T).trans (add_le_add partialBd term)
  rw [sub_add_cancel] at total
  refine ⟨col,te,partialBd,total.trans_eq (by ring),?_⟩
  exact retained_hermite_terminal_moment_column rp hp h1 uid sabs δp Km0 pp pD terminal

/-- Threshold-independent derivative criterion in the original
detuning interval. The only terminal loss is a polynomial in 1/r
times the actual Gaussian shield. No assumption on h/r. -/
theorem hermite_normalized_center_shield_bound {A : RetainedHermiteMotion} {I : Set ℝ}
    {L r h s gamma q Claunch Mv Kmesh δ R Cjoint Cprod Cquad Cm G Qmax Rmax shield : ℝ}
    {N : ℕ} {cn v E : ℝ→ℝ}
    (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1) (δp : 0<δ)
    (Km0 : 0≤Kmesh) (Cm0 : 0≤Cm) (Cl0 : 0≤Claunch) (Mv0 : 0≤Mv)
    (Cp0 : 0≤Cprod) (Ca0 : 0≤Cquad)
    (gB : |gamma|≤G) (qB : |q|≤Qmax) (rB : R≤Rmax)
    (pre : 0≤retainedHermitePrefix A N L) (psh : retainedHermitePrefix A N L≤shield)
    (pdb : |retainedHermitePrefixColumn A I L N|≤
      16*Cm*r*retainedHermitePrefix A N L*(6+A.z N L)^4)
    (terminal : HermiteTerminalReadback A I L (h*r) r q Claunch h Mv Kmesh δ N v E)
    (est : HermiteNormalizedCenterEstimate A I L r h s gamma q Claunch Mv Kmesh δ R Cjoint Cprod Cquad N cn v E) :
    |derivWithin cn I L|≤(Cjoint+Cprod*Rmax+G*Cquad)*r+
      (Mv*(1+Kmesh*δ)+Claunch+16*Cm*(6+δ)^4*(Mv+Qmax+Claunch))*shield/r^3 ∧
    |derivWithin (retainedHermiteTerminalMoment A (h*r) s gamma N) I L|≤
      G*δ/2*(16*Cm*(6+δ)^4+Kmesh)*shield/r^3 := by
  let P := retainedHermitePrefix A N L
  let dP := retainedHermitePrefixColumn A I L N
  let z := A.z N L
  let H := h*r
  have H0 : 0≤H := (mul_pos hp rp).le
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have sh0 := pre.trans psh
  have G0 := (abs_nonneg _).trans gB
  have Q0 := (abs_nonneg _).trans qB
  have r3 : r^3≤1 := by simpa only [one_pow] using pow_le_pow_left₀ rp.le r1 3
  have Psh : P≤shield/r^3 := (le_div_iff₀ (pow_pos rp 3)).mpr
    (((mul_le_mul_of_nonneg_left r3 pre).trans_eq (mul_one _)).trans psh)
  have z0 : 0≤z := (by positivity : 0≤3*δ/(4*r)).trans terminal.radiusRoom.1
  have zs : 6+z≤(6+δ)/r := by
    apply (le_div_iff₀ rp).mpr
    have t := (le_div_iff₀ rp).mp terminal.radiusRoom.2
    linarith only [t,r1]
  have dpB : |dP|≤16*Cm*(6+δ)^4*shield/r^3 := by
    have a := pow_le_pow_left₀ (show 0≤6+z by positivity) zs 4
    have e := (pdb.trans (mul_le_mul_of_nonneg_left a (show 0≤16*Cm*r*P by positivity))).trans_eq
      (by field_simp [rp.ne'] : 16*Cm*r*P*((6+δ)/r)^4=16*Cm*(6+δ)^4*P/r^3)
    exact e.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left psh (by positivity)) (by positivity))
  have cB : Claunch*h≤Claunch := mul_le_of_le_one_right Cl0 h1
  have g : H*|gamma|≤G := (mul_le_of_le_one_left (abs_nonneg _) H1).trans gB
  have Cb : r*(Cjoint+Cprod*R+H*|gamma| *Cquad)≤(Cjoint+Cprod*Rmax+G*Cquad)*r := by
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left rB Cp0))
      (mul_le_mul_of_nonneg_right g Ca0)) rp.le).trans_eq (by ring)
  have t : P*(Mv*(1+Kmesh*δ)+Claunch*h)≤(shield/r^3)*(Mv*(1+Kmesh*δ)+Claunch) :=
    mul_le_mul Psh (add_le_add le_rfl cB) (by positivity) (by positivity)
  have u : |dP| *(Mv+|q|+Claunch*h)≤(16*Cm*(6+δ)^4*shield/r^3)*(Mv+Qmax+Claunch) :=
    mul_le_mul dpB (add_le_add (add_le_add le_rfl qB) cB) (by positivity) (by positivity)
  refine ⟨est.rate.trans ((add_le_add (add_le_add Cb t) u).trans_eq (by ring)),?_⟩
  have md : P*Kmesh*r≤(shield/r^3)*Kmesh := by
    calc
      _=Kmesh*r*P := by ring
      _≤Kmesh*1*P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r1 Km0) pre
      _=P*Kmesh := by ring
      _≤_ := mul_le_mul_of_nonneg_right Psh Km0
  have k : |dP|+P*Kmesh*r≤(16*Cm*(6+δ)^4+Kmesh)*shield/r^3 :=
    (add_le_add dpB md).trans_eq (by ring)
  exact est.terminalMoment.2.trans ((mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right gB δp.le) (by norm_num))
    k (by positivity) (by positivity)).trans_eq (by ring))

/-- The inherited R30 signed value bound and the new uniform derivative
bound use the *same* normalization. On the canonical root window,
the value is O(r²) plus the actual terminal shield. -/
theorem hermite_normalized_center_root_window {r h L CW Cval Cq Claunch Mv gamma q G Qmax δ shield c : ℝ}
    (rp : 0<r) (hp : 0<h) (h1 : h≤1) (_CW0 : 0≤CW) (window : |L|≤CW*r)
    (C0 : 0≤Cval) (Cq0 : 0≤Cq) (Cl0 : 0≤Claunch) (_Mv0 : 0≤Mv) (δ0 : 0≤δ) (sh0 : 0≤shield)
    (gB : |gamma|≤G) (qB : |q|≤Qmax)
    (value : |c|≤Cval*hermiteValueScale r h L+(h*r)*|gamma| *Cq*(r+h*r)+
      shield*(Mv+|q|+Claunch*h+|gamma| *δ/2)) :
    |c|≤(Cval*(2+CW)+2*G*Cq)*r^2+shield*(Mv+Qmax+Claunch+G*δ/2) := by
  let H := h*r
  have H0 : 0≤H := (mul_pos hp rp).le
  have Hr : H≤r := mul_le_of_le_one_left rp.le h1
  have Rb : hermiteValueScale r h L≤(2+CW)*r^2 := by
    unfold hermiteValueScale
    nlinarith only [mul_le_mul_of_nonneg_left window rp.le,pow_le_pow_left₀ H0 Hr 2]
  have G0 := (abs_nonneg _).trans gB
  have lead : H*|gamma| *Cq*(r+H)≤2*G*Cq*r^2 := by
    calc
      _≤r*G*Cq*(r+r) := by gcongr
      _=_ := by ring
  have t : shield*(Mv+|q|+Claunch*h+|gamma| *δ/2)≤shield*(Mv+Qmax+Claunch+G*δ/2) := by
    gcongr
    exact mul_le_of_le_one_right Cl0 h1
  exact value.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left Rb C0) lead) t).trans_eq (by ring))

def retainedHermiteBalancedQuadrature (A : RetainedHermiteMotion) (H : ℝ)
    (N : ℕ) (l : ℝ) : ℝ :=
  retainedHermiteQuadrature A H N l+retainedHermitePrefix A N l*A.z N l/2

/-- The endpoint of the R30 value telescope is also retained when
the whole quadrature is differentiated. Do not differentiate the
absolute value inequality for that telescope. -/
theorem retained_hermite_balanced_endpoint {A : RetainedHermiteMotion} {I : Set ℝ}
    {L r h s gamma q Claunch Mv Kmesh δ R Cjoint Cprod Cquad : ℝ} {N : ℕ}
    {cn v E : ℝ→ℝ}
    (rp : 0<r) (hp : 0<h) (uid : UniqueDiffWithinAt ℝ I L) (sabs : |s|=1)
    (pD : HasDerivWithinAt (retainedHermitePrefix A N) (retainedHermitePrefixColumn A I L N) I L)
    (aD : HasDerivWithinAt (retainedHermiteQuadrature A (h*r) N)
      (derivWithin (retainedHermiteQuadrature A (h*r) N) I L) I L)
    (terminal : HermiteTerminalReadback A I L (h*r) r q Claunch h Mv Kmesh δ N v E)
    (est : HermiteNormalizedCenterEstimate A I L r h s gamma q Claunch Mv Kmesh δ R Cjoint Cprod Cquad N cn v E)
    (mass : RetainedHermiteDerivativeMass A I L (h*r) r R Cjoint Cprod Cquad N) :
    let H := h*r
    let P := retainedHermitePrefix A N L
    let dP := retainedHermitePrefixColumn A I L N
    let F := retainedHermiteQuadrature A H N
    let M := retainedHermiteTerminalMoment A H s gamma N
    let B := retainedHermiteBalancedQuadrature A H N
    HasDerivWithinAt B (derivWithin F I L+(dP*A.z N L+P*derivWithin (A.z N) I L)/2) I L ∧
    -s*H*gamma*derivWithin F I L=derivWithin M I L-s*H*gamma*derivWithin B I L ∧
    |s*H*gamma*derivWithin B I L|≤H*|gamma| *Cquad*r+
      |gamma| *δ/2*(|dP|+P*Kmesh*r) := by
  let H := h*r
  let P := retainedHermitePrefix A N L
  let dP := retainedHermitePrefixColumn A I L N
  let F := retainedHermiteQuadrature A H N
  let M := retainedHermiteTerminalMoment A H s gamma N
  let B := retainedHermiteBalancedQuadrature A H N
  let dv := dP*A.z N L+P*derivWithin (A.z N) I L
  have bd : HasDerivWithinAt B (derivWithin F I L+dv/2) I L :=
    aD.add ((pD.mul terminal.radiusColumn).div_const 2)
  have md : derivWithin M I L=s*H*gamma*dv/2 := est.terminalMoment.1.derivWithin uid
  have eq : -s*H*gamma*derivWithin F I L=derivWithin M I L-s*H*gamma*derivWithin B I L := by
    rw [md,bd.derivWithin uid]
    ring
  refine ⟨bd,eq,?_⟩
  have id : s*H*gamma*derivWithin B I L=derivWithin M I L+s*H*gamma*derivWithin F I L := by
    linarith only [eq]
  have a : |s*H*gamma*derivWithin F I L|≤H*|gamma| *Cquad*r := by
    rw [abs_mul,abs_mul,abs_mul,sabs,one_mul,abs_of_pos (mul_pos hp rp)]
    exact (mul_le_mul_of_nonneg_left mass.quadratureRate (by have := mul_pos hp rp; positivity)).trans_eq (by ring)
  rw [id]
  exact ((abs_add_le ..).trans (add_le_add est.terminalMoment.2 a)).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

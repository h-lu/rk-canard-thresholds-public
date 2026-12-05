# Perturbation of a root selected by two graph readings

On each wing write one inward step in coordinates relative to a trial graph as $(x,v)\mapsto(g,Z)$. Along a real parameter curve with coordinate $\theta$, the selected graph satisfies
$$
 E_o(g(x,E_i(x,\theta),\theta),\theta)=Z(x,E_i(x,\theta),\theta).
$$
Subscripts $i,o$ indicate the input and output. All map partials hold their remaining independent arguments fixed. Read both wings at the same fixed final base. Use an attack coordinate $l$ relative to a trial attack and let $J=E_{+,n_+}-E_{-,n_-}$ there, with the same trial height on both wings. Assume local $C^1$ dependence for first derivatives and $C^2$ for second derivatives in the variables being used, and a simple zero $l(\theta)$ of $J$ with $-J_l\ge d_*>0$. A strict trial bracket and strict monotonicity on the capture interval suffice for existence and uniqueness.

**Fixed-section perturbation theorem.** On the true preimages of the target put
$$
 d_i=g_x+g_v E_{i,x}>0,\qquad m_i=Z_v-E_{o,x}g_v>0,\qquad
 P_{ij}=\prod_{i\le h<j}m_h .
$$
Empty products equal one. The following estimates use only inlet data, first graph derivatives along the wing and derivatives of single steps.

1. At fixed $l$, the terminal first column $E_{n,\theta}$ is $P_{0n}E_{0,\theta}+\sum_i P_{i+1,n}(Z_\theta-E_{o,x}g_\theta)_i$. Subtract the two columns and divide by $-J_l$ to obtain $l'$. For interval propagation let $W=(|E|,|E_x|,a|E_\theta|)^T$ with any fixed $a>0$. If the one-step inequalities give $W_o\le(A_i I+\ell_i N)W_i+\ell_i b_i$, with $\ell_i>0$, $A_i\ge\mu>0$ and $N$ a constant nonnegative strictly lower triangular $3\times3$ matrix, then
   $$
   W_n\le K_{0n}C(T_{0n})W_0+
        \sum_i\ell_i K_{i+1,n}C(T_{i+1,n})b_i,\qquad
   C(T)=I+(T/\mu)N+(T/\mu)^2N^2/2 .                         \tag{1}
   $$
   Here $T_{ij}=\sum_{i\le h<j}\ell_h$ and $K_{ij}\ge\prod_{i\le h<j}A_h$. The formula applies to every partial segment.
2. At the same root take the affine attack $l=l(0)+l'(0)\theta$, centering $\theta$ at the reading. All $\theta$ partials below include this tilt. Starting with $p_n=0$, compute
   $$
   p_i=(p_o-g_\theta-g_v E_{i,\theta})/d_i,\qquad
   w_i=E_{i,x}p_i+E_{i,\theta},\qquad v_i=(p_i,1,w_i)
   $$
   in the input order $(x,\theta,v)$. Define on each wing
   $$
   H=P_{0n}D^2E_0[(p_0,1)]^2+
     \sum_i P_{i+1,n}(D^2Z-E_{o,x}D^2g)_i[v_i]^2 .           \tag{2}
   $$
   Brackets with a superscript two mean evaluation twice on the indicated vector. Then $l''=(H_+-H_-)/(-J_l)$. The sum of absolute wing budgets divided by $d_*$ bounds $|l''|$. For the sign, upper estimates on the plus wing and lower estimates on the minus wing suffice to prove $l''<0$ whenever their difference is strictly negative. Only one directional inlet Hessian per wing enters (2).

**Proof.** Spatial differentiation gives $E_{o,x}d_i=Z_x+Z_v E_{i,x}$. Differentiation at fixed final base gives the first column in part 1 by iteration. For (1), factor $A_i$ from each step. The product of $I+(\ell_i/A_i)N$ terminates at $N^2$ and the sum over ordered pairs is at most $(T/\mu)^2/2$. Apply this to the inlet and to each source separately.

For (2), pull the direction $(0,1)$ at the target back through the true extended bottom $(g(x,E_i,\theta),\theta)$. Its preimage is $(p_i,1)$. Differentiate the graph identity twice on this direction and subtract $E_{o,x}$ times the second bottom derivative. The result is the incoming directional Hessian times $m_i$ plus the displayed one-step source. Iteration gives (2). The second derivative of the actual zero equation differs from its affine-tangent second derivative by $J_l l''$. This proves the formula.

**Value at an open step endpoint.** For a common trial at two test attacks, the exact vertical secant gives $E_o=\widehat m_i E_i+j\ell_i R_i$ with $j=\pm1$ and $\widehat m_i>0$. Use its own products $\widehat P$ and $I=(\sum_i\ell_i/\widehat P_{0,i+1})^{-1}$. Then $jI E_n/\widehat P_{0n}$ is a convex average of the signed unit residuals $R_i$ plus $jI E_0$. At a central trial attack $l_*$ let $|R_i|\le b\,k^2$ and $\partial_l R_i\le-\gamma<0$ up to the tests $l_*\pm sk^2$, throughout their possible preimages. If $I|E_0|\le m\,k^2$ at both tests and $\gamma s>b+m$, the wings have opposite signs at each test and reverse them between tests. Thus the actual root obeys $|l-l_*|<sk^2$. The two wings and the two tests may have different preimages and weights.

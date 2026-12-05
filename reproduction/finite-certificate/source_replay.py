"""Check the physical field, inlet and endpoint bounds used by the fixed-section transfer."""
from arithmetic import initialize
initialize()
import subprocess
import sys
from pathlib import Path
from unittest.mock import patch

from sympy import Function, Matrix, Rational, cancel, diff, expand, eye, log, symbols

import graph_transfer as transfer


import corridor
import moment_bounds
import oblique


def equations():
    r, X, Y, L = symbols("r X Y L")
    u, B, b, m = map(Rational, (".4", ".6", ".2", ".9"))
    G, s0 = Rational(".45"), Rational(2, 3)
    eta = 8*r**2/9
    U = u-B*r*X
    a = Rational(27, 20)+eta*G**2/(s0*u)*L
    V = B**2*(1-r**2*Y)/a
    f, p = (1-U)*(b+U), U/(b+U)
    gain = 1-r*X/(2*(1-r*X))
    assert cancel(f-(B**2-(U-u)**2)) == 0
    assert cancel(-p*(f-a*V)/(B*u*r**2)-gain*(X**2-Y)) == 0
    assert cancel(-a*eta*(a*p-m)*V/(B**2*u*r**3)
                  -(X/(1-r*X)-r*L*gain)*(1-r**2*Y)) == 0
    att, rep = symbols("Y_att Y_rep")
    assert cancel(V.subs(Y, rep)-V.subs(Y, att)-B**2*r**2/a*(att-rep)) == 0
    x, h, t = symbols("x h t")
    row, weights, rates = (Matrix(symbols(s)) for s in ("a:3", "b:3", "v:3"))
    assert expand(x+h*weights.dot(rates)-h*(weights-row).dot(rates)
                  -(x+h*row.dot(rates))) == 0

    # Differentiate along a true preimage of a straight target ray.
    gx, gv, zx, zv, slope = symbols("gx gv zx zv slope")
    p1, p2, w1, w2, gs, zs, g2, z2 = symbols("p1 p2 w1 w2 gs zs g2 z2")
    bottom = (gx*p1+gv*w1+gs)*t+((gx+gv*slope)*p2+gv*w2+g2)*t**2/2
    height = (zx*p1+zv*w1+zs)*t+((zx+zv*slope)*p2+zv*w2+z2)*t**2/2
    acceleration = -(gv*w2+g2)/(gx+gv*slope)
    out_slope = (zx+zv*slope)/(gx+gv*slope)
    assert cancel(diff(bottom, t, 2).subs(p2, acceleration)) == 0
    assert cancel(diff(height, t, 2).subs(p2, acceleration)
                  -((zv-out_slope*gv)*w2+z2-out_slope*g2)) == 0
    inlet_param = symbols("inlet_param")
    p_fixed = -(gs+gv*inlet_param)/(gx+gv*slope)
    assert cancel(diff(height, t).subs(t, 0).subs(w1, slope*p1+inlet_param).subs(p1, p_fixed)
                  -((zv-out_slope*gv)*inlet_param+zs-out_slope*gs)) == 0
    z = symbols("z", positive=True)
    err = Function("V")(t)
    assert expand(z**4*diff(err.subs(t, log(z))/z**2, z, 2)
                  -(diff(err, t, 2)-5*diff(err, t)+6*err).subs(t, log(z))) == 0

    n10, n20, n21, h1, h2, h3 = symbols("n10 n20 n21 h1 h2 h3")
    N = Matrix([[0, 0, 0], [n10, 0, 0], [n20, n21, 0]])
    product = (eye(3)+h1*N)*(eye(3)+h2*N)*(eye(3)+h3*N)
    assert (product-eye(3)-(h1+h2+h3)*N-(h1*h2+h1*h3+h2*h3)*N**2).expand().is_zero_matrix
    oblique.tableau()
    print("Original field, inverse stages, fixed-target jets and rational moment identities pass.")


def replay():
    equations()
    # Run the physical flow and both endpoint estimates in a fresh interpreter.
    subprocess.run([sys.executable, "-B", "-W", "error", "flow_bounds.py"],
                   cwd=Path(__file__).resolve().parent, check=True)
    source = moment_bounds.old.old
    assert source.v.rmin == transfer.rmin and source.v.rmax == transfer.rmax
    assert source.u == transfer.u and source.ylo == transfer.q("1/2")
    assert source.yhi == transfer.q("1.0201")
    assert source.v.d == transfer.q("1e-52")
    source.incidence.zero_end()
    # The outer real capture, order-44 coefficients, flow correction, and
    # true inlet regularity still run from source. Replace only the graph
    # propagation proofs. Both call sites must actually be visited.
    with patch.object(moment_bounds.contact.second, "verify", side_effect=transfer.derivative_readings) as jets, \
         patch.object(source.v, "weight_bounds", side_effect=transfer.signed_readings) as signed:
        moment_bounds.verify()
        jets.assert_called_once_with()
        signed.assert_called_once_with()
    corridor.graphs()
    corridor.slow_scan()
    corridor.sharpness()
    oblique.fixed_trace_strip()
    print("Full physical envelope, both transversal folds and the included slow face pass.")


if __name__ == "__main__":
    replay()

"""Use interval weights, row sums and inverse rows in the physical capture."""
from arithmetic import initialize
initialize()
from unittest.mock import patch

from family import (neighborhood, radius, chain_width, inner_radius, center,
                    weights0, delta0, Q, arb, ctx)

import stages
import entrance

physical_radius = Q(1,2**50)


def original_capture():
    A,w = neighborhood(physical_radius)
    assert radius < physical_radius and min(w) > 0

    def physical_table(j):
        rows = A if j == 1 else [[b-a for b,a in zip(w,row)] for row in A]
        assert max(sum(abs(a) for a in row) for row in rows) < arb("1.001")
        return rows,[sum(row) for row in rows]

    # These are in-process inputs to the unchanged enclosure routines.
    stages.matrix_data.cache_clear()
    with patch.multiple(stages, table=physical_table, weights=w), patch.object(entrance,"weights",w):
        entrance.margins()
        entrance.flow_circle()
        entrance.stability()
        entrance.active_switch()
        entrance.inward()
    stages.matrix_data.cache_clear()


def moments(A,w):
    nodes = [sum(row) for row in A]
    return (sum(b*c*c for b,c in zip(w,nodes))/2-Q(1,6),
            sum(b*sum(a*c for a,c in zip(row,nodes)) for b,row in zip(w,A))-Q(1,6))


def right_trace():
    nodes0 = [sum(row) for row in center]
    assert sum(weights0) == 1 and sum(w*c for w,c in zip(weights0,nodes0)) == Q(1,2)
    assert moments(center,weights0) == (Q(1,48),delta0)
    alpha,_ = moments(*neighborhood())
    assert 0 < 48*alpha < 2 and delta0+chain_width < delta0/2
    eta_lo,eta_hi = Q(1,2**20),Q(10201,10000*2**19)
    assert 2**129*(-arb(".131")/eta_hi).exp() < abs(delta0)*eta_lo**2/128
    # Ten free raw coordinates: w1,w3 and all entries except A22.
    # w2=1-w1-w3; the order equation solves for c2, then for A22.
    row = Q(1001,1000)
    assert max(sum(map(abs,r)) for r in center)+3*radius < row
    assert inner_radius < radius and (3*row+3+3*row)*inner_radius < chain_width
    free = inner_radius/8
    assert Q(1,2)-2*free > Q(49,100) and Q(1,2)+2*free < Q(51,100)
    assert (1+3*Q(51,100))/Q(49,100)+2 < 8
    print("Order-two chart contains a 10-dimensional open cube.")
    print("Exact physical right trace < -|delta0| eta^2/128, including incoming histories.")


if __name__ == "__main__":
    right_trace()
    original_capture()

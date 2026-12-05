"""Numerical environment shared by every interval verifier."""
from flint import ctx

PRECISION_BITS = 256


def initialize():
    if not __debug__:
        raise RuntimeError("Run the verifier with Python assertions enabled.")
    ctx.prec = PRECISION_BITS

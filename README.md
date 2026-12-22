# Runge–Kutta canard thresholds: two Lean developments

The frozen [62-page preprint](https://doi.org/10.5281/zenodo.25145301) has two
separately checked results. [Theorem A](rkA/Challenge.lean) gives the small-step
shift law, and [Theorem B](rkB/Challenge.lean) classifies the positive-step
coincidences for the specified three-stage family. Neither is asserted for
schemes or parameter values beyond its stated hypotheses.
Original source and per-theorem correspondence are documented on the
[pinned public release](https://github.com/h-lu/rk-canard-thresholds-public/tree/f706cbccbaf782cfd9e171f20b0508735323c923).
Apache-2.0 applies to the first-party Lean source, not the paper or third-party
components. The existing PaperLib licence remains in rkA/PaperLib/LICENSE.

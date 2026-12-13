"""Rebuild the two figures in scratch space and compare their data and renderings."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
STEM = "common_completion_threshold_validation"


def rendered(pdf):
    pixels = subprocess.check_output(["pdftoppm", "-singlefile", "-scale-to", "1100", str(pdf)])
    if not pixels.startswith(b"P6"):
        raise ValueError(f"Missing RGB raster for {pdf.name}")
    return pixels


def check(scratch):
    env = dict(os.environ, MPLCONFIGDIR=str(scratch / "mpl"), PYTHONDONTWRITEBYTECODE="1")
    for filename in ("make_invariant_graph_threshold_validation.py",
                     "make_common_completion_threshold_validation.py", "make_fold_response_geometry.py"):
        shutil.copyfile(HERE / filename, scratch / filename)
    for driver in ("make_fold_response_geometry.py", "make_common_completion_threshold_validation.py"):
        args = [sys.executable, driver]
        if driver == "make_common_completion_threshold_validation.py":
            # Avoid the local socket required by the Python 3.14 fork server.
            args = [sys.executable, "-c",
                    "import multiprocessing as mp; mp.set_start_method('spawn'); "
                    "from make_common_completion_threshold_validation import main; "
                    "main(['--workers', '4'])"]
        subprocess.run(args, cwd=scratch, env=env, check=True)
    for suffix in ("_data.csv", "_diagnostics.csv"):
        name = STEM + suffix
        current = (scratch / name).read_bytes()
        if current != (HERE / name).read_bytes():
            raise ValueError(f"Numerical data differ: {name}")
        print(f"{name}: {len(current.splitlines()) - 1} identical rows")
    archive = STEM + "_representative_graphs.npz"
    with np.load(HERE / archive) as stored, np.load(scratch / archive) as computed:
        if set(stored.files) != set(computed.files):
            raise ValueError("Representative graph keys differ")
        for key in stored.files:
            np.testing.assert_array_equal(computed[key], stored[key], strict=True)
        print(f"{archive}: {len(stored.files)} identical arrays")
    metadata = []
    for directory in (HERE, scratch):
        record = json.loads((directory / (STEM + "_metadata.json")).read_text())
        pdf_hash = record["provenance"].pop("figure_pdf_sha256")
        if pdf_hash != sha256((directory / (STEM + ".pdf")).read_bytes()).hexdigest():
            raise ValueError("Figure digest in the metadata does not match its PDF")
        metadata.append(record)
    if metadata[0] != metadata[1]:
        raise ValueError("Production metadata differ beyond the figure file digest")
    for name in ("fold_response_geometry.pdf", STEM + ".pdf"):
        if rendered(scratch / name) != rendered(HERE / name):
            raise ValueError(f"Figure pixels differ: {name}")
        print(f"{name}: identical rendering at 1100 pixels")


if __name__ == "__main__":
    with TemporaryDirectory(prefix=".figure-check-", dir=HERE) as folder:
        check(Path(folder))

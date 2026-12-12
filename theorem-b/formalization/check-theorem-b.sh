#!/usr/bin/env bash
# Use only the external libraries in the pinned checkout. Rebuild all local
# dependencies and replay each module with leanchecker from a clean directory.
set -euo pipefail
cd "$(dirname "$0")"
project=$(pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/rk-finite.XXXXXXXX")
tmp=$(cd "$tmp" && pwd -P)
printf 'Verification directory %s\n' "$tmp"
mkdir -p "$tmp/src" "$tmp/objects" "$tmp/replay"
sha256sum --check <<'HASHES'
03854749dc33a1ed015db65a9f02e80b4fe247385541c7d60211778f91fb9f99  RKPilot/StatementB.lean
0f1d6d9b2b90d1fd1abe426b15d7e5ec35122a3062b94c8f28ad16da9b966ac9  RKPilot/StatementA.lean
2724941a642d812634e19d14e1f31cd39747fc0c2fc8a848e919764071a7461f  RKPilot/Physical.lean
cc87843ba02a23b3a6280bc2a904a6b411ba27481fc0516643dcb5a054da921f  RKPilot/Scalar.lean
25142a4b3a4f3da861c1a5c9dfe48e13158002d24e92da6477821cf25fa7c273  RKPilot/Cell.lean
c17fbc344b65f65a518778d552ff7f7fa8022beafdbb609cbf541b2007c473fe  RKPilot/Enclosure.lean
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
77a5483e4c60ca97c503366f27bed69244d2dd685f8c472e98f10347055ad2a1  lake-manifest.json
bdaeb33bd5a9510b024ee388514948811250798f802987f1757579df48dfbd0e  lakefile.toml
HASHES
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
[[ $(lean --githash) == 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 ]]
lean --version
python3 - "$tmp" "${RK_PILOT:-$project}" <<'PYTHON'
from pathlib import Path
import hashlib, json, re, subprocess, sys

work, pilot = map(Path, sys.argv[1:])
pkgs = pilot/'.lake/packages'
lib = []
for pkg in json.loads(Path('lake-manifest.json').read_text())['packages']:
    path = pkgs/pkg['name']
    actual = subprocess.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True).strip()
    if actual != pkg['rev']:
        sys.exit(f"{path} must be at {pkg['rev']}, found {actual}")
    subprocess.run(['git', '-C', path, 'diff', '--quiet', 'HEAD', '--'], check=True)
    build = path/'.lake/build/lib/lean'
    if build.is_dir():
        lib.append(str(build.resolve()))
(work/'external').write_text(':'.join(lib)+'\n')

done, visiting = {}, set()
def copy_module(name):
    if name in done:
        return
    if name in visiting:
        sys.exit(f"Cyclic import at {name}")
    visiting.add(name)
    path = Path(*name.split('.')).with_suffix('.lean')
    raw = path.read_bytes()
    for dep in re.findall(r'^(?:public )?import (RKPilot\.[\w.]+)', raw.decode(), re.M):
        copy_module(dep)
    out = work/'src'/path
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(raw)
    done[name] = f"{hashlib.sha256(raw).hexdigest()}  {path}\n"
    visiting.remove(name)

copy_module('FiniteReadback')
for path in sorted(Path('RKPilot/Finite').rglob('*.lean')):
    if '.'.join(path.with_suffix('').parts) not in done:
        sys.exit(f"Module outside readback closure: {path}")
if "RKPilot.TheoremB" not in done:
    sys.exit("The ordinary readback does not reach Theorem B")
(work/'modules').write_text(''.join(x+'\n' for x in done))
(work/'sources.sha256').write_text(''.join(done.values()))
# Only the audit needs access to private helper declarations.
mods = list(done)
audit = """open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := #[MODULES]
  let some (.thmInfo th) := env.find? `RKPilot.Physical.theoremB
    | throwError "missing public theorem"
  unless th.type == mkConst `RKPilot.Physical.Statement do
    throwError "the conclusion must be the original Statement without binders"
  let mut total := 0
  for mod in mods do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[i.toNat]!.constNames
    total := total + names.size
    for n in names do
      let some ci := env.find? n | throwError "missing declaration {n}"
      if let .axiomInfo _ := ci then throwError "new axiom {n}"
      for ax in ← collectAxioms n do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {n}"
  logInfo m!"Checked {total} declarations from {mods.size} local modules"
"""
(work/'src/Audit.lean').write_text('module\nimport Lean.Util.CollectAxioms\n' +
    ''.join(f"import all {m}\n" for m in mods) +
    audit.replace("MODULES", ", ".join(chr(96)+m for m in mods)))
print(f"Prepared {len(done)} modules, including the ordinary readback", flush=True)
PYTHON
export LEAN_PATH="$tmp/objects:$(cat "$tmp/external")"
cd "$tmp/src"
opts=(-j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
for module in LeanCert.Core.Interval LeanCert.Core.IntervalRat.Basic; do
  log="$tmp/replay/$module"
  leanchecker --verbose "$module" >"$log" 2>&1 || { tail -n 30 "$log"; exit 1; }
  grep -Fxq "replaying $module" "$log"
  printf 'PASS kernel replay %s\n' "$module"
done
while read -r module; do
  path="${module//.//}"
  obj="$tmp/objects/$path.olean"
  mkdir -p "$(dirname "$obj")"
  test ! -e "$obj"
  lean "${opts[@]}" -o "$obj" "$path.lean"
  test -s "$obj"
  log="$tmp/replay/$module"
  leanchecker --verbose "$module" >"$log" 2>&1 || { tail -n 30 "$log"; exit 1; }
  grep -Fxq "replaying $module" "$log"
  printf 'PASS strict compile and replay %s\n' "$module"
done < "$tmp/modules"
lean "${opts[@]}" Audit.lean | tee "$tmp/axioms.log"
grep -Eq 'Checked [0-9]+ declarations from [0-9]+ local modules' "$tmp/axioms.log"
sha256sum --check --quiet "$tmp/sources.sha256"
cd "$project"
sha256sum --check --quiet "$tmp/sources.sha256"
printf 'PASS readback and axiom audit in %s\n' "$tmp"

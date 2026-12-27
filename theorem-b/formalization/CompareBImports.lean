module

import Lean

/-! Compare each layer of a pinned interval dependency with its fresh build.
The two sets of compacted regions can have different on-disk layouts. -/

open Lean

private def parts (file : System.FilePath) : IO (Array ModuleData) := do
  let paths := #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  return (← readModuleDataParts paths).map Prod.fst

public def main (args : List String) : IO Unit := do
  let [reference, rebuilt] := args | throw <| IO.userError "expected two object directories"
  for path in ["LeanCert/Core/Interval.olean", "LeanCert/Core/IntervalRat/Basic.olean"] do
    let old ← parts (System.FilePath.mk reference / path)
    let new ← parts (System.FilePath.mk rebuilt / path)
    unless old.size == 3 && new.size == 3 do
      throw <| IO.userError s!"missing layer of {path}"
    for a in old, b in new do
      unless a.isModule == b.isModule && a.imports == b.imports do
        throw <| IO.userError s!"different imports in {path}"
      unless a.constNames == b.constNames && a.constants.size == b.constants.size do
        throw <| IO.userError s!"different names in {path}"
      for c in a.constants, d in b.constants do
        unless c == d do throw <| IO.userError s!"different ConstantInfo for {c.name}"
    IO.println s!"PASS {path} imports and declarations across 3 layers ({new.back!.constants.size} declarations in final layer)"

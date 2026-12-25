import Lean
import Lean.Replay

/- An additional kernel pass on the project constants reconstructed
   from fresh oleans. The target initially contains external imports only. -/
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [file] := args | throw (IO.userError "Expected the module list path.")
  let names := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty) |>.map String.toName
  let mods := names.toArray
  unless mods.size == 697 do throw (IO.userError "Module count")
  let loaded ← importModules (mods.map (fun m => {module := m})) {}
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut deps : Array Import := #[]
  let mut found := 0
  let mut thms := 0
  let mut copies := 0
  let mut helpers : Array Name := #[]
  for mod in loaded.header.moduleNames, md in loaded.header.moduleData do
    if mods.contains mod then
      found := found + 1
      for dep in md.imports do
        if !mods.contains dep.module && !deps.any (fun m => m.module == dep.module) then
          deps := deps.push {module := dep.module}
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          unless ci.name.toString.endsWith "._unsafe_rec" do throw (IO.userError s!"unsafe {ci.name}")
          helpers := helpers.push ci.name
          continue
        if let .axiomInfo _ := ci then throw (IO.userError s!"axiom {ci.name}")
        if let .thmInfo _ := ci then thms := thms + 1
        if let some prior := items[ci.name]? then
          unless prior.type == ci.type && prior.value? == ci.value? && prior.levelParams == ci.levelParams do
            throw (IO.userError s!"incompatible copies of {ci.name}")
          copies := copies + 1
        items := items.insert ci.name ci
  unless found == mods.size do throw (IO.userError "Missing modules")
  IO.println s!"Excluded automatically generated nonlogical recursion helpers: {helpers}"
  let base ← importModules deps {}
  for mod in mods do
    if base.header.moduleNames.contains mod then throw (IO.userError s!"Local module already loaded {mod}")
  for (n,ci) in items.toList do
    if let some prev := base.find? n then
      unless prev.type == ci.type && prev.value? == ci.value? && prev.levelParams == ci.levelParams do
        throw (IO.userError s!"incompatible external copy {n}")
      IO.println s!"Identical external declaration already present: {n}"
      items := items.erase n
  IO.println s!"{found} project modules. External root imports: {deps.size}. No project modules in target."
  IO.println s!"Rechecking {items.size} unique constants. {thms} theorem entries before merging {copies} repeated declarations with matching type, value and level parameters."
  (← IO.getStdout).flush
  -- Preserve the original boundaries between private declarations that
  -- share a local spelling. Carry the entire checked kernel state forward.
  let mut checked := base
  let mut doneCount := 0
  let mut seen := 0
  for mod in loaded.header.moduleNames, md in loaded.header.moduleData do
    if mods.contains mod then
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for ci in md.constants do
        if items.contains ci.name && !(checked.toKernelEnv.find? ci.name).isSome then
          batch := batch.insert ci.name ci
      checked ← Environment.replay batch (Environment.ofKernelEnv checked.toKernelEnv)
      for (n,_) in batch.toList do
        unless (checked.toKernelEnv.find? n).isSome do throw (IO.userError s!"Missing {n} in {mod}")
      doneCount := doneCount + batch.size
      seen := seen + 1
      if seen % 25 == 0 then
        IO.println s!"{seen} modules, {doneCount} declarations replayed"
        (← IO.getStdout).flush
  unless doneCount == items.size do throw (IO.userError "incomplete replay")
  for (n,_) in items.toList do
    unless (checked.toKernelEnv.find? n).isSome do throw (IO.userError s!"Missing replay result {n}")
  for nm in [
      "Attack91.unrestricted91",
      "Attack90.unrestricted907",
      "Seven.unrestrictedTight",
      "Seven.tensorMaximumTight",
      "Seven.tracesTight",
      "Dual89.global_result",
      "Orbit89.orbit_iff",
      "Better.stability150",
      "Single.tensor_rigid",
      "Audit.tensor_bounds",
      "FT.tangent_dim",
      "FT.one_test",
      "FT.tensor_test",
      "FT.bordered",
      "FT.rejectD",
      "FT.ledger_psd",
      "FT.coefficients_iff",
      "FT.tensor_near",
      "FT.target_iff",
      "FT.Curve.sharp"] do
    unless (checked.toKernelEnv.find? nm.toName).isSome do throw (IO.userError s!"Missing {nm}")
    IO.println s!"Accepted {nm}"
  IO.println "Kernel replay complete. All logical declarations checked."

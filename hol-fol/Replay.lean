/-
Kernel replay of all modules of a package in one process.

  lake env lean --run Replay.lean LOG PREFIX ROOT...

For example, after the build of this package:

  lake env lean --run Replay.lean .lake/replay.log HolFol HolFol

The modules below the roots whose names start with PREFIX are sorted by their imports. The other
modules which they import are loaded once, and they are not checked. Then the constants of each
module are added to this environment by `Lean.Kernel.Environment.replay`, the function that Lean's
tool `leanchecker` uses: the kernel checks every declaration, and constructors and recursors are
compared with those which the kernel generates. In contrast to `leanchecker`, which loads the
imports of every module again, a module is checked on top of the constants that were checked before.

A constant that is present already (a lemma which Lean derived twice, in two modules) is accepted if
it is equal. Unsafe and partial constants, which no proof can use, are counted and not checked. LOG
gets one line for each module. The exit code is 0 if all constants were accepted.
-/
import Lean

open Lean

structure Data where
  imports : Array Import
  names : Array Name
  constants : Array ConstantInfo

/-- The imports and the constants of a module, from the part of its compiled file with the most
data. -/
unsafe def readData (module : Name) : IO Data := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (last, _) := parts[parts.size - 1]
  return ⟨mod.imports, last.constNames, last.constants⟩

structure Graph where
  data : Std.HashMap Name Data := {}
  order : Array Name := #[]
  external : Array Import := #[]

/-- Visit a module after the modules of the package which it imports. -/
unsafe def visit (pre : Name) (m : Name) : StateT Graph IO Unit := do
  if (← get).data.contains m then return
  let d ← readData m
  modify fun g => { g with data := g.data.insert m d }
  for i in d.imports do
    if pre.isPrefixOf i.module then visit pre i.module
    else unless (← get).external.contains i do
      modify fun g => { g with external := g.external.push i }
  modify fun g => { g with order := g.order.push m }

unsafe def main (args : List String) : IO UInt32 := do
  let log :: pre :: roots := args | throw <| IO.userError "LOG PREFIX ROOT..."
  initSearchPath (← findSysroot)
  let out ← IO.FS.Handle.mk log .write
  let say (s : String) : IO Unit := do
    out.putStrLn s; out.flush
  let start ← IO.monoMsNow
  let (_, g) ← (roots.forM fun r => visit pre.toName r.toName : StateT Graph IO Unit).run {}
  let (_, s) ← importModulesCore g.external |>.run
  let env ← finalizeImport s g.external {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    if pre.toName.isPrefixOf m then throw <| IO.userError s!"{m} belongs to the imported part"
  say s!"{g.order.size} modules to check on top of {env.header.moduleNames.size} imported modules, \
    loaded in {((← IO.monoMsNow) - start) / 1000} s"
  let mut kernel := env.toKernelEnv
  let mut bad := 0
  let mut all := 0
  let mut twice := 0
  let mut skipped := 0
  for m in g.order do
    let t ← IO.monoMsNow
    let some d := g.data[m]? | unreachable!
    let mut new : Std.HashMap Name ConstantInfo := {}
    for n in d.names, c in d.constants do
      if let some c' := kernel.find? n then
        if c == c' then
          twice := twice + 1
          continue
      if c.isUnsafe || c.isPartial then skipped := skipped + 1
      new := new.insert n c
    try
      kernel ← kernel.replay new
      all := all + new.size
      say s!"{m} ok: {new.size} constants in {(← IO.monoMsNow) - t} ms"
    catch e =>
      bad := bad + 1
      say s!"{m} FAILED: {e}"
  say s!"result: {g.order.size - bad} modules accepted, {bad} not accepted; {all} constants, \
    {skipped} of them unsafe or partial and not checked; {twice} equal to a constant of an earlier \
    module; {((← IO.monoMsNow) - start) / 1000} s"
  return if bad == 0 then 0 else 1

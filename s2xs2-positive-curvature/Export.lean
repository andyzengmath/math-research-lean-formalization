import LeanExport.Basic

/-!
# Export the declarations checked by the import audits

The growing list of names exceeds the Windows command-line limit. Read
them from the audit files and use the same exporter as `leanexport`.
-/

open Lean

def main (args : List String) : IO Unit := do
  let dest :: files@(_ :: _) := args
    | throw <| IO.userError "Expected an output path followed by the audit files."
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Hopf}] {}
  let mut names := #[]
  for file in files do
    let count := names.size
    for line in ← IO.FS.lines file do
      if let some label := line.trimAscii.toString.dropPrefix? "#print axioms " then
        let some name := Syntax.decodeNameLit ("`" ++ label.trimAscii.toString)
          | throw <| IO.userError s!"Cannot read a declaration name in {file}."
        unless env.contains name do
          throw <| IO.userError s!"Missing declaration {name}."
        if names.contains name then
          throw <| IO.userError s!"Duplicate declaration {name}."
        names := names.push name
    if names.size == count then
      throw <| IO.userError s!"No declarations selected from {file}."
  IO.FS.withFile dest .writeNew fun h ↦ do
    IO.withStdout (IO.FS.Stream.ofHandle h) (LeanExport.dumpEnv env (some names.toList))
    h.flush
  IO.println s!"Exported {names.size} declarations and their dependencies."

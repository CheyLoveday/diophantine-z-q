import Lean

/-!
Port check for one named vendored file (TorsionDensity vendor): imports exactly the file's own import list, then, for
each `attribute [...]` line of the file, lists the names that do not exist in that environment (such an attribute entry
refers to a constant outside the target closure, so dropping it changes nothing). Usage:
`lake env lean --run AttrCheck.lean <file>`.
-/

open Lean

def attrNames (line : String) : Option (List String) :=
  if line.startsWith "attribute [" then
    match line.splitOn "] " with
    | _ :: rest =>
      let body := "] ".intercalate rest
      let body := (body.splitOn " -- ").head!
      some ((body.splitOn " ").filter (· ≠ ""))
    | [] => none
  else none

def main (args : List String) : IO Unit := do
  let path := args.head!
  let src ← IO.FS.readFile path
  let (header, _, msgs) ← Lean.Parser.parseHeader (Parser.mkInputContext src path)
  if msgs.hasErrors then
    throw <| IO.userError "header parse failed"
  let imports := Lean.Elab.headerToImports header
  initSearchPath (← findSysroot)
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := false)
  let lines := src.splitOn "\n"
  let mut total := 0
  let mut missingTotal := 0
  let mut k := 0
  for line in lines do
    k := k + 1
    match attrNames line with
    | none => pure ()
    | some (ns : List String) =>
      let missing := ns.filter fun (s : String) => !env.contains s.toName
      total := total + ns.length
      missingTotal := missingTotal + missing.length
      if !missing.isEmpty then
        IO.println s!"line {k}: {missing.length} of {ns.length} names absent: {" ".intercalate missing}"
  IO.println s!"{path}: {total} attribute names, {missingTotal} absent"

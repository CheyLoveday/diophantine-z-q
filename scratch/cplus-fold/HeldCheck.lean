import ZInQKernel.OneProof.Main

/-! cplus-fold held-material check: compares, in the loaded environment, the closure (types and values,
transitively) of the new pole-completeness theorem `poleCompleteness_of_rows_casselsIV_cplus` with that of the
theorem it replaces in `frozenTarget`, `poleCompleteness_of_rows_casselsIV_es24`, and reports, by module name
only, which constants that the fold adds come from modules whose names match the held-material patterns. No file
is read and no body is printed. -/

open Lean Elab Command

def heldPats : List String := ["CloudB3RC53.Prints", "CST", "Kolyvagin", "Transgression", "PrintsArith",
  "KatoBridge", "HeckePin", "W07", "ResidueTrace", "coreStringLength", "PicZero", "Pic0", "WeilDivisor",
  "NaiveHeight"]

def closureOf (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  seen := seen.insert root
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    match env.find? c with
    | some ci =>
      let used := (ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
      for u in used ++ ci.type.getUsedConstants do
        if !seen.contains u then
          seen := seen.insert u
          stack := stack.push u
    | none => pure ()
  return seen

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => toString env.header.moduleNames[i.toNat]!
  | none => "?"

run_cmd liftTermElabM do
  let env ← getEnv
  let a := closureOf env `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus
  let b := closureOf env `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_es24
  let added := a.toList.filter (fun n => !b.contains n)
  let dropped := b.toList.filter (fun n => !a.contains n)
  logInfo m!"closure of the new theorem: {a.size}; of the replaced theorem: {b.size}; added: {added.length}; dropped: {dropped.length}"
  let mut mods : Std.HashSet String := {}
  let mut heldHits : Nat := 0
  for n in added do
    let m := modOf env n
    if heldPats.any (fun p => (m.splitOn p).length > 1) then
      heldHits := heldHits + 1
      mods := mods.insert m
  logInfo m!"added constants from held-pattern modules: {heldHits}; modules: {mods.toList}"
  let mut droppedMods : Std.HashSet String := {}
  for n in dropped do
    droppedMods := droppedMods.insert (modOf env n)
  logInfo m!"modules of the dropped constants: {droppedMods.size}"

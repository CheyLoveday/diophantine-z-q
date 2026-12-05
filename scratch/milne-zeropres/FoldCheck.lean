import ZInQKernel.OneProof.Main
import ZInQKernel.OneProof.Discharges

/-!
# After-fold check for the zero-preserving fold (run after the fold, with `base-walk.txt` from the base)

1. Axioms of the new top `HDec.HSyn.sixContactMin_of_open115`, of the conversion
   `HDec.HSyn.openResearchLeaves92_of_OpenResearchLeaves93` and of the proof
   `Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof` (`#print axioms`).
2. The closure of `ZInQ.OneProof.frozenTarget` after the fold, walked through types and values (constructors of
   inductives included) and stopping at held constants by the authoritative held list (revised 2026-12-04 08:04Z):
   the defining module against the held modules, then the name against the held name patterns. A held constant is
   recorded by name and not entered: the `continue` comes before any `find?`, type or value of it. Compared with the
   base walk (`scratch/milne-zeropres/base-walk.txt`, written by `BaseWalk.lean` at the base):
   * held: every held stop after the fold is a held stop of the base;
   * kinds rows: the statement constants of the open hypotheses after the fold are those of the base, without
     `Y3Buzzard.ZeroPreservingIsHomLN`;
   * print rows (kit rule 10; the kinds rows of the base and the statements named `*Print` / `*Printed`; held
     constants are not classified): every print-row statement reached after the fold is reached by the base;
   * watch list (kit rule 23), by defining module;
   * the constants reached after the fold and not at the base: count, statements, modules.
Fails to compile if a check fails.
-/

open Lean Elab Command Meta

namespace Y3Buzzard.ZeroPreservingLN.FoldCheck

def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1

def hasComponents (m : Name) (a b : Name) : Bool :=
  let cs := m.components
  (List.range cs.length).any fun i => cs[i]? == some a && cs[i+1]? == some b

def heldModule (m : Name) : Bool :=
  let s := m.toString
  hasComponents m `CloudB3RC53 `Prints || hasSub s "PrintsArith" || hasSub s "Transgression" ||
  m.components.contains `CloudW07JacobiansCurves || hasSub s "KatoBridge" || hasSub s "HeckePin"

def heldName (c : Name) : Bool :=
  let s := c.toString
  (`ZInQ.Contrib.CloudB3RC53.CST).isPrefixOf c || hasSub s "residueTrace" || hasSub s "ResidueTrace" ||
  hasSub s "residue_trace" || hasSub s "coreStringLength" || hasSub s "CoreStringLength" ||
  hasSub s "KatoBridge" || hasSub s "HeckePin"

def isHeld (env : Environment) (c : Name) : Bool :=
  heldName c || (match env.getModuleIdxFor? c with
    | some idx => heldModule env.header.moduleNames[idx.toNat]!
    | none => false)

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `current

def usedConsts (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  let v := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  let k := match ci with
    | .inductInfo iv => iv.ctors.toArray
    | _ => #[]
  t ++ v ++ k

def walk (env : Environment) (roots : Array Name) : NameSet × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for r in roots do
    unless seen.contains r do
      seen := seen.insert r
      queue := queue.push r
  let mut held : Array Name := #[]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    -- a held constant is recorded and not entered: the `continue` comes before any `find?`, type or value of it
    if isHeld env n then
      held := held.push n
      continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      for c in usedConsts ci do
        unless seen.contains c do
          seen := seen.insert c
          queue := queue.push c
  return (seen, held)

partial def conclHead (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHead b
  | _ => e.getAppFn.constName?

partial def endsInSort (e : Expr) : Bool :=
  match e with
  | .forallE _ _ b _ => endsInSort b
  | .sort _ => true
  | _ => false

def sortNames (a : Array Name) : Array Name := a.qsort (·.toString < ·.toString)

def watch : List (Name × Name) :=
  [(`IsRegularLocalRing.isDomain, `CloudW07JacobiansCurves),
   (`AlgebraicGeometry.GrpObj.isSeparated_hom, `CloudW07JacobiansCurves),
   (`PrintsArith.instDecidableEqQbar, `PrintsArith),
   (`PrintsArith.instDecidableEqPadic_zInQKernel, `PrintsArith)]

end Y3Buzzard.ZeroPreservingLN.FoldCheck

#print axioms HDec.HSyn.sixContactMin_of_open115
#print axioms HDec.HSyn.openResearchLeaves92_of_OpenResearchLeaves93
#print axioms Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof

open Y3Buzzard.ZeroPreservingLN.FoldCheck ZInQ.OneProof.Discharges in
elab "#zeroPresFoldCheck" : command => do
  let env ← getEnv
  let mut ok := true
  -- the base walk (names compared as strings: `toString` of a name need not parse back to the same name)
  let baseText ← IO.FS.readFile "scratch/milne-zeropres/base-walk.txt"
  let mut baseSeen : Std.HashSet String := {}
  let mut baseHeld : Std.HashSet String := {}
  let mut baseRows : Std.HashSet String := {}
  for line in baseText.splitOn "\n" do
    if line.startsWith "c " then baseSeen := baseSeen.insert (line.drop 2).toString
    else if line.startsWith "h " then baseHeld := baseHeld.insert (line.drop 2).toString
    else if line.startsWith "k " then baseRows := baseRows.insert (line.drop 2).toString
  logInfo m!"base walk (from base-walk.txt): {baseSeen.size} constants, {baseHeld.size} held stops, {baseRows.size} kinds rows"
  -- after the fold
  let hyps ← liftTermElabM (openHyps)
  let mut rows : NameSet := {}
  for h in hyps do
    if let some c := conclHead h.type then rows := rows.insert c
  let rowStrs : Std.HashSet String := rows.toArray.foldl (fun s c => s.insert c.toString) {}
  let removed := (baseRows.toArray.filter fun c => !rowStrs.contains c).qsort (· < ·)
  let added := sortNames (rows.toArray.filter fun c => !baseRows.contains c.toString)
  logInfo m!"open hypotheses after the fold: {hyps.size}; kinds rows {rows.size}; removed {removed.toList}; added {added.toList}"
  unless removed.toList == ["Y3Buzzard.ZeroPreservingIsHomLN"] && added.isEmpty do ok := false
  let (seen, held) := walk env #[`ZInQ.OneProof.frozenTarget]
  logInfo m!"walk after the fold: {seen.size} constants, {held.size} held stops"
  let newHeld := sortNames (held.filter fun c => !baseHeld.contains c.toString)
  logInfo m!"held stops after the fold not held stops of the base: {newHeld.size} {newHeld.toList.map fun c => (c, moduleOf env c)}"
  unless newHeld.isEmpty do ok := false
  for (c, comp) in watch do
    let reached := seen.contains c && (moduleOf env c).components.contains comp
    logInfo m!"watch list: {c} (defining module containing {comp}): reached {reached}; at the base {baseSeen.contains c.toString}"
  -- held constants are not classified: no type of a held constant is read
  let isStatementC (c : Name) : Bool := !isHeld env c && match env.find? c with
    | some ci => endsInSort ci.type
    | none => false
  let isRow (c : Name) : Bool := !isHeld env c &&
    (baseRows.contains c.toString || ((c.toString.endsWith "Print" || c.toString.endsWith "Printed") && isStatementC c))
  let rowsReached := sortNames (seen.toArray.filter isRow)
  let newRows := rowsReached.filter fun c => !baseSeen.contains c.toString
  logInfo m!"print-row statements reached after the fold: {rowsReached.size}; not reached by the base: {newRows.size} {newRows.toList}"
  unless newRows.isEmpty do ok := false
  let d := sortNames (seen.toArray.filter fun c => !baseSeen.contains c.toString)
  let dStatements := d.filter isStatementC
  let mut dMods : NameSet := {}
  for c in d do dMods := dMods.insert (moduleOf env c)
  logInfo m!"constants reached after the fold and not at the base: {d.size}; statements among them: \
    {dStatements.size} {dStatements.toList.map fun c => (c, moduleOf env c)}"
  logInfo m!"their modules: {dMods.size} {(sortNames dMods.toArray).toList}"
  unless ok do throwError "fold check failed"
  logInfo m!"fold check passed: held delta 0, print-row delta 0, kinds rows = base minus ZeroPreservingIsHomLN"

#zeroPresFoldCheck

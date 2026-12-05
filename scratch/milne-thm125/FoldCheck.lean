import ZInQKernel.OneProof.Main
import ZInQKernel.OneProof.Discharges

/-!
# After-fold check for the Thm125 fold (run after the fold, with `base-walk.txt` from the base)

1. Axioms of the new top `HDec.HSyn.sixContactMin_of_open116`, of the conversion
   `HDec.HSyn.openResearchLeaves93_of_OpenResearchLeaves94` and of the proof
   `ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof` (`#print axioms`).
2. `Expr ==` fidelity: the type of the proof against the codomain of the field projection
   `HDec.HSyn.OpenResearchLeaves93.milneThm125Pts` that the conversion fills.
3. The closure of `ZInQ.OneProof.frozenTarget` after the fold, walked with the kit walker (walk rule 24: types and
   values, inductives to constructors, `all` and recursor, constructors to their inductive, recursors to `all`) and
   stopping at held constants by the kit held gate: a held constant is recorded by name and not entered; the
   `continue` comes before any `find?`, type or value of it. Compared with the base walk
   (`scratch/milne-thm125/base-walk.txt`, written by `BaseWalk.lean` at the base):
   * held: every held stop after the fold is a held stop of the base;
   * kinds rows: the statement constants of the open hypotheses after the fold are those of the base, without
     `Y3Buzzard.MilneThm125Pts`;
   * print rows (kit rule 10; the kinds rows of the base and the statements named `*Print` / `*Printed`; held
     constants are not classified): every print-row statement reached after the fold is reached by the base;
   * watch list (kit rule 23), by defining module: every hit after the fold is a hit of the base;
   * the constants reached after the fold and not at the base: count, statements (types ending in a sort), modules.
Fails to compile if a check fails.
-/

open Lean Elab Command Meta

namespace TDFold.Check

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).toString
  | none => "_this_file"

def hasSub (s p : String) : Bool := (s.splitOn p).length > 1

def cstComponents (n : Name) : Bool :=
  let cs := n.components
  let pat : List Name := [`ZInQ, `Contrib, `CloudB3RC53, `CST]
  (List.range cs.length).any fun i => (cs.drop i).take 4 == pat

/-- The kit held gate (module patterns, CST component or substring, lower-case `_`-stripped name patterns). -/
def isHeld (env : Environment) (n : Name) : Bool :=
  let s := n.toString
  let sl := s.toLower.replace "_" ""
  let m := modOf env n
  let ml := m.toLower.replace "_" ""
  hasSub m "ZInQKernel.Contrib.CloudB3RC53.Prints" || hasSub m "PrintsArith" ||
  hasSub m "Transgression" || hasSub m "CloudW07JacobiansCurves" ||
  hasSub ml "katobridge" || hasSub ml "heckepin" || hasSub ml "residuetrace" ||
  cstComponents n || hasSub s "ZInQ.Contrib.CloudB3RC53.CST" || hasSub sl "residuetrace" ||
  hasSub sl "corestringlength" || hasSub sl "katobridge" || hasSub sl "heckepin"

/-- The watch list of walk rule 23, by defining module. -/
def watchHit (env : Environment) (n : Name) : Bool :=
  let s := n.toString
  let m := modOf env n
  (s == "PrintsArith.instDecidableEqQbar" && hasSub m "PrintsArith") ||
  (s == "PrintsArith.instDecidableEqPadic_zInQKernel" && hasSub m "PrintsArith") ||
  (s == "IsRegularLocalRing.isDomain" && hasSub m "CloudW07JacobiansCurves") ||
  (s == "AlgebraicGeometry.GrpObj.isSeparated_hom" && hasSub m "CloudW07JacobiansCurves")

/-- The constants one step from a non-held constant (walk rule 24). -/
def successors (ci : ConstantInfo) : Array Name := Id.run do
  let mut cs := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    cs := cs ++ v.getUsedConstants
  match ci with
  | .inductInfo iv => cs := cs ++ iv.ctors.toArray ++ iv.all.toArray ++ #[mkRecName iv.name]
  | .ctorInfo cv => cs := cs.push cv.induct
  | .recInfo rv => cs := cs ++ rv.all.toArray
  | _ => pure ()
  return cs

def walk (env : Environment) (roots : Array Name) : NameSet × NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut held : NameSet := {}
  let mut flags : NameSet := {}
  let mut todo : Array Name := roots
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if watchHit env n then flags := flags.insert n
    -- the held gate comes before the lookup: a held constant is never entered
    if isHeld env n then
      held := held.insert n
      continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      for c in successors ci do
        if !seen.contains c then todo := todo.push c
  return (seen, held, flags)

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

def showNames (env : Environment) (s : List Name) : String :=
  String.intercalate "; " ((s.map fun n => s!"{n} [{modOf env n}]").toArray.qsort (· < ·)).toList

end TDFold.Check

#print axioms HDec.HSyn.sixContactMin_of_open116
#print axioms HDec.HSyn.openResearchLeaves93_of_OpenResearchLeaves94
#print axioms ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof

open TDFold.Check ZInQ.OneProof.Discharges in
elab "#thm125FoldCheck" : command => do
  let env ← getEnv
  let mut ok := true
  -- fidelity of the filled field
  let some fi := env.find? `HDec.HSyn.OpenResearchLeaves93.milneThm125Pts | throwError "field not found"
  let some pi := env.find? `ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof | throwError "proof not found"
  let codomain ← liftTermElabM <| forallTelescope fi.type fun _ body => pure body
  logInfo m!"fidelity: field HDec.HSyn.OpenResearchLeaves93.milneThm125Pts codomain {codomain}; proof type {pi.type}; Expr == : {codomain == pi.type}"
  unless codomain == pi.type do ok := false
  -- the base walk (names compared as strings: `toString` of a name need not parse back to the same name)
  let baseText ← IO.FS.readFile "scratch/milne-thm125/base-walk.txt"
  let mut baseSeen : Std.HashSet String := {}
  let mut baseHeld : Std.HashSet String := {}
  let mut baseWatch : Std.HashSet String := {}
  let mut baseRows : Std.HashSet String := {}
  for line in baseText.splitOn "\n" do
    if line.startsWith "c " then baseSeen := baseSeen.insert (line.drop 2).toString
    else if line.startsWith "h " then baseHeld := baseHeld.insert (line.drop 2).toString
    else if line.startsWith "w " then baseWatch := baseWatch.insert (line.drop 2).toString
    else if line.startsWith "k " then baseRows := baseRows.insert (line.drop 2).toString
  logInfo m!"base walk (from base-walk.txt): {baseSeen.size} constants, {baseHeld.size} held stops, {baseWatch.size} watch hits, {baseRows.size} kinds rows"
  -- after the fold
  let hyps ← liftTermElabM (openHyps)
  let mut rows : NameSet := {}
  for h in hyps do
    if let some c := conclHead h.type then rows := rows.insert c
  let rowStrs : Std.HashSet String := rows.toArray.foldl (fun s c => s.insert c.toString) {}
  let removed := (baseRows.toArray.filter fun c => !rowStrs.contains c).qsort (· < ·)
  let added := sortNames (rows.toArray.filter fun c => !baseRows.contains c.toString)
  logInfo m!"open hypotheses after the fold: {hyps.size}; kinds rows {rows.size}; removed {removed.toList}; added {added.toList}"
  unless removed.toList == ["Y3Buzzard.MilneThm125Pts"] && added.isEmpty do ok := false
  let (seen, held, flags) := walk env #[`ZInQ.OneProof.frozenTarget]
  logInfo m!"walk after the fold: {seen.size} constants, {held.size} held stops, watch hits: {showNames env flags.toList}"
  let newHeld := held.toList.filter fun c => !baseHeld.contains c.toString
  logInfo m!"held stops after the fold not held stops of the base: {newHeld.length} {showNames env newHeld}"
  unless newHeld.isEmpty do ok := false
  let newWatch := flags.toList.filter fun c => !baseWatch.contains c.toString
  logInfo m!"watch hits after the fold not hits of the base: {newWatch.length} {showNames env newWatch}"
  unless newWatch.isEmpty do ok := false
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
  let mut dMods : Std.HashMap String Nat := {}
  for c in d do dMods := dMods.insert (modOf env c) (dMods.getD (modOf env c) 0 + 1)
  logInfo m!"constants reached after the fold and not at the base: {d.size}; statements among them: \
    {dStatements.size} {showNames env dStatements.toList}"
  let mods := (dMods.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (m, c) => s!"{m}: {c}"
  logInfo m!"their modules: {mods.length}\n  {String.intercalate "\n  " mods}"
  unless ok do throwError "fold check failed"
  logInfo m!"fold check passed: Expr == true, held delta 0, watch delta 0, print-row delta 0, kinds rows = base minus MilneThm125Pts"

#thm125FoldCheck

import ZInQKernel.OneProof.Main
import ZInQKernel.OneProof.Discharges

/-!
# Print-row walk for the milne fold

The print-row check of the lane kit (rule 10, 2026-12-03): the proofs of the fold and the new top must reach no print
row that `ZInQ.OneProof.frozenTarget`'s base closure (main before the fold) does not already reach, unless the row is
booked by the integrator (the only booking: `NekovarProp788ii`).

**Roots.** `Y3Buzzard.Rem84.milneRem84_proof`, `Y3Buzzard.Prop207.milneProp207_three`,
`Y3Buzzard.Prop207.milneProp207_five`, the new top `HDec.HSyn.sixContactMin_of_open114`, and `ZInQ.OneProof.frozenTarget`
(its type and value).

**Base.** `frozenTarget` before the fold, rebuilt from the current one by renaming `OpenResearchLeaves92` to
`OpenResearchLeaves91` and `sixContactMin_of_open114` to `sixContactMin_of_open113` in its type and value (the fold
changes nothing else in it). The check verifies that the rebuilt type and value have exactly the hashes the base dump
of the fold recorded for `frozenTarget` (`scratch/one-proof/DumpCompact.lean` at the base: type 1783867501, value
3229469404), so the base walk starts from the base constant's own expressions. Every other constant of the base is
unchanged by the fold (hash guard), so the walk from these expressions is the base closure.

**Walk.** Breadth-first through types and values (instance arguments included, as they are subterms) and the
constructors of inductives; it stops at (does not enter) each held constant, by the module-based test of
`scratch/milne-fold/HeldCheck.lean` (defining module in the held set, or the `ZInQ.Contrib.CloudB3RC53.CST` prefix).

**Print rows** (rule 10 as refined on 2026-12-03): a print row is a `Prop`-valued statement taken as a hypothesis:
1. a row of `docs/one-proof/kinds.tsv`: the statement constants (head constants of the field types) of the open
   hypotheses of `frozenTarget` read by `ZInQ.OneProof.Discharges.openHyps`, cross-checked against the rows of
   kinds.tsv, plus the statements of the three rows the fold removes (`Y3Buzzard.MilneRem84`, `Y3Buzzard.MilneProp207`);
2. a row of the hRC or App E record: the binders of their headline theorems
   `restrictedConverseGenuine_of_leavesMS78N6QEREFR` and `ZInQ.Manuscript.RC.Even.AssembledV2.evenScalar32_Ecurve_v220`.
   These headlines are outside `ZInQKernel.OneProof.Main`'s import closure (the check confirms that neither is in this
   environment), so a record row can be reached by the roots only if it is a statement of this environment; check 5
   shows that every statement the roots reach is reached by the base;
3. a statement constant (its type a sort, or a function type ending in a sort) whose name ends with `Print` or
   `Printed`;
4. a print-bundle field: a structure projection whose field type is a statement of 1-3.

Definitions that merely live in a module whose name contains `Prints` are listed (counts, and any newly reached), not
delta-checked. Held constants are never classified: the classification reads no type or value of a held constant (the
walk stops at them and the held walk reports them); instead the check asserts that every held stop of a root is a held
stop of the base.

**Checks** (the file fails to compile if one fails):
5. `D`, the constants reached from the roots and not from the base: its constants outside the fold's modules
   (`ZInQKernel.OneProof.H.TailZ121`, `ZInQKernel.Contrib.OneProof.MilneRem84`,
   `ZInQKernel.Contrib.OneProof.MilneProp207`) and `ZInQ.OneProof.frozenTarget` are listed, and none of them is a
   statement;
6. the statements in `D` are not print rows of 1 or 3 (statement-level delta 0), and every print-bundle field in `D` (the
   projections of the new generation `OpenResearchLeaves92`) projects to a kinds row that the base reaches;
7. the booked `NekovarProp788ii` is reported (reached or not).
-/

open Lean Elab Command Meta

namespace Y3Buzzard.MilneFold.PrintRowCheck

/-- Whether `pat` occurs in `s`. -/
def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- The held set of modules (as in `HeldCheck.lean`). -/
def heldModule (m : Name) : Bool :=
  let s := m.toString
  hasSub s "CloudW07JacobiansCurves" || hasSub s "CloudB3RC53.Prints" || hasSub s "PrintsArith" ||
  hasSub s "KatoBridge" || hasSub s "HeckePin" || hasSub s "ResidueTrace" || hasSub s "residueTrace" ||
  m.components.getLast? == some `Transgression

/-- Held constant names, by prefix. -/
def cstName (c : Name) : Bool := (`ZInQ.Contrib.CloudB3RC53.CST).isPrefixOf c

/-- The defining module of `c`. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `current

/-- The module-based held test. -/
def isHeld (env : Environment) (c : Name) : Bool :=
  cstName c || (match env.getModuleIdxFor? c with
    | some idx => heldModule env.header.moduleNames[idx.toNat]!
    | none => false)

/-- The constants a declaration uses: its type, its value, and the constructors of an inductive. -/
def usedConsts (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  let v := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  let k := match ci with
    | .inductInfo iv => iv.ctors.toArray
    | _ => #[]
  t ++ v ++ k

/-- A walk's results. -/
structure WalkResult where
  seen : NameSet
  parent : Std.HashMap Name Name
  held : Array Name

/-- Breadth-first walk from the constants `roots`, with parent pointers; stops at held constants (not entered). -/
def walkFrom (env : Environment) (roots : Array Name) : WalkResult := Id.run do
  let mut seen : NameSet := {}
  let mut parent : Std.HashMap Name Name := {}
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
    if isHeld env n then
      held := held.push n
      continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      for c in usedConsts ci do
        if !seen.contains c then
          seen := seen.insert c
          parent := parent.insert c n
          queue := queue.push c
  return { seen, parent, held }

/-- The path by which a walk reached `c`. -/
def pathTo (r : WalkResult) (c : Name) : List Name := Id.run do
  let mut path : List Name := [c]
  let mut cur := c
  let mut fuel : Nat := 400
  while fuel > 0 do
    fuel := fuel - 1
    match r.parent.get? cur with
    | none => break
    | some p =>
      path := p :: path
      cur := p
  return path

/-- Sort names by their string form. -/
def sortNames (a : Array Name) : Array Name := a.qsort (·.toString < ·.toString)

/-- The head constant of the conclusion of a type `∀ …, C …`. -/
partial def conclHead (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHead b
  | _ => e.getAppFn.constName?

/-- Whether a declaration is a statement: its type is a sort, or a function type ending in a sort. -/
partial def endsInSort (e : Expr) : Bool :=
  match e with
  | .forallE _ _ b _ => endsInSort b
  | .sort _ => true
  | _ => false

def namedPrint (c : Name) : Bool :=
  let s := c.toString
  s.endsWith "Print" || s.endsWith "Printed"

def printsModule (env : Environment) (c : Name) : Bool := hasSub (moduleOf env c).toString "Prints"

/-- The fold's own modules. -/
def foldModules : List Name :=
  [`ZInQKernel.OneProof.H.TailZ121, `ZInQKernel.Contrib.OneProof.MilneRem84,
    `ZInQKernel.Contrib.OneProof.MilneProp207]

/-- The roots of the walk. -/
def proofRoots : List Name :=
  [`Y3Buzzard.Rem84.milneRem84_proof, `Y3Buzzard.Prop207.milneProp207_three,
    `Y3Buzzard.Prop207.milneProp207_five]

def topRoots : List Name := [`HDec.HSyn.sixContactMin_of_open114, `ZInQ.OneProof.frozenTarget]

/-- The three rows the fold removes, and their statements. -/
def removedRows : List String := ["milneTorsionCount", "milneProp207At3", "milneProp207At5"]
def removedStatements : List Name := [`Y3Buzzard.MilneRem84, `Y3Buzzard.MilneProp207]

end Y3Buzzard.MilneFold.PrintRowCheck

open Y3Buzzard.MilneFold.PrintRowCheck ZInQ.OneProof.Discharges in
elab "#milnePrintRowCheck" : command => do
  let env ← getEnv
  let mut ok := true
  -- 0. the base frozenTarget, rebuilt and verified against the base dump's hashes
  let some ft := env.find? `ZInQ.OneProof.frozenTarget | throwError "no frozenTarget"
  let some fv := ft.value? (allowOpaque := true) | throwError "frozenTarget has no value"
  let ren : Name → Name := fun n =>
    if n == `HDec.HSyn.OpenResearchLeaves92 then `HDec.HSyn.OpenResearchLeaves91
    else if n == `HDec.HSyn.sixContactMin_of_open114 then `HDec.HSyn.sixContactMin_of_open113
    else n
  let rn (e : Expr) : Expr := e.replace fun x => match x with
    | .const n ls => some (.const (ren n) ls)
    | _ => none
  let bt := rn ft.type
  let bv := rn fv
  logInfo m!"0. base frozenTarget rebuilt: type hash {bt.hash} (base dump 1783867501), value hash {bv.hash} \
    (base dump 3229469404)"
  unless bt.hash == 1783867501 && bv.hash == 3229469404 do
    throwError "the rebuilt base frozenTarget does not match the base dump"
  -- 1. kinds rows
  let hyps ← liftTermElabM (openHyps)
  let fields := hyps.map fun h => match h.label.splitOn "." with
    | [_, f] => f
    | _ => h.label
  let kindsText ← IO.FS.readFile "docs/one-proof/kinds.tsv"
  let kindsRows := ((kindsText.splitOn "\n").drop 1).filterMap fun l =>
    match l.splitOn "\t" with
    | _ :: f :: _ => some f
    | _ => none
  let fieldsSorted := fields.qsort (· < ·)
  let kindsSorted := kindsRows.toArray.qsort (· < ·)
  logInfo m!"1. open hypotheses after the fold: {hyps.size}; kinds.tsv rows: {kindsRows.length}; equal as sets: \
    {fieldsSorted == kindsSorted}; with the fold's three removed rows: {hyps.size + removedRows.length} rows at the base"
  unless fieldsSorted == kindsSorted do ok := false
  let mut rowStatements : NameSet := removedStatements.foldl (·.insert ·) {}
  for h in hyps do
    if let some c := conclHead h.type then rowStatements := rowStatements.insert c
  logInfo m!"   kinds-row statements (head constants, base): {rowStatements.size}"
  -- 2. record headlines
  for hl in [`restrictedConverseGenuine_of_leavesMS78N6QEREFR,
      `ZInQ.Manuscript.RC.Even.AssembledV2.evenScalar32_Ecurve_v220] do
    let present := (env.constants.map₁.toList.filter fun (n, _) =>
      n.toString.endsWith hl.toString).map (·.1)
    logInfo m!"2. record headline {hl}: constants of this environment ending with that name: {present}"
    unless present.isEmpty do ok := false
  -- held constants are not classified: no type of a held constant is read
  let isStatementC (c : Name) : Bool := !isHeld env c && match env.find? c with
    | some ci => endsInSort ci.type
    | none => false
  -- print rows of 1 and 3 (statements); bundle fields (4) are checked through their field types
  let isRowStatement (c : Name) : Bool :=
    !isHeld env c && (rowStatements.contains c || (namedPrint c && isStatementC c))
  let fieldTarget (c : Name) : Option Name :=
    if c.isAnonymous || isHeld env c then none else
    let s := c.getPrefix
    if isStructure env s && (getStructureFields env s).contains c.componentsRev.head! then
      match env.find? c with
      | some ci => conclHead ci.type
      | none => none
    else none
  let isBundleFieldRow (c : Name) : Bool := match fieldTarget c with
    | some t => isRowStatement t
    | none => false
  -- walks
  let baseRoots := (bt.getUsedConstants ++ bv.getUsedConstants)
  let wb := walkFrom env baseRoots
  let baseRows := sortNames (wb.seen.toArray.filter isRowStatement)
  let basePrintsMod := (wb.seen.toArray.filter (printsModule env)).size
  logInfo m!"   base walk: {wb.seen.size} constants reached, {wb.held.size} held stops, {baseRows.size} print-row \
    statements; constants of Prints modules (listed, not checked): {basePrintsMod}"
  for r in proofRoots ++ topRoots do
    let w := walkFrom env #[r]
    let rows := sortNames (w.seen.toArray.filter isRowStatement)
    let newRows := rows.filter fun c => !wb.seen.contains c
    let fieldRows := sortNames (w.seen.toArray.filter isBundleFieldRow)
    let newFieldRows := fieldRows.filter fun c => !wb.seen.contains c
    let printsMod := sortNames (w.seen.toArray.filter (printsModule env))
    let newPrintsMod := printsMod.filter fun c => !wb.seen.contains c
    let newHeld := sortNames (w.held.filter fun c => !wb.seen.contains c)
    logInfo m!"   root {r}: held stops not reached by the base: {newHeld.size} {newHeld.toList}"
    unless newHeld.isEmpty do ok := false
    logInfo m!"   root {r}: {w.seen.size} constants reached, {w.held.size} held stops; print-row statements \
      {rows.size}, not reached by the base {newRows.size} {newRows.toList}; print-bundle fields {fieldRows.size}, \
      not reached by the base {newFieldRows.size}; constants of Prints modules {printsMod.size}, not reached by the \
      base {newPrintsMod.size} {newPrintsMod.toList}"
    unless newRows.isEmpty do ok := false
    if proofRoots.contains r then
      for c in rows do
        logInfo m!"     print-row statement {c} [{moduleOf env c}; reached by the base: {wb.seen.contains c}]"
  -- 5. D
  let wu := walkFrom env (proofRoots ++ topRoots).toArray
  let d := sortNames (wu.seen.toArray.filter fun c => !wb.seen.contains c)
  let dOld := d.filter fun c => !(foldModules.contains (moduleOf env c)) && c != `ZInQ.OneProof.frozenTarget
  logInfo m!"5. reached from the roots and not from the base: {d.size} constants; outside the fold's modules and \
    frozenTarget: {dOld.size} {dOld.toList.map fun c => (c, moduleOf env c, isStatementC c)}"
  unless (dOld.filter isStatementC).isEmpty do ok := false
  -- 6. statements and print-bundle fields in D
  let dStatements := d.filter isStatementC
  let dStmtRows := dStatements.filter isRowStatement
  logInfo m!"6. statements among them: {dStatements.size} {dStatements.toList.map fun c => (c, moduleOf env c)}; \
    print-row statements among them (statement-level delta): {dStmtRows.size} {dStmtRows.toList}"
  unless dStmtRows.isEmpty do ok := false
  let dFields := d.filter fun c => (fieldTarget c).isSome
  for c in dFields do
    let t := fieldTarget c
    let tOk := match t with
      | some tt => rowStatements.contains tt && wb.seen.contains tt
      | none => false
    logInfo m!"   field {c} [{moduleOf env c}] projects to {t}: a kinds row reached by the base: {tOk}"
    if isBundleFieldRow c then
      unless tOk do ok := false
  -- 7. the booking
  let booked := wu.seen.toArray.filter fun c => c.toString.endsWith "NekovarProp788ii"
  let bookedB := wb.seen.toArray.filter fun c => c.toString.endsWith "NekovarProp788ii"
  logInfo m!"7. booked NekovarProp788ii: reached by the roots {booked.toList}, by the base {bookedB.toList}"
  unless ok do throwError "print-row check failed"
  logInfo m!"print-row check passed: print-row delta 0"

#milnePrintRowCheck

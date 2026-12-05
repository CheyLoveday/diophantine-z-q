import ZInQKernel.OneProof.Main
import ZInQKernel.OneProof.Discharges
import ZInQKernel.Contrib.OneProof.ZeroPreservingLN.OfPushforward

/-!
# Checkpoint check for `milneZeroPreservingHomLN`: the product reduction

1. Axioms of the two theorems of `ZInQKernel.Contrib.OneProof.ZeroPreservingLN.OfPushforward` (`#print axioms`).
2. Held walk and print-row walk, from those two theorems (roots), against `ZInQ.OneProof.frozenTarget` at the
   base (main, before any discharge of the row). Both walks go through types and values (constructors of inductives
   included) and stop at held constants, by the authoritative held list (revised 2026-12-04 08:04Z): the defining
   module against the held modules, then the name against the held name patterns. A held constant is recorded by
   name and not entered: the `continue` comes before any `find?`, type or value of it.
   * held: every held stop of the roots is a held stop of the base;
   * print rows (rule 10: `Prop`-valued statements taken as hypotheses): the kinds rows (statement constants of the
     open hypotheses of `frozenTarget`, read by `ZInQ.OneProof.Discharges.openHyps`), and the statements named
     `*Print` / `*Printed`; held constants are not classified. Every print-row statement the roots reach is reached by
     the base.
3. The constants reached from the roots and not from the base, listed with their modules (statements marked).
Fails to compile if a check fails.
-/

open Lean Elab Command Meta

namespace Y3Buzzard.ZeroPreservingLN.CheckpointCheck

def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1

def hasComponents (m : Name) (a b : Name) : Bool :=
  let cs := m.components
  (List.range cs.length).any fun i => cs[i]? == some a && cs[i+1]? == some b

/-- The held modules of the authoritative held list. -/
def heldModule (m : Name) : Bool :=
  let s := m.toString
  hasComponents m `CloudB3RC53 `Prints || hasSub s "PrintsArith" || hasSub s "Transgression" ||
  m.components.contains `CloudW07JacobiansCurves || hasSub s "KatoBridge" || hasSub s "HeckePin"

/-- The held name patterns of the authoritative held list. -/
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

/-- Breadth-first walk from `roots`; returns the constants reached and the held stops. -/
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

def roots : Array Name :=
  #[`Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_of_pushforward,
    `Y3Buzzard.ZeroPreservingLN.isMonHom_of_isMonHom_lift]

end Y3Buzzard.ZeroPreservingLN.CheckpointCheck

#print axioms Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_of_pushforward
#print axioms Y3Buzzard.ZeroPreservingLN.isMonHom_of_isMonHom_lift

open Y3Buzzard.ZeroPreservingLN.CheckpointCheck ZInQ.OneProof.Discharges in
elab "#zeroPresCheckpointCheck" : command => do
  let env ← getEnv
  let mut ok := true
  let hyps ← liftTermElabM (openHyps)
  let mut rowStatements : NameSet := {}
  for h in hyps do
    if let some c := conclHead h.type then rowStatements := rowStatements.insert c
  -- held constants are not classified: no type of a held constant is read
  let isStatementC (c : Name) : Bool := !isHeld env c && match env.find? c with
    | some ci => endsInSort ci.type
    | none => false
  let isRow (c : Name) : Bool := !isHeld env c &&
    (rowStatements.contains c || ((c.toString.endsWith "Print" || c.toString.endsWith "Printed") && isStatementC c))
  let (sb, hb) := walk env #[`ZInQ.OneProof.frozenTarget]
  let (sr, hr) := walk env roots
  logInfo m!"open hypotheses of frozenTarget (base): {hyps.size}; kinds-row statements: {rowStatements.size}"
  logInfo m!"base walk (frozenTarget): {sb.size} constants, {hb.size} held stops"
  logInfo m!"roots walk: {sr.size} constants, {hr.size} held stops {(sortNames hr).toList.map fun c => (c, moduleOf env c)}"
  let newHeld := sortNames (hr.filter fun c => !sb.contains c)
  logInfo m!"held stops of the roots not reached by the base: {newHeld.size} {newHeld.toList.map fun c => (c, moduleOf env c)}"
  unless newHeld.isEmpty do ok := false
  let rows := sortNames (sr.toArray.filter isRow)
  let newRows := rows.filter fun c => !sb.contains c
  logInfo m!"print-row statements reached by the roots: {rows.size} {rows.toList}; not reached by the base: \
    {newRows.size} {newRows.toList}"
  unless newRows.isEmpty do ok := false
  let d := sortNames (sr.toArray.filter fun c => !sb.contains c)
  logInfo m!"constants reached by the roots and not by the base: {d.size}"
  for c in d do
    logInfo m!"  {c} [{moduleOf env c}; statement: {isStatementC c}]"
  unless ok do throwError "checkpoint check failed"
  logInfo m!"checkpoint check passed: held delta 0, print-row delta 0"

#zeroPresCheckpointCheck

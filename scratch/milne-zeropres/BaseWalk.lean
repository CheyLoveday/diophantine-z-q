import ZInQKernel.OneProof.Main
import ZInQKernel.OneProof.Discharges

/-!
# Base walk for the zero-preserving fold (run at the base, before the fold)

Walks the closure of `ZInQ.OneProof.frozenTarget` at the base through types and values (constructors of inductives
included), stopping at held constants by the authoritative held list (revised 2026-12-04 08:04Z): the defining module
against the held modules, then the name against the held name patterns. A held constant is recorded by name and not
entered: the `continue` comes before any `find?`, type or value of it.

Writes `scratch/milne-zeropres/base-walk.txt`: the line `constants <n>`, then one line per reached constant
(`c <name>`), per held stop (`h <name>`), and per kinds-row statement of the base (`k <name>`, the statement
constants of the open hypotheses of `frozenTarget`, read by `ZInQ.OneProof.Discharges.openHyps`). The after-fold check
(`FoldPrintRowCheck.lean`) reads this file.
-/

open Lean Elab Command Meta

namespace Y3Buzzard.ZeroPreservingLN.BaseWalk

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

end Y3Buzzard.ZeroPreservingLN.BaseWalk

open Y3Buzzard.ZeroPreservingLN.BaseWalk ZInQ.OneProof.Discharges in
run_cmd do
  let env ← getEnv
  let hyps ← liftTermElabM (openHyps)
  let (seen, held) := walk env #[`ZInQ.OneProof.frozenTarget]
  let mut out : Array String := #[s!"constants {seen.size}"]
  for c in (seen.toArray.qsort (·.toString < ·.toString)) do out := out.push s!"c {c}"
  for c in (held.qsort (·.toString < ·.toString)) do out := out.push s!"h {c}"
  for h in hyps do
    if let some c := conclHead h.type then out := out.push s!"k {c}"
  IO.FS.writeFile "scratch/milne-zeropres/base-walk.txt" ("\n".intercalate out.toList ++ "\n")
  logInfo m!"base walk: {seen.size} constants, {held.size} held stops, {hyps.size} open hypotheses"

import ZInQKernel.OneProof.Main
import ZInQKernel.OneProof.Discharges

/-!
# Base walk for the Thm125 fold (run at the base, before the fold)

Walks the closure of `ZInQ.OneProof.frozenTarget` at the base with the kit walker (walk rule 24): types and values
(`value? (allowOpaque := true)`), inductives to their constructors, `all` and recursor, constructors to their
inductive, recursors to `all`. It stops at held constants by the kit held gate (defining-module patterns, the CST
component or substring, lower-case `_`-stripped name patterns): a held constant is recorded by name and not entered;
the `continue` comes before any `find?`, type or value of it.

Writes `scratch/milne-thm125/base-walk.txt`: the line `constants <n>`, then one line per reached constant
(`c <name>`), per held stop (`h <name>`), per watch-list hit (`w <name>`) and per kinds-row statement of the base
(`k <name>`, the statement constants of the open hypotheses of `frozenTarget`, read by
`ZInQ.OneProof.Discharges.openHyps`). The after-fold check (`FoldCheck.lean`) reads this file.
-/

open Lean Elab Command Meta

namespace TDFold.BaseWalk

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

end TDFold.BaseWalk

open TDFold.BaseWalk ZInQ.OneProof.Discharges in
run_cmd do
  let env ← getEnv
  let hyps ← liftTermElabM (openHyps)
  let (seen, held, flags) := walk env #[`ZInQ.OneProof.frozenTarget]
  let mut out : Array String := #[s!"constants {seen.size}"]
  for c in (seen.toArray.qsort (·.toString < ·.toString)) do out := out.push s!"c {c}"
  for c in (held.toArray.qsort (·.toString < ·.toString)) do out := out.push s!"h {c}"
  for c in (flags.toArray.qsort (·.toString < ·.toString)) do out := out.push s!"w {c}"
  for h in hyps do
    if let some c := conclHead h.type then out := out.push s!"k {c}"
  IO.FS.writeFile "scratch/milne-thm125/base-walk.txt" ("\n".intercalate out.toList ++ "\n")
  logInfo m!"base walk: {seen.size} constants, {held.size} held stops, {flags.size} watch hits, {hyps.size} open hypotheses"

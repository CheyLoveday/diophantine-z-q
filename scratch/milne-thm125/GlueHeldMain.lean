import ZInQKernel.OneProof.Main

/-!
Held reach of the glue (`ZInQKernel.Contrib.TorsionDensity.Bridges`, `ZInQKernel.Contrib.TorsionDensity.MilneThm125`)
in `Main`'s environment after the fold, with the rule-24 kit walker: roots = every non-internal constant of the two
glue modules; the walk stops at held constants before any lookup and records them with their defining modules;
watch-list hits by defining module. (`ProofCheck.lean` makes the same walk in an environment that imports the glue
before `Main`; names declared in both the vendored Jacobian library and the vendored good-reduction library take the
module of the first import, so the two environments can classify such names differently.)
-/

open Lean Elab Command Meta

namespace TDGlueHeld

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

def showNames (env : Environment) (s : List Name) : String :=
  String.intercalate "\n  " ((s.map fun n => s!"{n} [{modOf env n}]").toArray.qsort (· < ·)).toList

end TDGlueHeld

open TDGlueHeld in
run_cmd do
  let env ← getEnv
  let targets := ["ZInQKernel.Contrib.TorsionDensity.Bridges", "ZInQKernel.Contrib.TorsionDensity.MilneThm125"]
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if n.isInternal then continue
    if targets.contains (modOf env n) then roots := roots.push n
  let (seen, held, flags) := walk env roots
  let (bseen, bheld, _) := walk env #[`ZInQ.OneProof.frozenTarget]
  let dheld := held.toList.filter fun n => !bheld.contains n
  logInfo m!"roots: {roots.size} constants of the two glue modules"
  logInfo m!"glue walk: {seen.size} constants, {held.size} held stops:\n  {showNames env held.toList}"
  logInfo m!"watch hits: {flags.size}\n  {showNames env flags.toList}"
  logInfo m!"frozenTarget walk (after the fold, same environment): {bseen.size} constants, {bheld.size} held stops"
  logInfo m!"glue held stops not held stops of frozenTarget's walk: {dheld.length} {showNames env dheld}"

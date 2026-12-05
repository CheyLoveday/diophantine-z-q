import ZInQKernel.Contrib.TorsionDensity.MilneThm125
import ZInQKernel.OneProof.Main

/-!
Proof check for `milneThm125Pts` (`ZInQKernel.Contrib.TorsionDensity.{Bridges, MilneThm125}`), with the rule-24 kit
walker (gate before any lookup; held constants recorded by name and module, never entered):
1. roots = the non-internal constants of the two glue modules: visited, held stops, watch-list hits (by defining
   module);
2. the same walk from `ZInQ.OneProof.frozenTarget` (base = main);
3. held delta = proof held stops not among frozenTarget's held stops; watch delta likewise (both expected empty);
4. axioms of every theorem of the glue modules (expected propext, Classical.choice, Quot.sound);
5. instances declared by the glue modules (expected none: local instances only);
6. D = constants the proof walk reaches and the frozenTarget walk does not, by module, and the Prop-valued
   definitions among them (statement-like definitions; expected none);
7. `Expr ==` fidelity: the type of `milneThm125Pts_proof` against the type of the open-leaves field `milneThm125Pts`
   (the field projection's codomain).
-/

open Lean Elab Command Meta

namespace TDCheck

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
  String.intercalate "; " ((s.map fun n => s!"{n} [{modOf env n}]").toArray.qsort (· < ·)).toList

end TDCheck

open TDCheck in
run_cmd do
  let env ← getEnv
  let targets := ["ZInQKernel.Contrib.TorsionDensity.Bridges", "ZInQKernel.Contrib.TorsionDensity.MilneThm125"]
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if n.isInternal then continue
    if targets.contains (modOf env n) then roots := roots.push n
  roots := roots.qsort (·.toString < ·.toString)
  logInfo m!"(1) roots: {roots.size} constants of {targets}"
  let (seen, held, flags) := walk env roots
  logInfo m!"(1) proof walk: {seen.size} constants, {held.size} held stops: {showNames env held.toList}; watch hits: {showNames env flags.toList}"
  let (bseen, bheld, bflags) := walk env #[`ZInQ.OneProof.frozenTarget]
  logInfo m!"(2) frozenTarget walk: {bseen.size} constants, {bheld.size} held stops, watch hits: {showNames env bflags.toList}"
  let dheld := held.toList.filter fun n => !bheld.contains n
  let dflags := flags.toList.filter fun n => !bflags.contains n
  logInfo m!"(3) held delta: {dheld.length} {showNames env dheld}; watch delta: {dflags.length} {showNames env dflags}"
  let mut axs : NameSet := {}
  let mut nthm : Nat := 0
  for n in roots do
    let some ci := env.find? n | continue
    if ci.isTheorem then
      nthm := nthm + 1
      for a in ← collectAxioms n do
        axs := axs.insert a
  logInfo m!"(4) axioms of the {nthm} theorems: {axs.toList}"
  let mut insts : Array Name := #[]
  for n in roots do
    if ← liftTermElabM (Meta.isInstance n) then insts := insts.push n
  logInfo m!"(5) instances declared: {insts.size} {insts.toList}"
  let d := seen.toList.filter fun n => !bseen.contains n
  let mut byMod : Std.HashMap String Nat := {}
  let mut propDefs : Array Name := #[]
  for n in d do
    byMod := byMod.insert (modOf env n) (byMod.getD (modOf env n) 0 + 1)
    if isHeld env n then continue
    let some ci := env.find? n | continue
    if ci.isDefinition && ci.type.isProp then propDefs := propDefs.push n
  let mods := (byMod.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (m, c) => s!"{m}: {c}"
  logInfo m!"(6) D: {d.length} constants in {mods.length} modules:\n  {String.intercalate "\n  " mods}\n(6) Prop-valued definitions in D: {propDefs.size} {propDefs.toList}"
  let proofName := `ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof
  let fields := (env.constants.map₁.toList.map (·.1)).filter fun n =>
    n.toString.endsWith "OpenResearchLeaves93.milneThm125Pts"
  for fld in fields do
    let some fi := env.find? fld | continue
    let some pi := env.find? proofName | continue
    let codomain ← liftTermElabM <| forallTelescope fi.type fun _ body => pure body
    logInfo m!"(7) field {fld} [{modOf env fld}] codomain: {codomain}; proof type: {pi.type}; Expr == : {codomain == pi.type}"

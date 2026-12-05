import ZInQKernel.OneProof.Main

open Lean Elab Command Meta

/-! `milneThm125Pts` fold census: in the constant closure of `ZInQ.OneProof.frozenTarget`, the structures with the
field `milneThm125Pts`, the declarations that read it (use its projection), and the other declarations that use the
proposition `Y3Buzzard.MilneThm125Pts`.

The closure is walked with the kit walker (walk rule 24: types and values, inductives to constructors, `all` and
recursor, constructors to their inductive, recursors to `all`) and stops at held constants by the kit held gate. A held
constant is counted and neither entered nor classified: no `find?`, type, value or structure information of it is read
(each `continue` below comes before the lookup). -/

namespace TDFold.Census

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

def closure (env : Environment) (root : Name) : NameSet × Nat := Id.run do
  let mut seen : NameSet := {}
  let mut heldStops : Nat := 0
  let mut todo : Array Name := #[root]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    -- the held gate comes before the lookup: a held constant is counted and never entered
    if isHeld env n then
      heldStops := heldStops + 1
      continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      for c in successors ci do
        if !seen.contains c then todo := todo.push c
  return (seen, heldStops)

/-- The head constant of the conclusion of a type `∀ …, C …`. -/
partial def conclHead (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHead b
  | _ => e.getAppFn.constName?

end TDFold.Census

open TDFold.Census in
run_cmd do
  let env ← getEnv
  let fld : Name := `milneThm125Pts
  let prop : Name := `Y3Buzzard.MilneThm125Pts
  let (cl, heldStops) := closure env `ZInQ.OneProof.frozenTarget
  let mut lines : Array String :=
    #[s!"closure of frozenTarget (kit walk stopping at held constants): {cl.size} constants, {heldStops} held stops (not classified)"]
  let mut carriers : Array Name := #[]
  for c in cl do
    -- held constants are not classified
    if isHeld env c then continue
    if isStructure env c then
      if (getStructureFields env c).contains fld then carriers := carriers.push c
  let carrierSet : NameSet := carriers.foldl (·.insert ·) {}
  let mut readers : Array String := #[]
  let mut readerSet : NameSet := {}
  for c in cl do
    -- held constants are not classified: no lookup of a held constant
    if isHeld env c then continue
    let some ci := env.find? c | continue
    let used := ci.getUsedConstantsAsSet
    let projs := used.toArray.filter fun d => d.getPrefix != .anonymous && d.componentsRev.head? == some fld
      && carrierSet.contains d.getPrefix
    if !projs.isEmpty then
      readerSet := readerSet.insert c
      let concl := conclHead ci.type
      let kind := match concl with
        | some h => if carrierSet.contains h then s!"conversion to carrier {h}" else s!"reader (concludes {h})"
        | none => "reader"
      readers := readers.push s!"{c} [{modOf env c}] reads {projs.toList} : {kind}"
  lines := lines ++ #[s!"field {fld}: carriers ({carriers.size}):"] ++
    (carriers.qsort (·.toString < ·.toString)).map (fun c => s!"  {c} [{modOf env c}]") ++
    #[s!"field {fld}: declarations reading the field ({readers.size}):"] ++
    (readers.qsort (· < ·)).map ("  " ++ ·)
  let mut propUsers : Array String := #[]
  for c in cl do
    -- held constants are not classified: no lookup of a held constant
    if isHeld env c then continue
    let some ci := env.find? c | continue
    let used := ci.getUsedConstantsAsSet
    if used.contains prop && !carrierSet.contains c && !readerSet.contains c && !carrierSet.contains c.getPrefix then
      propUsers := propUsers.push s!"{c} [{modOf env c}]"
  lines := lines ++ #[s!"other declarations using {prop} ({propUsers.size}):"] ++
    (propUsers.qsort (· < ·)).map ("  " ++ ·)
  IO.FS.writeFile "scratch/milne-thm125/census.txt" ("\n".intercalate lines.toList ++ "\n")
  logInfo m!"census written: {lines.size} lines"

import ZInQKernel.OneProof.Main

open Lean Elab Command Meta

/-! milne-fold census: in the constant closure of `ZInQ.OneProof.frozenTarget`, for each of the fields
`milneTorsionCount`, `milneProp207At3` and `milneProp207At5`, the structures with that field, the
declarations that read it (use its projection), and the declarations that use the propositions
`Y3Buzzard.MilneRem84` and `Y3Buzzard.MilneProp207`.

The closure is walked through types and values and stops at held constants, by the module-based held test of
`HeldCheck.lean` (defining module in the held set, or the `ZInQ.Contrib.CloudB3RC53.CST` prefix). A held
constant is counted and neither entered nor classified: no `find?`, type, value or structure information of it is
read (each `continue` below comes before the lookup). -/

namespace Y3Buzzard.MilneFold.FoldCensus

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

/-- The module-based held test (module names and the constant's name only). -/
def isHeld (env : Environment) (c : Name) : Bool :=
  cstName c || (match env.getModuleIdxFor? c with
    | some idx => heldModule env.header.moduleNames[idx.toNat]!
    | none => false)

/-- The closure of `root` through types and values, stopping at held constants; returns the constants reached
and the number of held stops. -/
def censusClosure (env : Environment) (root : Name) : NameSet × Nat := Id.run do
  let mut seen : NameSet := {}
  let mut heldStops : Nat := 0
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    -- a held constant is counted and not entered: no `find?`, type or value of it is taken
    if isHeld env c then
      heldStops := heldStops + 1
      continue
    match env.find? c with
    | some ci =>
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
    | none => pure ()
  return (seen, heldStops)

/-- The head constant of the conclusion of a type `∀ …, C …`. -/
partial def conclHead (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHead b
  | _ => e.getAppFn.constName?

end Y3Buzzard.MilneFold.FoldCensus

open Y3Buzzard.MilneFold.FoldCensus in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some i => (mods[i.toNat]!).toString
    | none => "?"
  let flds : Array Name := #[`milneTorsionCount, `milneProp207At3, `milneProp207At5]
  let props : Array Name := #[`Y3Buzzard.MilneRem84, `Y3Buzzard.MilneProp207]
  let (cl, heldStops) := censusClosure env `ZInQ.OneProof.frozenTarget
  let mut lines : Array String :=
    #[s!"closure of frozenTarget (walk stopping at held constants): {cl.size} constants, {heldStops} held stops (not classified)"]
  let mut allCarriers : NameSet := {}
  let mut allReaders : NameSet := {}
  for fld in flds do
    let mut carriers : Array Name := #[]
    for c in cl do
      -- held constants are not classified
      if isHeld env c then continue
      if isStructure env c then
        if (getStructureFields env c).contains fld then carriers := carriers.push c
    let carrierSet : NameSet := carriers.foldl (·.insert ·) {}
    allCarriers := carriers.foldl (·.insert ·) allCarriers
    let mut readers : Array String := #[]
    for c in cl do
      -- held constants are not classified: no lookup of a held constant
      if isHeld env c then continue
      let some ci := env.find? c | continue
      let used := ci.getUsedConstantsAsSet
      let projs := used.toArray.filter fun d => d.getPrefix != .anonymous && d.componentsRev.head? == some fld
        && carrierSet.contains d.getPrefix
      if !projs.isEmpty then
        allReaders := allReaders.insert c
        let concl := conclHead ci.type
        let kind := match concl with
          | some h => if carrierSet.contains h then s!"conversion to carrier {h}" else s!"reader (concludes {h})"
          | none => "reader"
        readers := readers.push s!"{c} [{modOf c}] reads {projs.toList} : {kind}"
    lines := lines ++ #[s!"field {fld}: carriers ({carriers.size}):"] ++
      (carriers.qsort (·.toString < ·.toString)).map (fun c => s!"  {c} [{modOf c}]") ++
      #[s!"field {fld}: declarations reading the field ({readers.size}):"] ++
      (readers.qsort (· < ·)).map ("  " ++ ·)
  for prop in props do
    let mut propUsers : Array String := #[]
    for c in cl do
      -- held constants are not classified: no lookup of a held constant
      if isHeld env c then continue
      let some ci := env.find? c | continue
      let used := ci.getUsedConstantsAsSet
      if used.contains prop && !allCarriers.contains c && !allReaders.contains c
          && !allCarriers.contains c.getPrefix then
        propUsers := propUsers.push s!"{c} [{modOf c}]"
    lines := lines ++ #[s!"other declarations using {prop} ({propUsers.size}):"] ++
      (propUsers.qsort (· < ·)).map ("  " ++ ·)
  IO.FS.writeFile "scratch/milne-fold/census.txt" ("\n".intercalate lines.toList ++ "\n")
  logInfo m!"census written: {lines.size} lines"

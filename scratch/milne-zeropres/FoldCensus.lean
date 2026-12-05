import ZInQKernel.OneProof.Main

open Lean Elab Command Meta

/-! `milneZeroPreservingHomLN` fold census: in the constant closure of `ZInQ.OneProof.frozenTarget`, the
structures with the field `milneZeroPreservingHomLN`, the declarations that read it (use its projection), and the
other declarations that use the proposition `Y3Buzzard.ZeroPreservingIsHomLN`.

The closure is walked through types and values and stops at held constants, by the authoritative held list (revised
2026-12-04 08:04Z): the defining module against the held modules, then the name against the held name patterns. A
held constant is counted and neither entered nor classified: no `find?`, type, value or structure information of it
is read (each `continue` below comes before the lookup). -/

namespace Y3Buzzard.ZeroPreservingLN.FoldCensus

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

end Y3Buzzard.ZeroPreservingLN.FoldCensus

open Y3Buzzard.ZeroPreservingLN.FoldCensus in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some i => (mods[i.toNat]!).toString
    | none => "?"
  let fld : Name := `milneZeroPreservingHomLN
  let prop : Name := `Y3Buzzard.ZeroPreservingIsHomLN
  let (cl, heldStops) := censusClosure env `ZInQ.OneProof.frozenTarget
  let mut lines : Array String :=
    #[s!"closure of frozenTarget (walk stopping at held constants): {cl.size} constants, {heldStops} held stops (not classified)"]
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
      readers := readers.push s!"{c} [{modOf c}] reads {projs.toList} : {kind}"
  lines := lines ++ #[s!"field {fld}: carriers ({carriers.size}):"] ++
    (carriers.qsort (·.toString < ·.toString)).map (fun c => s!"  {c} [{modOf c}]") ++
    #[s!"field {fld}: declarations reading the field ({readers.size}):"] ++
    (readers.qsort (· < ·)).map ("  " ++ ·)
  let mut propUsers : Array String := #[]
  for c in cl do
    -- held constants are not classified: no lookup of a held constant
    if isHeld env c then continue
    let some ci := env.find? c | continue
    let used := ci.getUsedConstantsAsSet
    if used.contains prop && !carrierSet.contains c && !readerSet.contains c && !carrierSet.contains c.getPrefix then
      propUsers := propUsers.push s!"{c} [{modOf c}]"
  lines := lines ++ #[s!"other declarations using {prop} ({propUsers.size}):"] ++
    (propUsers.qsort (· < ·)).map ("  " ++ ·)
  IO.FS.writeFile "scratch/milne-zeropres/census.txt" ("\n".intercalate lines.toList ++ "\n")
  logInfo m!"census written: {lines.size} lines"

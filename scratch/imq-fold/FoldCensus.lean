import ZInQKernel.OneProof.Main

open Lean Elab Command Meta

/-! imq-fold census: in the constant closure of `ZInQ.OneProof.frozenTarget`, the structures with a field
`fowlerProp27PrintCanonical`, the declarations that read that field (use its projection), and the
declarations that use the proposition `HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical`. -/

def censusClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | some ci =>
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
    | none => pure ()
  return seen

/-- The head constant of the conclusion of a type `∀ …, C …`. -/
partial def conclHead (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHead b
  | _ => e.getAppFn.constName?

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some i => (mods[i.toNat]!).toString
    | none => "?"
  let fld := `fowlerProp27PrintCanonical
  let prop := `HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  let cl := censusClosure env `ZInQ.OneProof.frozenTarget
  let mut carriers : Array Name := #[]
  for c in cl do
    if isStructure env c then
      if (getStructureFields env c).contains fld then carriers := carriers.push c
  let carrierSet : NameSet := carriers.foldl (·.insert ·) {}
  let mut readers : Array String := #[]
  let mut propUsers : Array String := #[]
  for c in cl do
    let some ci := env.find? c | continue
    let used := ci.getUsedConstantsAsSet
    let projs := used.toArray.filter fun d => d.getPrefix != .anonymous && d.componentsRev.head? == some fld
      && carrierSet.contains d.getPrefix
    if !projs.isEmpty then
      let concl := conclHead ci.type
      let kind := match concl with
        | some h => if carrierSet.contains h then s!"conversion to carrier {h}" else s!"reader (concludes {h})"
        | none => "reader"
      readers := readers.push s!"{c} [{modOf c}] reads {projs.toList} : {kind}"
    if used.contains prop && !carrierSet.contains c && !(projs.size > 0) then
      propUsers := propUsers.push s!"{c} [{modOf c}]"
  let lines := #[s!"closure of frozenTarget: {cl.size} constants",
    s!"carriers ({carriers.size}):"] ++ (carriers.qsort (·.toString < ·.toString)).map (fun c => s!"  {c} [{modOf c}]") ++
    #[s!"declarations reading the field ({readers.size}):"] ++ (readers.qsort (· < ·)).map ("  " ++ ·) ++
    #[s!"other declarations using {prop} ({propUsers.size}):"] ++ (propUsers.qsort (· < ·)).map ("  " ++ ·)
  IO.FS.writeFile "scratch/imq-fold/census.txt" ("\n".intercalate lines.toList ++ "\n")
  logInfo m!"carriers {carriers.size}, readers {readers.size}, other users {propUsers.size}"

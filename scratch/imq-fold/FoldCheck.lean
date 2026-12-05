import ZInQKernel.OneProof.Main

open Lean Elab Command

/-! imq-fold after-check: the new generation `HDec.HSyn.OpenResearchLeaves91` has no field
`fowlerProp27PrintCanonical`; `ZInQ.OneProof.frozenTarget` takes it; the constant closure of
`frozenTarget` contains the proof `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` and no
`sorryAx`. Fails to compile if a check fails. -/

def foldCheckClosure (env : Environment) (root : Name) : NameSet := Id.run do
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

run_cmd do
  let env ← getEnv
  let gen := `HDec.HSyn.OpenResearchLeaves91
  unless isStructure env gen do throwError "{gen} is not a structure"
  let fields := getStructureFields env gen
  let old := getStructureFields env `HDec.HSyn.OpenResearchLeaves90
  if fields.contains `fowlerProp27PrintCanonical then throwError "the field is still in {gen}"
  unless fields.toList == old.toList.filter (· != `fowlerProp27PrintCanonical) do
    throwError "{gen} is not OpenResearchLeaves90 without the field"
  let some ft := env.find? `ZInQ.OneProof.frozenTarget | throwError "no frozenTarget"
  unless ft.type.getUsedConstants.contains gen do throwError "frozenTarget does not take {gen}"
  if ft.type.getUsedConstants.contains `HDec.HSyn.OpenResearchLeaves90 then
    throwError "frozenTarget still takes OpenResearchLeaves90"
  let cl := foldCheckClosure env `ZInQ.OneProof.frozenTarget
  unless cl.contains `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof do
    throwError "the proof is not in the closure"
  if cl.contains ``sorryAx then throwError "sorryAx in the closure"
  logInfo m!"OpenResearchLeaves91: {fields.size} fields (OpenResearchLeaves90: {old.size}); frozenTarget takes it; closure {cl.size} constants, with the proof and without sorryAx"

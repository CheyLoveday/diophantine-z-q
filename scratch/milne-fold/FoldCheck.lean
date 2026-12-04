import ZInQKernel.OneProof.Main

open Lean Elab Command

/-! milne-fold after-check: the new generation `HDec.HSyn.OpenResearchLeaves92` has none of the fields
`milneTorsionCount`, `milneProp207At3` and `milneProp207At5` and is `OpenResearchLeaves91` without them;
`ZInQ.OneProof.frozenTarget` takes it and not `OpenResearchLeaves91`; the constant closure of
`frozenTarget`, walked through types and values and stopping at held constants, contains the three proofs
`Y3Buzzard.Rem84.milneRem84_proof`, `Y3Buzzard.Prop207.milneProp207_three` and
`Y3Buzzard.Prop207.milneProp207_five`; and `frozenTarget`'s axioms are `propext`, `Classical.choice` and
`Quot.sound` (so no `sorryAx`).

The walk uses the module-based held test of `HeldCheck.lean` (defining module in the held set, or the
`ZInQ.Contrib.CloudB3RC53.CST` prefix). A held constant is counted and not entered: the walk takes no `find?`,
type or value of it (the `continue` below comes before the lookup). The axioms are read with `collectAxioms`,
which reports axiom names only. Fails to compile if a check fails. -/

namespace Y3Buzzard.MilneFold.FoldCheck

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
def foldCheckClosure (env : Environment) (root : Name) : NameSet × Nat := Id.run do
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

end Y3Buzzard.MilneFold.FoldCheck

open Y3Buzzard.MilneFold.FoldCheck in
run_cmd do
  let env ← getEnv
  let gen := `HDec.HSyn.OpenResearchLeaves92
  let removed : List Name := [`milneTorsionCount, `milneProp207At3, `milneProp207At5]
  unless isStructure env gen do throwError "{gen} is not a structure"
  let fields := getStructureFields env gen
  let old := getStructureFields env `HDec.HSyn.OpenResearchLeaves91
  for f in removed do
    if fields.contains f then throwError "the field {f} is still in {gen}"
    unless old.contains f do throwError "{f} is not a field of OpenResearchLeaves91"
  unless fields.toList == old.toList.filter (fun f => !removed.contains f) do
    throwError "{gen} is not OpenResearchLeaves91 without the three fields"
  let some ft := env.find? `ZInQ.OneProof.frozenTarget | throwError "no frozenTarget"
  unless ft.type.getUsedConstants.contains gen do throwError "frozenTarget does not take {gen}"
  if ft.type.getUsedConstants.contains `HDec.HSyn.OpenResearchLeaves91 then
    throwError "frozenTarget still takes OpenResearchLeaves91"
  let (cl, heldStops) := foldCheckClosure env `ZInQ.OneProof.frozenTarget
  for p in [`Y3Buzzard.Rem84.milneRem84_proof, `Y3Buzzard.Prop207.milneProp207_three,
      `Y3Buzzard.Prop207.milneProp207_five] do
    unless cl.contains p do throwError "the proof {p} is not in the closure"
  let axs ← collectAxioms `ZInQ.OneProof.frozenTarget
  let std3 : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  unless axs.all (std3.contains ·) do throwError "frozenTarget has axioms beyond the standard three: {axs}"
  if axs.contains ``sorryAx then throwError "sorryAx among frozenTarget's axioms"
  logInfo m!"OpenResearchLeaves92: {fields.size} fields (OpenResearchLeaves91: {old.size}); frozenTarget takes it; \
    closure walk (stopping at held constants): {cl.size} constants, {heldStops} held stops, with the three proofs; \
    axioms of frozenTarget: {(axs.qsort (·.toString < ·.toString)).toList}, no sorryAx"

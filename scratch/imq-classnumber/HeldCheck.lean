import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.FowlerRow

/-!
# Held-material check for the canonical Fowler row

When this file is compiled, an environment query checks that

1. the constant closure of `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` contains no
   constant declared in a held module and no constant whose name contains a held name;
2. the import closure of the vendored root
   `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.ClnImq2k.B4ClassNumber` contains no held
   module;
3. every held module in the import closure of `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.FowlerRow`
   is already in the import closure of `ZInQKernel.Contrib.OneProof.FowlerUnique`, the module that
   states the row, so the bridge reaches no held module (and no held constant) that the consumer of
   the row does not already reach.

A module is held when its name contains one of `heldModuleMarkers`; a constant is held when it is
declared in a held module or its name contains one of `heldConstMarkers`. The file fails to compile
if a check fails.
-/

open Lean Elab Command

namespace ZInQ.ImagQuadClassNumber.HeldCheck

/-- Substrings that mark a held module. -/
def heldModuleMarkers : Array String :=
  #["CloudW07", "CloudB3RC53.Prints", "CloudB3RC53.Transgression", "CloudB3RC53.KatoBridge",
    "CloudB3RC53.HeckePin", "ResidueTrace", "residueTrace", "ContCohomology.Transgression"]

/-- Substrings that mark a held constant name. -/
def heldConstMarkers : Array String := #["coreStringLength", "CoreStringLength"]

/-- Whether the string `s` contains one of `markers`. -/
def containsAny (markers : Array String) (s : String) : Bool :=
  markers.any fun m => (s.splitOn m).length > 1

/-- The import closure of `root` (including `root`), from the import graph of `env`. -/
def importClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let names := env.header.moduleNames
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:names.size] do
    index := index.insert names[i]! i
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    match index[m]? with
    | some i =>
      for imp in env.header.moduleData[i]!.imports do
        unless seen.contains imp.module do todo := todo.push imp.module
    | none => pure ()
  return seen

/-- The constants that `root` depends on, through types and values (including `root`). -/
def constantClosure (env : Environment) (root : Name) : NameSet := Id.run do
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
  let names := env.header.moduleNames
  -- 1. the constants of the discharging term
  let discharge := `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof
  let consts := constantClosure env discharge
  let mut heldUsed : Array Name := #[]
  for c in consts do
    let modHeld := match env.getModuleIdxFor? c with
      | some idx => containsAny heldModuleMarkers (names[idx.toNat]!).toString
      | none => false
    if modHeld || containsAny heldConstMarkers c.toString then heldUsed := heldUsed.push c
  -- 2. the vendored closure
  let vendored := importClosure env
    `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.ClnImq2k.B4ClassNumber
  let heldVendored := vendored.toArray.filter fun m => containsAny heldModuleMarkers m.toString
  -- 3. the bridge against the consumer
  let bridge := importClosure env `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.FowlerRow
  let consumer := importClosure env `ZInQKernel.Contrib.OneProof.FowlerUnique
  let heldBridge := bridge.toArray.filter fun m => containsAny heldModuleMarkers m.toString
  let heldConsumer := consumer.toArray.filter fun m => containsAny heldModuleMarkers m.toString
  let heldNew := heldBridge.filter fun m => !consumer.contains m
  logInfo m!"constants in the closure of {discharge}: {consts.size}; held constants used: \
    {heldUsed.size} {heldUsed.toList}"
  logInfo m!"modules in the vendored closure: {vendored.size}; held modules there: \
    {heldVendored.size} {heldVendored.toList}"
  logInfo m!"modules in the bridge closure: {bridge.size}, in the consumer closure: \
    {consumer.size}; held modules: bridge {heldBridge.size}, consumer {heldConsumer.size}, \
    reached only through the bridge {heldNew.size} {heldNew.toList}; held modules of the \
    consumer: {heldConsumer.toList}"
  unless heldUsed.isEmpty && heldVendored.isEmpty && heldNew.isEmpty do
    throwError "held-material check failed"

end ZInQ.ImagQuadClassNumber.HeldCheck

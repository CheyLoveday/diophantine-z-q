import ZInQKernel.Contrib.OneProof.MilneRem84
import ZInQKernel.Contrib.OneProof.MilneProp207
import ZInQKernel.Contrib.OneProof.AbelianProjective.Assembly

/-!
# Held-material check for the three Milne rows of the milne fold

The three proofs have exactly the types of the rows:

* `Y3Buzzard.Rem84.milneRem84_proof : Y3Buzzard.MilneRem84` (`milneTorsionCount`);
* `Y3Buzzard.Prop207.milneProp207_three : Y3Buzzard.MilneProp207 3` (`milneProp207At3`);
* `Y3Buzzard.Prop207.milneProp207_five : Y3Buzzard.MilneProp207 5` (`milneProp207At5`).

The held test is module-based (lane-kit rule of 2026-12-03): a constant is held when its defining module
(`Environment.getModuleIdxFor?`) is in the held set (`heldModule`), or its name has the prefix
`ZInQ.Contrib.CloudB3RC53.CST`. The held set: module names containing `CloudW07JacobiansCurves`,
`CloudB3RC53.Prints` (Prints*), `PrintsArith`, `KatoBridge`, `HeckePin`, `ResidueTrace` or `residueTrace` (the
residue-trace modules, by name), and every module whose last component is `Transgression`. Name substrings
(`nameMarkers`) are reported separately and are not a held test by themselves.

When this file is compiled, an environment query checks, per proof, with a walk through types and values
(constructors of inductives included) that stops at each held constant and does not enter it:

1. `milneProp207_three` and `milneProp207_five` reach no held constant;
2. `milneRem84_proof` reaches exactly the four held constants of `expectedRem84`:
   * `IsRegularLocalRing.isDomain`, `topologicalKrullDim.eq_1` and
     `AlgebraicGeometry.Scheme.Hom.finrank_eq_zero_of_isEmpty`, general lemmas whose defining module in the
     combined environment is a module of the vendored Jacobian library; each name is also declared by a named
     module of the vendored good-reduction library (`ZInQKernel.Contrib.CloudB3W16Torsion.Vendor`), checked in
     that module's own constant list;
   * `AlgebraicCurve.residueTraceCompletionCommute`, whose defining module is the good-reduction library's
     vendored module `w16ResidueTrace` (a residue-trace module by name);

   all four are reached only inside vendored proofs of the good-reduction library (the paths are printed). The
   integrator ruled this use acceptable on 2026-12-03 (the three duplicate names at 20:44Z, the residue-trace
   completion lemma at 21:14Z);
3. the watch list, pinned by the defining module and never by a name suffix (`IsRegularLocalRing.isDomain` defined in a
   `CloudW07JacobiansCurves` module; `instDecidableEqQbar` and `instDecidableEqPadic_zInQKernel` defined in a
   `PrintsArith` module): the multiplication rows reach none; the torsion count reaches only the
   `CloudW07JacobiansCurves` `IsRegularLocalRing.isDomain`, as in 2. Constants of the same shape defined elsewhere
   (such as Tau Ceti's `TauCeti.IsRegularLocalRing.isDomain`, not held) are listed with their defining modules;
4. every held module in the import closure of each proof module is already in the import closure of the modules
   of the existing chain that state its rows, with `FECPullback` (all imported by the existing consumer
   `ZInQKernel.Contrib.OneProof.AbelianProjective.Assembly`);
5. the import closure of the vendored theorem the torsion count applies contains no held module other than the
   two good-reduction modules of `AlgebraicCurve.residueTraceCompletionCommute`, and the import closure of the
   étale theorem's module contains none.

The file fails to compile if a check fails.
-/

open Lean Elab Command

example : Y3Buzzard.MilneRem84 := Y3Buzzard.Rem84.milneRem84_proof
example : Y3Buzzard.MilneProp207 3 := Y3Buzzard.Prop207.milneProp207_three
example : Y3Buzzard.MilneProp207 5 := Y3Buzzard.Prop207.milneProp207_five

#print axioms Y3Buzzard.Rem84.milneRem84_proof
#print axioms Y3Buzzard.Prop207.milneProp207_three
#print axioms Y3Buzzard.Prop207.milneProp207_five

namespace Y3Buzzard.MilneFold.HeldCheck

/-- Whether `pat` occurs in `s`. -/
def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- The held set of modules. -/
def heldModule (m : Name) : Bool :=
  let s := m.toString
  hasSub s "CloudW07JacobiansCurves" || hasSub s "CloudB3RC53.Prints" || hasSub s "PrintsArith" ||
  hasSub s "KatoBridge" || hasSub s "HeckePin" || hasSub s "ResidueTrace" || hasSub s "residueTrace" ||
  m.components.getLast? == some `Transgression

/-- Held constant names, by prefix. -/
def cstName (c : Name) : Bool := (`ZInQ.Contrib.CloudB3RC53.CST).isPrefixOf c

/-- Name substrings, reported separately (not a held test by themselves). -/
def nameMarkers : Array String := #["coreStringLength", "CoreStringLength"]

/-- The trailing `k` components of a name. -/
def lastComponents (c : Name) (k : Nat) : List Name :=
  let cs := c.components
  cs.drop (cs.length - k)

/-- Whether a name has the shape of a watch-list item: trailing components `IsRegularLocalRing.isDomain`, or last
component `instDecidableEqQbar` or `instDecidableEqPadic_zInQKernel`. -/
def watchShape (c : Name) : Bool :=
  lastComponents c 2 == [`IsRegularLocalRing, `isDomain] ||
  lastComponents c 1 == [`instDecidableEqQbar] || lastComponents c 1 == [`instDecidableEqPadic_zInQKernel]

/-- The watch list, pinned by the defining module (`Environment.getModuleIdxFor?`), never by a name suffix: a constant
of the shape `IsRegularLocalRing.isDomain` is on it iff its defining module is under
`ZInQKernel.Contrib.CloudW07JacobiansCurves` (Tau Ceti's `TauCeti.IsRegularLocalRing.isDomain` and W03's vendored
constant of that shape are not); a constant whose last component is `instDecidableEqQbar` or
`instDecidableEqPadic_zInQKernel` is on it iff its defining module is a `PrintsArith` module. -/
def isWatch (env : Environment) (c : Name) : Bool :=
  match (env.getModuleIdxFor? c).map (fun idx => env.header.moduleNames[idx.toNat]!) with
  | none => false
  | some m =>
    (lastComponents c 2 == [`IsRegularLocalRing, `isDomain] &&
      (`ZInQKernel.Contrib.CloudW07JacobiansCurves).isPrefixOf m) ||
    ((lastComponents c 1 == [`instDecidableEqQbar] || lastComponents c 1 == [`instDecidableEqPadic_zInQKernel]) &&
      hasSub m.toString "PrintsArith")

/-- Constants of a watch-list shape whose defining module is not the watched one; reported with their modules, not
checked. -/
def isWatchLookalike (env : Environment) (c : Name) : Bool :=
  !isWatch env c && watchShape c

/-- The three general lemmas the torsion count reaches whose defining module in the combined environment is in
the vendored Jacobian library, each with the vendored good-reduction module that also declares it. -/
def sharedLemmas : Array (Name × Name) :=
  #[(`IsRegularLocalRing.isDomain,
      `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_IsRegularLocalRing_isDomain),
    (`topologicalKrullDim.eq_1,
      `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le),
    (`AlgebraicGeometry.Scheme.Hom.finrank_eq_zero_of_isEmpty,
      `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_RelEffCartierDivSum)]

/-- The good-reduction library's vendored module of the residue-trace completion lemma. -/
def w16ResidueTrace : Name :=
  `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicCurve_residueTraceCompletionCommute

/-- The two good-reduction modules of that lemma (statement with solution, theorem). -/
def w16ResidueTraceModules : Array Name :=
  #[`ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.P2M.Sol.S_AlgebraicCurve_residueTraceCompletionCommute,
    w16ResidueTrace]

/-- The held constants the walk from the torsion count is expected to reach. -/
def expectedRem84 : Array Name :=
  (sharedLemmas.map (·.1)).push `AlgebraicCurve.residueTraceCompletionCommute

/-- Sort names by their string form. -/
def sortNames (a : Array Name) : Array Name := a.qsort (·.toString < ·.toString)

/-- The import closure of the modules `roots` (including them), from the import graph of `env`. -/
def importClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let names := env.header.moduleNames
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:names.size] do
    index := index.insert names[i]! i
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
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

/-- The defining module of `c` in `env`. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `current

/-- The module-based held test for constants. -/
def isHeld (env : Environment) (c : Name) : Bool :=
  cstName c || (match env.getModuleIdxFor? c with
    | some idx => heldModule env.header.moduleNames[idx.toNat]!
    | none => false)

/-- The constants a declaration uses: its type, its value, and the constructors of an inductive. -/
def usedConsts (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  let v := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  let k := match ci with
    | .inductInfo iv => iv.ctors.toArray
    | _ => #[]
  t ++ v ++ k

/-- A walk's results. -/
structure WalkResult where
  seen : NameSet
  held : Array Name
  nameHits : Array Name
  parent : Std.HashMap Name Name

/-- Breadth-first walk from `root` with parent pointers; stops at held constants (not entered); records
name-marker hits without stopping. -/
def walk (env : Environment) (root : Name) : WalkResult := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[root]
  let mut held : Array Name := #[]
  let mut nameHits : Array Name := #[]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    -- a held constant is recorded and not entered: the `continue` comes before any `find?`, type or value of it
    if isHeld env n then
      held := held.push n
      continue
    if nameMarkers.any (fun mk => hasSub n.toString mk) then nameHits := nameHits.push n
    match env.find? n with
    | none => pure ()
    | some ci =>
      for c in usedConsts ci do
        if !seen.contains c then
          seen := seen.insert c
          parent := parent.insert c n
          queue := queue.push c
  return { seen, held := sortNames held, nameHits := sortNames nameHits, parent }

/-- The path by which a walk reached `c`. -/
def pathTo (r : WalkResult) (c : Name) : List Name := Id.run do
  let mut path : List Name := [c]
  let mut cur := c
  let mut fuel : Nat := 400
  while fuel > 0 do
    fuel := fuel - 1
    match r.parent.get? cur with
    | none => break
    | some p =>
      path := p :: path
      cur := p
  return path

/-- The watch-list constants a walk reached. -/
def watchHits (env : Environment) (r : WalkResult) : Array Name :=
  sortNames (r.seen.toArray.filter (isWatch env))

/-- The look-alike constants a walk reached. -/
def lookalikeHits (env : Environment) (r : WalkResult) : Array Name :=
  sortNames (r.seen.toArray.filter (isWatchLookalike env))

/-- Whether the module `m` of `env` declares the constant `c` in its own constant list. -/
def moduleDeclares (env : Environment) (m c : Name) : Bool := Id.run do
  let names := env.header.moduleNames
  for i in [0:names.size] do
    if names[i]! == m then
      return env.header.moduleData[i]!.constNames.contains c
  return false

run_cmd do
  let env ← getEnv
  let mut ok := true
  -- 1. and 3. the two multiplication rows
  for root in #[`Y3Buzzard.Prop207.milneProp207_three, `Y3Buzzard.Prop207.milneProp207_five] do
    let r := walk env root
    let wh := watchHits env r
    let la := lookalikeHits env r
    logInfo m!"1. {root}: {r.seen.size} constants reached; held (module-based test): {r.held.size} \
      {r.held.toList}; name-marker hits: {r.nameHits.size}; watch list reached: {wh.size} {wh.toList}; \
      look-alike names reached (not on the watch list): {la.toList.map fun c => (c, moduleOf env c, isHeld env c)}"
    unless r.held.isEmpty && wh.isEmpty do ok := false
  -- 2. and 3. the torsion count
  let rem := `Y3Buzzard.Rem84.milneRem84_proof
  let r := walk env rem
  let wh := watchHits env r
  let la := lookalikeHits env r
  logInfo m!"2. {rem}: {r.seen.size} constants reached; held (module-based test): {r.held.size}; \
    name-marker hits: {r.nameHits.size}; watch list reached: {wh.size} {wh.toList}; look-alike names reached \
    (not on the watch list): {la.toList.map fun c => (c, moduleOf env c, isHeld env c)}"
  unless r.held.toList == (sortNames expectedRem84).toList do ok := false
  unless wh.toList == [`IsRegularLocalRing.isDomain] do ok := false
  for c in r.held do
    logInfo m!"   HELD {c} [defining module {moduleOf env c}]\n     path: {(pathTo r c).map fun n => (n, moduleOf env n)}"
  for (c, m) in sharedLemmas do
    let shared := moduleDeclares env m c
    logInfo m!"   {c} is also declared by {m}: {shared}"
    unless shared do ok := false
  let rtMod := moduleOf env `AlgebraicCurve.residueTraceCompletionCommute
  logInfo m!"   AlgebraicCurve.residueTraceCompletionCommute: defining module {rtMod}"
  unless rtMod == w16ResidueTrace do ok := false
  logInfo m!"   ruled acceptable by the integrator on 2026-12-03: the three duplicate names at 20:44Z (general \
    lemmas also declared by the good-reduction vendor modules, reached only inside its vendored proofs), the \
    residue-trace completion lemma at 21:14Z; recorded in the PR body (Held material)"
  -- 4. each proof module against the existing chain
  for (proofMod, chain) in
      #[(`ZInQKernel.Contrib.OneProof.MilneRem84,
          #[`ZInQKernel.Contrib.OneProof.BuzzardFrameRepTorsor5.Defs,
            `ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.FECPullback]),
        (`ZInQKernel.Contrib.OneProof.MilneProp207,
          #[`ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.TorsionRep,
            `ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.FECPullback])] do
    let pc := importClosure env #[proofMod]
    let cc := importClosure env chain
    let heldProof := pc.toArray.filter heldModule
    let heldChain := cc.toArray.filter heldModule
    let heldNew := sortNames (heldProof.filter fun m => !cc.contains m)
    logInfo m!"4. {proofMod}: {pc.size} modules, {heldProof.size} held; chain {chain.toList}: \
      {cc.size} modules, {heldChain.size} held; held modules reached only through the proof: \
      {heldNew.size} {heldNew.toList}"
    unless heldNew.isEmpty do ok := false
  -- 5. the vendored theorem and the étale theorem's module
  let w16Root :=
    `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
  for (root, allowed) in #[(w16Root, w16ResidueTraceModules),
      (`ZInQKernel.Contrib.MulEtale.Direct.AllBase, (#[] : Array Name))] do
    let vc := importClosure env #[root]
    let heldV := sortNames (vc.toArray.filter heldModule)
    logInfo m!"5. {root}: {vc.size} modules; held: {heldV.size} {heldV.toList}"
    unless heldV.toList == (sortNames allowed).toList do ok := false
  unless ok do throwError "held-material check failed"
  logInfo m!"held-material check passed"

end Y3Buzzard.MilneFold.HeldCheck

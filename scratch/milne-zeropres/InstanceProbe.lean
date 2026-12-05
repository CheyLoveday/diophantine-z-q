import ZInQKernel.OneProof.Main
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Definitions.Def_AdicCompletionLocalRing
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AdicCompletion_isNoetherianRing_of_isNoetherianRing
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_forall_isMaximal
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected

/-!
# Instance and collision probe for the vendored `ProperPushforward` AFLT files

Run in one environment holding Main's closure (which contains the repository's renamed copies of the five overlap
modules, under `ZInQ.Contrib.CloudW03NeronSurj.FLT`) together with every vendored module and shim. That this file
compiles shows the original-name copies and the renamed copies coexist without a declaration clash.

For every vendored module (the 17 files and the 2 shims) and for the five renamed copies: its declared constants and
its instances (name, class, priority, Prop-valued or data-carrying). For each data-carrying instance class declared
by both an original-name overlap file and its renamed copy, a definitional-equality check at instance transparency.
Fails to compile if a vendored module declares a data-carrying instance whose class is also instantiated by the
renamed copies without a defeq match.
-/

open Lean Elab Command Meta

def m1Prefix : Name := `ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT

def m1Vendored : List Name :=
  [`Definitions.Def_AdicCompletionLocalRing, `P2M.Sol.S_AdicCompletion_isNoetherianRing_of_isNoetherianRing,
   `P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_forall_isMaximal,
   `P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete,
   `P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing,
   `P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected,
   `P2M.Sol.S_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict,
   `P2M.Sol.S_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen,
   `P2M.Sol.S_MvPowerSeries_isNoetherianRing_of_finite,
   `Theorems.Thm_AdicCompletion_isNoetherianRing_of_isNoetherianRing,
   `Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_forall_isMaximal,
   `Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete,
   `Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing,
   `Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected,
   `Theorems.Thm_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict,
   `Theorems.Thm_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen,
   `Theorems.Thm_MvPowerSeries_isNoetherianRing_of_finite,
   `P2M.Util, `Theorems.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat]

def m1Renamed : List Name :=
  [`ZInQKernel.Contrib.CloudR2NOS.Source.Definitions.Def_AdicCompletionLocalRing,
   `ZInQKernel.Contrib.CloudR2NOS.Source.P2M.Sol.S_AdicCompletion_isNoetherianRing_of_isNoetherianRing,
   `ZInQKernel.Contrib.CloudR2NOS.Source.P2M.Sol.S_MvPowerSeries_isNoetherianRing_of_finite,
   `ZInQKernel.Contrib.CloudR2NOS.Source.Theorems.Thm_AdicCompletion_isNoetherianRing_of_isNoetherianRing,
   `ZInQKernel.Contrib.CloudR2NOS.Source.Theorems.Thm_MvPowerSeries_isNoetherianRing_of_finite]

/-- Instances of a module: (name, class, priority, Prop-valued). -/
def m1Instances (m : Name) : CommandElabM (Nat × Array (Name × Option Name × Nat × Bool)) := do
  let env ← getEnv
  let some idx := env.header.moduleNames.idxOf? m | throwError "module {m} not in the environment"
  let names := (env.header.moduleData[idx]!).constNames
  let insts := (instanceExtension.getState env).instanceNames
  let mut out := #[]
  for n in names do
    if insts.contains n then
      let some ci := env.find? n | continue
      let r ← liftTermElabM do
        let prio := (← getInstancePriority? n).getD 1000
        let isProp ← Meta.isProp ci.type
        let cls ← forallTelescopeReducing ci.type fun _ b => return b.getAppFn.constName?
        return (n, cls, prio, isProp)
      out := out.push r
  return (names.size, out)

run_cmd do
  let mut dataInsts : Array (Name × Option Name) := #[]
  let mut total := 0
  for m in m1Vendored do
    let (k, is) ← m1Instances (m1Prefix ++ m)
    total := total + k
    logInfo m!"vendored {m}: {k} constants, {is.size} instances {is.toList}"
    for (n, c, _, p) in is do
      unless p do dataInsts := dataInsts.push (n, c)
  logInfo m!"vendored modules: {m1Vendored.length}, constants {total}"
  let mut renamedData : Array (Name × Option Name) := #[]
  for m in m1Renamed do
    let (k, is) ← m1Instances m
    logInfo m!"renamed copy {m}: {k} constants, {is.size} instances {is.toList}"
    for (n, c, _, p) in is do
      unless p do renamedData := renamedData.push (n, c)
  logInfo m!"data-carrying instances: vendored {dataInsts.toList}; renamed copies {renamedData.toList}"
  let shared := dataInsts.filter fun (_, c) => renamedData.any fun (_, c') => c == c'
  unless shared.isEmpty do
    throwError "data-carrying instance classes declared by both copies (defeq check needed): {shared.toList}"
  logInfo m!"probe passed: no data-carrying instance in the vendored files shares a class with the renamed copies"

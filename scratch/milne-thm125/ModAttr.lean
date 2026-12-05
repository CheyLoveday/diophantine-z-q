import ZInQKernel.Contrib.TorsionDensity.MilneThm125
import ZInQKernel.OneProof.Main

/-! Module attribution, in the proof check's import order, of names the vendored Jacobian library and the vendored
good-reduction library both declare or realize (module lookups only; no type or value is read). -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for n in [`topologicalKrullDim.eq_1, `IsRegularLocalRing.isDomain,
            `AlgebraicGeometry.Scheme.Hom.finrank_eq_zero_of_isEmpty] do
    let m := match env.getModuleIdxFor? n with
      | some i => (env.header.moduleNames[i.toNat]!).toString
      | none => "(not in the environment, or realized here)"
    logInfo m!"{n}: {m}"

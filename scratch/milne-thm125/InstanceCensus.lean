import ZInQKernel.Contrib.AllContrib
import ZInQKernel.OneProof.Main
import ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_forall_mem_of_isClosed_of_forall_torsion_mem

/-!
Instance census and coexistence check for the `TorsionDensity` AFLT vendor (env query):
* this file imports the whole repository world (AllContrib + OneProof.Main) together with the vendored root, so it
  elaborates only if no vendored declaration clashes with an existing one (coexistence);
* every instance declared by a vendored module (`ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT.*`), with its
  class, priority, whether it is a Prop or carries data, and the head constant of the instance's target type and that
  constant's module (a data instance on a type from outside the vendor would be a diamond risk);
* the vendored modules present in the environment and their constant counts.
The held gate is applied before any lookup (none of the vendored modules is held).
-/

open Lean Elab Command Meta

def tdMod (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).toString
  | none => "_this_file"

run_cmd do
  let env ← getEnv
  let pre := "ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT."
  let mut counts : Std.HashMap String Nat := {}
  let mut insts : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    let m := tdMod env n
    if !m.startsWith pre then continue
    counts := counts.insert m (counts.getD m 0 + 1)
    if ← liftTermElabM (Meta.isInstance n) then insts := insts.push n
  let mods := (counts.toList.toArray.qsort (fun a b => a.1 < b.1)).toList
  logInfo m!"vendored modules in the environment: {mods.length}; constants: {mods.foldl (fun s p => s + p.2) 0}"
  for (m, c) in mods do
    logInfo m!"  {m}: {c}"
  logInfo m!"instances declared by vendored modules: {insts.size}"
  for n in insts.qsort (·.toString < ·.toString) do
    let some ci := env.find? n | continue
    let prio ← liftTermElabM (getInstancePriority? n)
    let info ← liftTermElabM <| forallTelescopeReducing ci.type fun _ body => do
      let isProp ← Meta.isProp body
      let cls := body.getAppFn.constName?.getD Name.anonymous
      let args := body.getAppArgs
      let heads := args.toList.filterMap fun a => a.getAppFn.constName?
      return (isProp, cls, heads)
    let (isProp, cls, heads) := info
    let headInfo := heads.map fun h => s!"{h} [{tdMod env h}]"
    logInfo m!"  {n} [{tdMod env n}]: class {cls}, priority {prio}, {if isProp then "Prop" else "DATA"}; argument heads: {headInfo}"

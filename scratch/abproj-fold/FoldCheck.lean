import ZInQKernel.OneProof.Main

/-! abproj-fold closure check: walks the constants used by `ZInQ.OneProof.frozenTarget` (types and
values, transitively) in the loaded environment and reports which of the named constants occur. No
file is read. -/

open Lean Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  let root := `ZInQ.OneProof.frozenTarget
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  seen := seen.insert root
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    match env.find? c with
    | some ci =>
      let used := (ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
      for u in used ++ ci.type.getUsedConstants do
        if !seen.contains u then
          seen := seen.insert u
          stack := stack.push u
    | none => pure ()
  logInfo m!"closure of frozenTarget: {seen.size} constants"
  let absent : List Name := [`Y3Buzzard.SmoothNormal.EGAIV17_5_7,
    `Y3Buzzard.SmoothNormal.RaynaudLNM119Normal,
    `Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud,
    `Y3Buzzard.SmoothNormal.locProjNormal_of_raynaud,
    `Y3Buzzard.SmoothNormal.isNormalNoeth_of_B1,
    `HDec.HSyn.OpenResearchLeaves89, `HDec.HSyn.OpenResearchLeaves88_vk_h,
    `HDec.HSyn.OpenResearchLeaves87_vk_h, `HDec.HSyn.OpenResearchLeaves83CMJ_vk,
    `sorryAx]
  let present : List Name := [`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final,
    `HDec.HSyn.OpenResearchLeaves90, `HDec.HSyn.sixContactMin_of_open112,
    `HDec.HSyn.OpenResearchLeaves88_vk_h_ab, `HDec.HSyn.OpenResearchLeaves87_vk_h_ab,
    `HDec.HSyn.OpenResearchLeaves83CMJ_vk_ab,
    `HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab,
    `HDec.HSyn.OpenResearchLeaves80CMJ_vk, `HDec.HSyn.sixContactMin_of_open101_cmj_vk,
    `Y3Buzzard.AbProj.zProp, `Y3Buzzard.AbProj.d1Prop_holds, `Y3Buzzard.AbProj.d2Prop_holds,
    `Y3Buzzard.AbProj.d3Prop_holds, `Y3Buzzard.AbProj.C1.c1Prop_holds,
    `Y3Buzzard.AbProj.c2Prop_holds, `Y3Buzzard.AbProj.c3Prop_holds,
    `Y3Buzzard.AbProj.gProp_holds]
  for n in absent do
    logInfo m!"{if seen.contains n then "PRESENT (unexpected)" else "absent (expected)"}: {n}"
  for n in present do
    logInfo m!"{if seen.contains n then "present (expected)" else "ABSENT (unexpected)"}: {n}"

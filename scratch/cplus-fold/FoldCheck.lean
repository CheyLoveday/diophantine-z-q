import ZInQKernel.OneProof.Main

/-! cplus-fold closure check: walks the constants used by `ZInQ.OneProof.frozenTarget` (types and
values, transitively) in the loaded environment and reports which of the named constants occur. No
file is read and no body is printed. -/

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
  let absent : List Name := [`ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a,
    `ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a,
    `ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae,
    `ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3,
    `ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2,
    `ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2,
    `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_es24,
    `ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_rows_es24,
    `ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_interfaces_curves,
    `ZInQ.Manuscript.PoleS12.HRankV1.carayolAbstract_holds,
    `sorryAx]
  let present : List Name := [`ZInQ.Manuscript.PoleS12.HRankV1.ES24,
    `ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform,
    `ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AllNNewformOfCurves,
    `ZInQ.Manuscript.PoleS12.HRankV1.allNNewformOfCurves_of_atkinLi,
    `ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_allN,
    `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus,
    `ZInQ.Manuscript.PoleS12.HRankV1.RouteC.LFunction_qtwist_ecurve_eq,
    `ZInQ.Manuscript.PoleS12.HRankV1.RouteC.curve_one_LFunction_even,
    `ZInQ.Manuscript.PoleS12.HRankTwist.GZThm73NonTorsionAtLevel]
  for n in absent do
    logInfo m!"{if seen.contains n then "PRESENT (unexpected)" else "absent (expected)"}: {n}"
  for n in present do
    logInfo m!"{if seen.contains n then "present (expected)" else "ABSENT (unexpected)"}: {n}"

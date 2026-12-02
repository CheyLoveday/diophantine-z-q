import ZInQKernel.OneProof.Main

/-! routec-fold closure check: walks the constants used by `ZInQ.OneProof.frozenTarget` (types and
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
  let absent : List Name := [`ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted,
    `ZInQ.Contrib.RC53Assist.BCDTPrint.BCDTThmAPrinted,
    `ZInQ.Manuscript.PoleS12.HRankV1.newformOfBCDT_holds,
    `ZInQ.Manuscript.PoleS12.HRankV1.newformOfBCDT_of_printed,
    `ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_rows,
    `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV,
    `ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_interfaces,
    `sorryAx]
  let present : List Name := [`ZInQ.Manuscript.PoleS12.HRankV1.ES24,
    `ZInQ.Manuscript.PoleS12.HRankV1.NewformOfCurves,
    `ZInQ.Manuscript.PoleS12.HRankV1.newformOfCurves_of_es24,
    `ZInQ.Manuscript.PoleS12.HRankV1.isModular_qtwist_ecurve,
    `ZInQ.Manuscript.PoleS12.HRankV1.RouteC.exists_cuspForm_twist,
    `ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_interfaces_curves,
    `ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_rows_es24,
    `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_es24,
    `ZInQ.Contrib.RC53Assist.NewformGlueG0.exists_newform_almost_all_prime_coeff]
  for n in absent do
    logInfo m!"{if seen.contains n then "PRESENT (unexpected)" else "absent (expected)"}: {n}"
  for n in present do
    logInfo m!"{if seen.contains n then "present (expected)" else "ABSENT (unexpected)"}: {n}"

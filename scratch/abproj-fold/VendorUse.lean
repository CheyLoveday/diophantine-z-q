import ZInQKernel.Contrib.OneProof.AbelianProjective.Assembly

/-! abproj-fold vendor-use census (names and modules only): every constant from the vendored
W07 / W16 / W02 libraries (held material) and from the main tree's vendored TauCeti library (not
held material) that a declaration of the `AbelianProjective` modules uses directly (in its type or
value). Computed from the loaded environment; no file is read. -/

open Lean Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => mods[i.toNat]!
    | none => `here
  let abp := `ZInQKernel.Contrib.OneProof.AbelianProjective
  let vendors : List (String × Name) :=
    [("W07", `ZInQKernel.Contrib.CloudW07JacobiansCurves),
     ("W16", `ZInQKernel.Contrib.CloudB3W16Torsion),
     ("W02", `ZInQKernel.Contrib.CloudW02Connectedness),
     ("TauCeti", `ZInQKernel.Contrib.TauCeti)]
  let mut used : Std.HashMap Name Name := {}
  let mut nDecl := 0
  for (n, ci) in env.constants.map₁.toList do
    if !abp.isPrefixOf (modOf n) then continue
    nDecl := nDecl + 1
    let cs := ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for c in cs do
      let m := modOf c
      if vendors.any (fun (_, p) => p.isPrefixOf m) then
        used := used.insert c m
  logInfo m!"AbelianProjective declarations scanned: {nDecl}; vendor constants used: {used.size}"
  for (tag, p) in vendors do
    let rows := (used.toList.filter (fun (_, m) => p.isPrefixOf m)).toArray.qsort
      (fun a b => toString a.2 ++ " " ++ toString a.1 < toString b.2 ++ " " ++ toString b.1)
    logInfo m!"{tag}: {rows.size} constants"
    for (c, m) in rows do
      logInfo m!"{tag} | {m} | {c}"

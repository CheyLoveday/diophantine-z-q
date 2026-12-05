import ZInQKernel.Contrib.AllContrib
import ZInQKernel.OneProof.Main

/-!
`milneThm125Pts` build, step 1: instance census of the 26 B06-closure modules that main has only as renamed copies
(W03 vendor / R2NOS source, declarations under `ZInQ.Contrib.CloudW03NeronSurj.FLT`). For every instance declared in
those copies: its name, class, priority, whether it carries data (its class is not a Prop), and whether its type
mentions a W03-namespace constant. An instance whose type mentions only shared (Mathlib or original-name) constants would
be duplicated under an original name by the new copy; a duplicate that carries data is a potential diamond.
The held gate (rule-24 kit form) is applied before any lookup.
-/

open Lean Elab Command Meta

namespace Census26

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).toString
  | none => "_this_file"

def hasSub (s p : String) : Bool := (s.splitOn p).length > 1

def cstComponents (n : Name) : Bool :=
  let cs := n.components
  let pat : List Name := [`ZInQ, `Contrib, `CloudB3RC53, `CST]
  (List.range cs.length).any fun i => (cs.drop i).take 4 == pat

def isHeld (env : Environment) (n : Name) : Bool :=
  let s := n.toString
  let sl := s.toLower.replace "_" ""
  let m := modOf env n
  let ml := m.toLower.replace "_" ""
  hasSub m "ZInQKernel.Contrib.CloudB3RC53.Prints" || hasSub m "PrintsArith" ||
  hasSub m "Transgression" || hasSub m "CloudW07JacobiansCurves" ||
  hasSub ml "katobridge" || hasSub ml "heckepin" || hasSub ml "residuetrace" ||
  cstComponents n || hasSub s "ZInQ.Contrib.CloudB3RC53.CST" || hasSub sl "residuetrace" ||
  hasSub sl "corestringlength" || hasSub sl "katobridge" || hasSub sl "heckepin"

def upstream26 : List String :=
  ["Definitions.Def_AlgebraicGeometry_NeronSpecialFibreRestriction",
   "Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange",
   "P2M.Sol.S_Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced",
   "P2M.Sol.S_AlgebraicGeometry_GeometricallyReduced_of_isReduced_of_perfectField",
   "P2M.Sol.S_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker",
   "P2M.Sol.S_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace",
   "P2M.Sol.S_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace",
   "P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_of_field",
   "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem",
   "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem",
   "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField",
   "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent",
   "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex",
   "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_smooth_of_geometricallyReduced_of_locallyOfFiniteType",
   "Theorems.Thm_Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced",
   "Theorems.Thm_AlgebraicGeometry_GeometricallyReduced_of_isReduced_of_perfectField",
   "Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker",
   "Theorems.Thm_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace",
   "Theorems.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace",
   "Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_of_field",
   "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem",
   "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem",
   "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField",
   "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent",
   "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex",
   "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_smooth_of_geometricallyReduced_of_locallyOfFiniteType"]

partial def conclHead (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHead b
  | _ => e.getAppFn.constName?

end Census26

open Census26 in
run_cmd do
  let env ← getEnv
  let prefixes : List String := ["ZInQKernel.Contrib.CloudR2NOS.Source.", "ZInQKernel.Contrib.CloudW03NeronSurj.Vendor."]
  let mut idxOf : Std.HashMap Nat String := {}
  let mut found : Std.HashSet String := {}
  let mods := env.header.moduleNames
  for i in [0:mods.size] do
    let s := mods[i]!.toString
    for p in prefixes do
      if s.startsWith p then
        let up := (s.drop p.length).toString
        if upstream26.contains up then
          idxOf := idxOf.insert i s
          found := found.insert up
  logInfo m!"renamed copies found in the environment: {idxOf.size} modules for {found.size} of 26 upstream modules; missing: {upstream26.filter fun u => !found.contains u}"
  let mut rows : Array MessageData := #[]
  let mut nInst : Nat := 0
  let mut nShared : Nat := 0
  let mut nSharedData : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let some m := idxOf.get? i.toNat | continue
    if isHeld env n then
      rows := rows.push m!"HELD {n} [{m}]"
      continue
    if !(isInstanceCore env n) then continue
    nInst := nInst + 1
    let prio ← liftCoreM <| getInstancePriority? n
    let cls := conclHead ci.type
    let isPropCls ← liftTermElabM <| Meta.isProp ci.type
    let w03 := ci.type.getUsedConstants.any fun c => hasSub c.toString "CloudW03NeronSurj"
    if !w03 then
      nShared := nShared + 1
      if !isPropCls then nSharedData := nSharedData + 1
    rows := rows.push m!"{n} [{m}] class {cls} prio {prio} {if isPropCls then "Prop" else "DATA"} {if w03 then "namespaced (mentions W03 constants)" else "SHARED types only"}"
  logInfo m!"instances in the 26 renamed copies: {nInst}; on shared types only: {nShared}; of these carrying data: {nSharedData}\n{MessageData.joinSep rows.toList "\n"}"

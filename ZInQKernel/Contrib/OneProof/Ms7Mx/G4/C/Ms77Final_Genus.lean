import ZInQKernel.Contrib.OneProof.Ms77Final.Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms77Final.Genus`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.GenusData
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical
/-- **The genus leaves of edition MS7.7** (definition): the fields of
`GenusData.GenusLeavesG4`, with `faltingsIsogeny` replaced by `faltingsKor2` and `tate1974Thm2`,
and `cmJ` replaced by `cmDict`. -/
structure GenusLeaves77G4 where
  /-- As `GenusLeavesG4.P`. -/
  P : ZInQ.Contrib.CloudB3RC53.Prints
  /-- As `GenusLeavesG4.shimuraEmbeddings`. -/
  shimuraEmbeddings : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational
  /-- As `GenusLeavesG4.carayolEulerFactors`. -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- As `GenusLeavesG4.faltingsRigidity`. -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- As `GenusLeavesG4.shimuraRational`. -/
  shimuraRational : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraThm1AtCurve
  /-- PRINT: Faltings 1983, Korollar 2, in scheme form, at every choice. -/
  faltingsKor2 : Ms7Mx.R3.Faltings1983Kor2SchemeQAll
  /-- PRINT: Tate 1974, Theorem 2, the print row `HRankTwist.Local.TateThm2`. -/
  tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
  /-- As `GenusLeavesG4.elkik`. -/
  elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N)
  /-- As `GenusLeavesG4.cmField`. -/
  cmField : ∀ (N : ℕ) [NeZero N], CMScope.CMFieldOfDefinitionScoped (X0Branch.model N)
  /-- The dictionary between CM lattices and CM elliptic curves. -/
  cmDict : Ms7Mx.R6b.CMLatticeDictionary

/-- **The genus leaves of the earlier editions from those of edition MS7.7** (PROVED):
`faltingsIsogeny` and `cmJ` are the proved consequences. -/
theorem GenusLeaves77G4.toGenusLeaves (L : GenusLeaves77G4) : GenusLeavesG4 where
  P := L.P
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  shimuraRational := L.shimuraRational
  faltingsIsogeny := Ms7Mx.R3.faltingsIsogeny_of_kor2SchemeAll L.faltingsKor2 L.tate1974Thm2
  elkik := L.elkik
  cmField := L.cmField
  cmJ := Ms7Mx.R6b.cmjInteger_of_dictionary L.cmDict

end ZInQ.Contrib.OneProof.Ms77Final

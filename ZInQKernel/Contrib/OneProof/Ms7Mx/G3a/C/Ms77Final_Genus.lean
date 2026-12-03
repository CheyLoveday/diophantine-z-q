import ZInQKernel.Contrib.OneProof.Ms77Final.Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms77Final.Genus`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.GenusData
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical
/-- **The genus leaves of edition MS7.7** (definition): the fields of
`GenusData.GenusLeavesG3`, with `faltingsIsogeny` replaced by `faltingsKor2` and `tate1974Thm2`,
and `cmJ` replaced by `cmDict`. -/
structure GenusLeaves77G3 where
  /-- As `GenusLeavesG3.P`. -/
  P : ZInQ.Contrib.CloudB3RC53.Prints
  /-- As `GenusLeavesG3.shimuraEmbeddings`. -/
  shimuraEmbeddings : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational
  /-- As `GenusLeavesG3.carayolEulerFactors`. -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- As `GenusLeavesG3.faltingsRigidity`. -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- As `GenusLeavesG3.shimuraRational`. -/
  shimuraRational : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraThm1AtCurve
  /-- PRINT: Faltings 1983, Korollar 2, in scheme form, at every choice. -/
  faltingsKor2 : Ms7Mx.R3.Faltings1983Kor2SchemeQAll
  /-- PRINT: Tate 1974, Theorem 2, the print row `HRankTwist.Local.TateThm2`. -/
  tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
  /-- As `GenusLeavesG3.elkik`. -/
  elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N)
  /-- As `GenusLeavesG3.cmField`. -/
  cmField : ∀ (N : ℕ) [NeZero N], CMScope.CMFieldOfDefinitionScoped (X0Branch.model N)
  /-- The dictionary between CM lattices and CM elliptic curves. -/
  cmDict : Ms7Mx.R6b.CMLatticeDictionary

/-- **The genus leaves of the earlier editions from those of edition MS7.7** (PROVED):
`faltingsIsogeny` and `cmJ` are the proved consequences. -/
theorem GenusLeaves77G3.toGenusLeaves (L : GenusLeaves77G3) : GenusLeavesG3 where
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

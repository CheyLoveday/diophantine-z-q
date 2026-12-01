import ZInQKernel.Contrib.OneProof.GenusData.Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.All
import ZInQKernel.Contrib.OneProof.Ms7Mx.R6b.CMj

/-!
# Theorem 5.3, edition MS7.7: the genus leaves with rows 10 and 13 re-sourced

`GenusLeaves77` is `GenusData.GenusLeaves` with two fields replaced by the inputs they are proved
from:

* `faltingsIsogeny` (Faltings 1983, Korollar 2, for elliptic curves over `ℚ`) is PROVED by
  `Ms7Mx.R3.faltingsIsogeny_of_kor2SchemeAll` from `faltingsKor2 : Faltings1983Kor2SchemeQAll`
  (Faltings 1983, Korollar 2, scheme form, at every choice) and `tate1974Thm2 : TateThm2` (Tate
  1974, Theorem 2);
* `cmJ` (the `j`-invariant of a CM lattice is an algebraic integer) is PROVED by
  `Ms7Mx.R6b.cmjInteger_of_dictionary` from `cmDict : CMLatticeDictionary` (the dictionary between
  CM lattices and CM elliptic curves).

Every other field is that of `GenusLeaves`, with the same type and the same source.

* **`GenusLeaves77`** (definition), **`GenusLeaves77.toGenusLeaves`** (PROVED).

Kinds: definition; PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.GenusData
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical

/-- **The genus leaves of edition MS7.7** (definition): the fields of
`GenusData.GenusLeaves`, with `faltingsIsogeny` replaced by `faltingsKor2` and `tate1974Thm2`,
and `cmJ` replaced by `cmDict`. -/
structure GenusLeaves77 where
  /-- As `GenusLeaves.P`. -/
  P : ZInQ.Contrib.CloudB3RC53.Prints
  /-- As `GenusLeaves.shimuraEmbeddings`. -/
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  /-- As `GenusLeaves.carayolEulerFactors`. -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- As `GenusLeaves.faltingsRigidity`. -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- As `GenusLeaves.shimuraRational`. -/
  shimuraRational : ZInQ.Contrib.RC53Assist.NewformPeriods.Shimura1973Thm1RationalGamma0
  /-- PRINT: Faltings 1983, Korollar 2, in scheme form, at every choice. -/
  faltingsKor2 : Ms7Mx.R3.Faltings1983Kor2SchemeQAll
  /-- PRINT: Tate 1974, Theorem 2, the print row `HRankTwist.Local.TateThm2`. -/
  tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
  /-- As `GenusLeaves.elkik`. -/
  elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N)
  /-- As `GenusLeaves.cmField`. -/
  cmField : ∀ (N : ℕ) [NeZero N], CMScope.CMFieldOfDefinitionScoped (X0Branch.model N)
  /-- The dictionary between CM lattices and CM elliptic curves. -/
  cmDict : Ms7Mx.R6b.CMLatticeDictionary
  /-- As `GenusLeaves.latticeNoCM`. -/
  latticeNoCM : LatticeMultiplierNoCM

/-- **The genus leaves of the earlier editions from those of edition MS7.7** (PROVED):
`faltingsIsogeny` and `cmJ` are the proved consequences. -/
theorem GenusLeaves77.toGenusLeaves (L : GenusLeaves77) : GenusLeaves where
  P := L.P
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  shimuraRational := L.shimuraRational
  faltingsIsogeny := Ms7Mx.R3.faltingsIsogeny_of_kor2SchemeAll L.faltingsKor2 L.tate1974Thm2
  elkik := L.elkik
  cmField := L.cmField
  cmJ := Ms7Mx.R6b.cmjInteger_of_dictionary L.cmDict
  latticeNoCM := L.latticeNoCM

end ZInQ.Contrib.OneProof.Ms77Final

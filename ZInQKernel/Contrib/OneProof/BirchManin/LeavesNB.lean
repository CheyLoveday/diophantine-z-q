import ZInQKernel.Contrib.OneProof.BirchManin.Normalization
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms77Final_Genus

/-!
# The data of `E₁` from the narrowed genus leaves

`curveDataOneNB`, `newformMatchOneNB`: the curve data of `E₁` and its matching newform from
`GenusData.GenusLeavesNB`, by the route of `curveDataNB` at `ℓ = 1` (modularity of `E₁` from
`BCNB.PrintsNB.oddModular` at `c = 1`). Fields of `GenusLeavesNB` used: `P` (through
`BCNB.PrintsNB.oddModular` only, which reads the route C row `es24`), `shimuraEmbeddings`,
`shimuraRational`, `faltingsIsogeny`, `carayolEulerFactors`, `faltingsRigidity`, and `modularNewform` (a theorem on the leaves).
Provenance (c).
-/

noncomputable section

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.RC53Assist.NewformGlueG0 ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent
open ZInQ.Contrib.RC53Assist.NewformPeriods ZInQ.Contrib.OneProof.Ms7Mx.G3a

namespace ZInQ.Manuscript.RC.BirchManin

theorem isModular_ecurve_one_NB (L : GenusData.GenusLeavesNB) :
    ZInQ.Manuscript.PoleS12.IsModular (Ecurve 1) := by
  simpa [Ecurve] using L.P.oddModular 1 one_ne_zero odd_one

theorem nonempty_curveDataOneNB (L : GenusData.GenusLeavesNB) :
    Nonempty (GenusData.CurveData 1) := by
  obtain ⟨-, f, hf⟩ := ModularWeil.exists_form_at_newformLevel _ (isModular_ecurve_one_NB L)
  obtain ⟨Lat, hLat⟩ := Gz34Instance.curve_lattice one_pos
  obtain ⟨κ, hκ⟩ := newformPeriodsAt_of_someLevelAt (someLevelAt_curve L.shimuraRational
    L.faltingsIsogeny (newformOfModularCurveGlue_of_matching L.shimuraEmbeddings
      L.carayolEulerFactors L.faltingsRigidity)
    ZInQ.Contrib.RC53Assist.NewformPeriodsG1.parametrizationPeriodsGlue_holds
    ZInQ.Contrib.RC53Assist.NewformGlues.isogenyLatticeGlue_proved one_pos)
    (Gz34Instance.curve_elliptic one_pos) f hf Lat hLat
  exact ⟨⟨f, hf, Lat, hLat, κ, hκ⟩⟩

/-- The curve data of `E₁` from the narrowed genus leaves (a choice). -/
def curveDataOneNB (L : GenusData.GenusLeavesNB) : GenusData.CurveData 1 :=
  Classical.choice (nonempty_curveDataOneNB L)

theorem newformMatchOneNB (L : GenusData.GenusLeavesNB) : NewformMatch (curveDataOneNB L) := by
  have : (Ecurve 1).IsElliptic := Gz34Instance.curve_elliptic one_pos
  have : NeZero (newformLevel (Ecurve 1)) :=
    ⟨(ModularWeil.exists_form_at_newformLevel _ (isModular_ecurve_one_NB L)).1.ne'⟩
  exact ⟨this, ElkikMD.curveNewform_eq_assemblyFormNB (GenusData.GenusLeavesNB.modularNewform L)
    (curveDataOneNB L).f (curveDataOneNB L).hf⟩

end ZInQ.Manuscript.RC.BirchManin

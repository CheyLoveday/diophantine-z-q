import ZInQKernel.Contrib.OneProof.RC.Visibility.Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Visibility.Genus`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
  TauCeti.ClassFieldTheory
namespace ZInQ.Manuscript.RC.Visibility

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Contrib.CloudB3RC53.CST

section Clauses

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2}
  {Lat : PeriodPair} {κ : ℂ} {hstar : ℤ}
/-- **PROVED from PRINT + GLUE (tex 9439–9441).** The genus point of a genus datum of an odd-sign
`D` in the prepared filter that is not a simple zero is torsion. Inputs: `Prints` (Cai–Shu–Tian),
batch 3's GLUE `ArtinFactorization`. -/
theorem genusPoint_isOfFinAddOrderNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hLat : IsLatticeOf E Lat) (hNC : IsNonCMLattice Lat)
    (hκ : IsParamScale (newformLevel E) f Lat κ) (hgp : GenusPartner E hstar) {Dd : ℤ}
    (hprep : Prepared E hstar Dd) (hsign : RootNumber (qtwist E Dd) (-1))
    (hnot : ¬ AnalyticRank (qtwist E Dd) 1)
    (dat : HeegnerDatum E f Lat κ (Dd * hstar) 1 hstar) :
    letI := dat.field
    letI := dat.nf
    letI := dat.nz
    letI := Classical.decEq (ringClassField (conductorOrder dat.K 1))
    IsOfFinAddOrder (heegnerSum E dat.χ dat.y) := by
  obtain ⟨C, hC0, hC⟩ := cst_formulaNB P E f hf Lat hLat hNC κ hκ
  exact (letI := dat.field; letI := dat.nf; letI := dat.nz
    genus_torsion hArtin hC0 hC hgp hprep hsign hnot dat.K rfl dat.finrank_two dat.totallyComplex
      dat.disc dat.χ dat.quad dat.prim dat.A dat.B dat.C dat.form dat.ι dat.y dat.hy)

/-- **PROVED (tex 9439–9444): the torsion clause.** For `D` in the prepared filter with odd sign that
is not a simple zero, `2^{M_θ} ∣ λ_θ(D)` at every stage. -/
theorem lamOf_torsionNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hLat : IsLatticeOf E Lat) (hNC : IsNonCMLattice Lat)
    (hκ : IsParamScale (newformLevel E) f Lat κ) (hgp : GenusPartner E hstar)
    (Mθ : ℕ → ℕ) {L : ℕ}
    (selG : (h : ℤ) → Option (HeegnerDatum E f Lat κ (h * hstar) 1 hstar))
    (ev : StageKummer E f Lat κ hstar Mθ)
    (hL : MultiplierKillsNativeTorsion E f Lat κ hstar L) {Dd : ℤ}
    (hprep : Prepared E hstar Dd) (hsign : RootNumber (qtwist E Dd) (-1))
    (hnot : ¬ AnalyticRank (qtwist E Dd) 1) (θ : ℕ) :
    (2 : ℤ) ^ Mθ θ ∣ lamOf Mθ L selG ev θ Dd := by
  unfold lamOf
  cases hsel : selG Dd with
  | none => exact dvd_zero _
  | some dat =>
    have h0 := (letI := dat.field; letI := dat.nf; letI := dat.nz
      kummerLift_eq_zero_of_torsion E dat.χ dat.quad.1 dat.y (ev θ Dd dat) (hL.2 Dd dat)
        (genusPoint_isOfFinAddOrderNB P hArtin hf hLat hNC hκ hgp hprep hsign hnot dat))
    dsimp only
    rw [h0]
    exact dvd_zero _

end Clauses

end ZInQ.Manuscript.RC.Visibility

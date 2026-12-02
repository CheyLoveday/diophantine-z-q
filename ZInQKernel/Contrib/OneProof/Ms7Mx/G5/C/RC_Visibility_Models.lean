import ZInQKernel.Contrib.OneProof.RC.Visibility.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Genus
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Visibility.Models`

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

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Contrib.CloudB3RC53.CST

/-- **`VisibilityInputs D` (PROVED)** from the inputs of `visibilityInputs_of_genuineNB`, with (O.7)
replaced by the theta side (`ThetaSide`, the named input for the theta-form construction) and the
comparison argument at every admissible `(θ, D)` for `λ = lamOf` (`ComparisonCore`; its field
`reduction` can be supplied by `lamOf_reduction` from the pointwise Cornut–Jetchev identity). -/
theorem visibilityInputs_of_modelsNB {ℓ : ℕ} (D : RCData ℓ) [(Ecurve ℓ).IsElliptic]
    (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2}
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ))
    {Lat : PeriodPair} (hLat : IsLatticeOf (Ecurve ℓ) Lat) (hNC : IsNonCMLattice Lat) {κ : ℂ}
    (hκ : IsParamScale (newformLevel (Ecurve ℓ)) f Lat κ)
    (hgp : GenusPartner (Ecurve ℓ) D.hstar)
    (selG : (h : ℤ) → Option (HeegnerDatum (Ecurve ℓ) f Lat κ (h * D.hstar) 1 D.hstar))
    (hjgen : ∀ θ : ℕ, ∀ Dd : ℤ, D.admissible θ Dd →
      D.jgen Dd = jgenOf (Ecurve ℓ) f Lat κ D.hstar selG Dd)
    {L : ℕ} (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) f Lat κ D.hstar L)
    (ev : StageKummer (Ecurve ℓ) f Lat κ D.hstar D.Mθ)
    (hprep : AdmissiblePrepared D) (hsign : AdmissibleOddSign D) (ω : ℕ)
    {O : Type*} [CommRing O] (T : ThetaSide D O)
    (hcore : ∀ θ Dd, D.admissible θ Dd →
      ComparisonCore (T.S θ) (D.Mθ θ) (-D.hstar) Dd ω (lamOf D.Mθ L selG ev θ Dd) (T.ζ θ Dd)) :
    VisibilityInputs D :=
  visibilityInputs_of_genuineNB D P hArtin hf hLat hNC hκ hgp selG hjgen hL ev hprep hsign ω
    (thetaComparison_of_core T _ ω hcore)

end ZInQ.Manuscript.RC.Visibility

import ZInQKernel.Contrib.OneProof.RC.CMScope.Selector
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CMScope_Values
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Image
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.CMScope.Selector`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.CMScope

open Gz34Instance PreparedParam
/-- The existing inputs of the genus assembly that do not depend on either
index function, together with the inputs of the fixed-scale parametrization.
The CM field proof is shared with the Heegner anchor. -/
structure ParamInputsNB {ℓ : ℕ} (W₀ : WData ℓ) where
  P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB
  hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ
  f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
    Subgroup (GL (Fin 2) ℝ)) 2
  hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)
  Lat : PeriodPair
  hLat : IsLatticeOf (Ecurve ℓ) Lat
  hNC : IsNonCMLattice Lat
  κ : ℂ
  hκ : IsParamScale (newformLevel (Ecurve ℓ)) f Lat κ
  hr : ∃ c : ℚ, (c : ℂ) = κ
  hCMField : letI : NeZero (newformLevel (Ecurve ℓ)) := ⟨(curve_formNB P hℓ).1.ne'⟩
    CMFieldOfDefinitionScoped (X0Branch.model (newformLevel (Ecurve ℓ)))
  N : Even.CentralNormalization (Ecurve ℓ)
  hN : N.Lstar = W₀.Lstar
  hElkikMD : ∃ q : ℚ, q ≠ 0 ∧ (q : ℂ) = Lstar (Ecurve ℓ) Lat W₀.hstar
  hpartner : IsGenusPartner ℓ W₀.hstar
  hlevel0 : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ S0 ℓ
  hS : SupportSpec W₀
  hprepared : PreparedSpec W₀
  hstarS : ∀ p ∈ W₀.hstar.natAbs.primeFactors, p ∈ W₀.S
  hpreparedLoc : ∀ h, W₀.prepared h →
    ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → SquareAt p h
  hk0 : W₀.kfin < 0
  hksq : Squarefree W₀.kfin
  hk4 : W₀.kfin % 4 = 1
  hk2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → UnitSquareAt p W₀.kfin
  hkcop : IsCoprime W₀.kfin W₀.hstar

abbrev genusValuesNB {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNB W₀) :=
  genus_valuesNB (W := W₀) a.P a.hℓ a.hf a.hLat a.hκ a.hr a.hCMField a.hpartner a.hlevel0

abbrev ringValuesNB {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNB W₀) :=
  ring_valuesNB (s := W₀.hstar) a.P a.hℓ a.hf a.hLat a.hκ a.hr a.hCMField

/-- Keep the interface data and define its two index functions from the
separate conductor-one and companion selectors. -/
def withParamIndicesNB {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNB W₀) : WData ℓ :=
  { W₀ with
    jgen := jgenOf (Ecurve ℓ) a.f a.Lat a.κ W₀.hstar
      (selectGenus (curve_formNB a.P a.hℓ).1 (genusPartner_of_support a.hpartner a.hlevel0)
        (genusValuesNB a))
    jrc := jrcOf (Ecurve ℓ) a.f a.Lat a.κ (selectRing (curve_formNB a.P a.hℓ).1 (ringValuesNB a)) }

/-- Build the genus instance with its two algebraic value families supplied
by ParamJoin and both index equations by reflexivity. -/
def genusInstanceNB {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNB W₀) :
    GenusOddInstance (withParamIndicesNB a) :=
  instanceOfParamValuesNB a.P a.hℓ a.hf a.hLat a.hNC a.hκ a.N a.hN a.hElkikMD
    a.hpartner a.hlevel0 a.hS a.hprepared a.hstarS a.hpreparedLoc
    (genusValuesNB a) (ringValuesNB a) rfl rfl a.hk0 a.hksq a.hk4 a.hk2N a.hkcop

open O7Residual O7Assemble O7Actual O7Orbits PicardFibers Eichler Adelic ThetaJoin ThetaClose PMGeometry

end ZInQ.Manuscript.RC.CMScope

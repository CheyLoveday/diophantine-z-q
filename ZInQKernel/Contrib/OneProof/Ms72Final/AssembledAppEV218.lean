import ZInQKernel.Contrib.OneProof.Ms72Final.Final
import ZInQKernel.Contrib.OneProof.Ms7E1.AssembledV218

/-!
# Theorem 5.3, edition MS7.2, with the assembled App E inputs (App E version 2.18)

The MS7.2 theorem `restrictedConverseGenuine_of_leavesMS72` with its App E field `h3` ((3.2) at the pinned
level `3ℓ`) supplied by the version 2.18 App E headline `evenScalar32_Ecurve_v218`, through
`Ms7E1.evenScalar32_three_of_assembledV218`. The other leaves are taken as a function `mkL` of `h3`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms72Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms7Final
open ZInQ.Contrib.OneProof.Ms71Final
open ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1 (AssembledInputsV218 evenScalar32_three_of_assembledV218)

/-- **Theorem 5.3 with the assembled App E inputs, edition MS7.2, App E version 2.18** (PROVED): the binders of
`restrictedConverseGenuine_of_leavesMS72`, with the leaves `L` given as `mkL h3` and `h3` supplied by the
version 2.18 App E theorem at `N := 3ℓ` (`A : AssembledInputsV218 C₀`). -/
theorem restrictedConverseGenuine_of_leavesMS72AssembledV218 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hHF : Ms7HK.HasseFrobeniusQuadratic)
    (hTI : TateRepIntertwining) (hFNS : Ms7HK.FrobNonScalarPrime)
    (core : EmptyChain.CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv core Θ) (hε : UnitFinal Lv core Θ)
    (gen : Ms7E9.CoreGenuine9 core)
    (pins : SetupPins3G Lv (EmptyChain.coordBase6 core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (A : AssembledInputsV218 C₀)
    (mkL : (∀ (ℓ : ℕ) (hadm : Adm ℓ), ZInQ.Manuscript.RC.Even.EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)) →
      RCLeavesMS71 Lv hWN hW hR (EmptyChain.coordBase6 core) C₀ T Θ pins serre milne
      iwasawa (eichlerShimuraReduction_of_intertwining hHF hTI hFNS)
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R core
          (D := pinLstarG (thetaAt Lv (EmptyChain.coordBase6 core) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining hHF hTI hFNS))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS72 Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa hHF hTI hFNS core Θ hP hε
    gen pins hTa (mkL (fun ℓ hadm => evenScalar32_three_of_assembledV218 A ℓ hadm))

end ZInQ.Contrib.OneProof.Ms72Final

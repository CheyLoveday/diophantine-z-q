import ZInQKernel.Contrib.OneProof.Ms71Final.Final
import ZInQKernel.Contrib.OneProof.Ms72Final.Intertwining

/-!
# Theorem 5.3, edition MS7.2: the Tate-representation glue narrowed to the intertwining

The theorem of edition MS7.1 with one change of input. MS7.1 asked the glue statement
`Ms7HK.TateSpecializationFrob` (a Frobenius-equivariant isomorphism `T₂E ≃ T₂Ẽ_v` at an odd good
prime). Here it is replaced by `Ms72Final.TateRepIntertwining`: the Tate representation
`tateRep E 2` is isomorphic to `T₂(E(ℚ̄))`, `ℚ̄ = AlgebraicClosure ℚ`, compatibly with the action of
every `h`. The rest of the route is PROVED:

* the place and the `x ↦ x^r` action of a Frobenius `h` (`FrobPlace.frobClause`, Chebotarev glue);
* integrality, reduction and the Frobenius-equivariant `T₂(E(ℚ̄)) ≃ T₂((E mod r)(𝔽̄_r))`, built
  from the points of `E` alone (`Ms7TS.exists_tateEquiv_frob_rat`);
* the model choice `#(E mod r)(𝔽_r) = #Ẽ_v(κ_v)` and the leaves
  (`Ms7HK.eichlerShimuraReduction_of_interface`, through
  `Ms72Final.eichlerShimuraReduction_of_intertwining`).

The print `HasseFrobeniusQuadratic` (Hasse III, 1936, pp. 202–208) and the glue
`FrobNonScalarPrime` are unchanged; the `2ⁿ`-torsion count is PROVED (`Ms7HK.katzMazurEtale`).
Every other binder and every field of the leaves `Ms71Final.RCLeavesMS71` is unchanged.

* **`restrictedConverseGenuine_of_leavesMS72`** (PROVED).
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

/-- **Theorem 5.3, edition MS7.2** (PROVED): `Ms71Final.restrictedConverseGenuine_of_leavesMS71`'s
route, with `hES := eichlerShimuraReduction_of_intertwining hHF hTI hFNS`. The binders are those of
MS7.1 with `hTS : TateSpecializationFrob` replaced by `hTI : TateRepIntertwining`; the leaves are
`RCLeavesMS71`. -/
theorem restrictedConverseGenuine_of_leavesMS72 (Lv : GenusLeaves)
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
    (L : RCLeavesMS71 Lv hWN hW hR (EmptyChain.coordBase6 core) C₀ T Θ pins serre milne
      iwasawa (eichlerShimuraReduction_of_intertwining hHF hTI hFNS)
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R core
          (D := pinLstarG (thetaAt Lv (EmptyChain.coordBase6 core) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining hHF hTI hFNS))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS7 Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa
    (eichlerShimuraReduction_of_intertwining hHF hTI hFNS) core
    Θ hP hε gen pins hTa L.toMS7

end ZInQ.Contrib.OneProof.Ms72Final

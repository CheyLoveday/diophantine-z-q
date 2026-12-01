import ZInQKernel.Contrib.OneProof.Ms77Final.Book
import ZInQKernel.Contrib.OneProof.Ms77Final.Genus
import ZInQKernel.Contrib.OneProof.Ms77Final.Core
import ZInQKernel.Contrib.OneProof.Ms77Final.Leaves
import ZInQKernel.Contrib.OneProof.Ms76Final.WithE9
import ZInQKernel.Contrib.OneProof.Ms76Sat.TateRep
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.HasseFrob

/-!
# Theorem 5.3, edition MS7.7, first part (variant)

The theorem `Ms76Final.restrictedConverseGenuine_of_leavesMS76WithE9`, with these binders folded:

* `𝒜`, `h5`, `hπ`: one Prop row `hA : ∃ 𝒜, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5` (the binders are read
  only inside proofs of Props);
* `hTI`: PROVED (`Ms76Sat.tateRepIntertwining_proved`);
* `hHF`, `hFNS`: PROVED (`Ms7Mx.R17.hasseFrobeniusQuadratic_proved`,
  `Ms7Mx.R17.frobNonScalarPrime_proved`);
* `B : CalibrationBookPropsMS76`: four book inputs `CalibrationBookPropsU4` and the Poitou–Tate
  tail row `hPT` (`nekovarCompactLocality` PROVED from them);
* `Lv`: `GenusLeaves77` (rows 10 and 13 from their prints);
* `K`: `CoreInputsMS77` (the moving-primes split PROVED);
* `L`: `RCLeavesMS77` (Carayol's Théorème (A) from the print `hD : DDTThm31ae`).

Every other binder is that of the theorem of edition MS7.6.1, at the folded inputs.

* **`restrictedConverseGenuine_of_leavesMS77`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74)
open ZInQ.Contrib.OneProof.Ms75Final (coreMS75)

/-- **Theorem 5.3, edition MS7.7, first part** (PROVED): the theorem of edition MS7.6.1
(`Ms76Final.restrictedConverseGenuine_of_leavesMS76WithE9`) at the folded inputs. -/
theorem restrictedConverseGenuine_of_leavesMS77 (Lv : GenusLeaves77)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : CalibrationBookPropsU4)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (K : CoreInputsMS77 D₀ (kSelectionG C₀ T) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.bcdt (hM3 Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv.toGenusLeaves (EmptyChain.coordBase6
        (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toE9.toCore)) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv.toGenusLeaves
      (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toE9.toCore) Θ)
    (hε : UnitFinal Lv.toGenusLeaves (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toE9.toCore) Θ)
    (pins : SetupPins74 Lv.toGenusLeaves
      (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toE9.toCore)) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS77 Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toE9.toCore)) C₀ T Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toE9.toCore)
          (D := pinLstarG (thetaAt Lv.toGenusLeaves (EmptyChain.coordBase6
            (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toE9.toCore)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  hA.elim fun 𝒜 h𝒜 =>
    Ms76Final.restrictedConverseGenuine_of_leavesMS76WithE9 Lv.toGenusLeaves hWN hW hR 𝒜 h𝒜.2
      h𝒜.1 C₀ T D₀ serre q21 q23 q28 jw nsw Ms7Mx.R17.hasseFrobeniusQuadratic_proved
      Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved rloc rglob p51
      (B.toMS76 hPT rloc q23) K.toE9 Θ hP hε pins hTa L.toMS75

end ZInQ.Contrib.OneProof.Ms77Final

import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.Witness
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.SigmaB

/-!
# Theorem 5.3, the manuscript rows: fit of the orientation and the exclusion at the headline

The binders `T`, `hTa` and `K` of `Ms78Final.restrictedConverseGenuine_of_leavesMS78N` filled by
`torsionExclusion`, `torsionExclusion_subset_avoidSet` and `Kq.toMS77G` for inputs
`Kq : CoreInputsMS77GQ …` without the orientation `σB` (`coreSigmaB`, PROVED count); every other
binder stays a binder.

* fit `example` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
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
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77 CalibrationBookPropsU4)

/-- **Fit with the headline `restrictedConverseGenuine_of_leavesMS78N`** (PROVED): the binders
`T`, `hTa` and `K` filled by the exclusion witnesses and the inputs without the orientation. -/
example (Lv : GenusLeaves77) (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ))
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26) (rloc : MilneLocalFiniteness)
    (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : CalibrationBookPropsU4)
    (Kq : CoreInputsMS77GQ D₀ (kSelectionG C₀ torsionExclusion) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.bcdt (hM3 Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob) :=
  Ms78Final.restrictedConverseGenuine_of_leavesMS78N (Lv := Lv) (C₀ := C₀) (T := torsionExclusion)
    (D₀ := D₀) (serre := serre) (q21 := q21) (q23 := q23) (q28 := q28) (rloc := rloc)
    (rglob := rglob) (p51 := p51) (B := B) (K := Kq.toMS77G)
    (hTa := torsionExclusion_subset_avoidSet)

end ZInQ.Contrib.OneProof.Ms7Mx.MQ

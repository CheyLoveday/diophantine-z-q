import ZInQKernel.Contrib.OneProof.Ms3AppE.RealTors
import ZInQKernel.Contrib.OneProof.Ms3AppE.Twist

/-!
# `AppEGenuineInputs` with the fields `twist` and `realTors` discharged

The fields `twist` and `realTors` of `AppEGenuineInputs` are supplied by `twist_proof_of_leaf`
(printed leaf `ModularityContinuation` and isolated gap `TwistEulerHalfPlane E N`) and
`realTors_proof_of_two_torsion` (printed leaves `SilvermanAT_V_2_3_1`, `SilvermanAEC_III_6_4b`,
the manuscript's hypothesis `E[2](ℚ) ≅ (ℤ/2)²`, tex 7368–7369, and the field `fullTorsion`).
Every other field is passed through unchanged.

Kinds: a definition and a PROVED theorem.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.LambdaCoef

/-- **`AppEGenuineInputs` from the remaining fields**, with `twist` and `realTors` proved. -/
def appEInputsOfLeaves {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (hN : N ≠ 0)
    {L : CentralNormalization E} (hV : SilvermanAT_V_2_3_1) (hIII : SilvermanAEC_III_6_4b)
    (hM : ModularityContinuation) (hEu : TwistEulerHalfPlane E N)
    (h2 : Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) ≃+ ZMod 2 × ZMod 2))
    (P : KatoRetainedPrint E N) (recip : KatoRecipCentral P) (D : FEData E N)
    (fullTorsion : ∀ fam : BinaryFamily N, HasFullTwoTorsion ℚ (familyPlaces fam) E)
    (finLoc : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
      Finite (H0Dloc E fam hN x v))
    (milne415 : ∀ fam : BinaryFamily N, MilneADTI415All (familyPlaces fam))
    (milne23 : ∀ v : HeightOneSpectrum (𝓞 ℚ), MilneADTI23 v)
    (weil : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
      WeilPairingPrint E fam hN x v)
    (milne21 : MilneADT_I_2_1_H1 placeTwo)
    (freeLoc : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
      (ι : CentralComparison E fam hN x (famLocType fam x)), CorankZero E (fam.h x) →
      FreeLocInjective ι)
    (selCone : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
      (ι : CentralComparison E fam hN x (famLocType fam x)), CorankZero E (fam.h x) →
      NekovarPoitouTateSelCone ι (famPlaceSet fam) (placeTwo_mem_famPlaceSet fam hN))
    (milne410 : ZInQ.Contrib.MsAppEPerfect.MilneADT_I_4_10_rat)
    (rankTwo : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
      CentralModel.CentralRationalRankTwo E fam hN x)
    (unusedLocal : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
      UnusedGoodLocal E fam hN x (UPl fam x)
        (fun v => vEuler E fam hN x (Rat.HeightOneSpectrum.natGenerator v)))
    (activeLocal : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
      ActiveGoodLocal E fam hN x (ActPl fam x))
    (gBound : ∃ G : ℤ, ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      ((gG E fam hN x).toNat : ℤ) ≤ G)
    (fixedBound : ∃ B : ℤ, ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      ∑ v ∈ RmPl fam, ((gv E fam hN x v).toNat : ℤ) ≤ B)
    (scalar : FamilyDeterminantScalar E N hN D P milne415 (fun fam x => finLoc fam x placeTwo)) :
    AppEGenuineInputs E N hN L where
  P := P
  recip := recip
  D := D
  twist := twist_proof_of_leaf E N L hM hEu
  fullTorsion := fullTorsion
  finLoc := finLoc
  milne415 := milne415
  milne23 := milne23
  weil := weil
  milne21 := milne21
  freeLoc := freeLoc
  selCone := selCone
  realTors := realTors_proof_of_two_torsion E hV hIII h2 N hN fullTorsion
  milne410 := milne410
  rankTwo := rankTwo
  unusedLocal := unusedLocal
  activeLocal := activeLocal
  gBound := gBound
  fixedBound := fixedBound
  scalar := scalar

/-- The two fields in isolation, in the exact form `AppEGenuineInputs` requires. PROVED from the
leaves, the gap and the hypotheses named. -/
theorem twist_and_realTors {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (hN : N ≠ 0)
    (L : CentralNormalization E) (hV : SilvermanAT_V_2_3_1) (hIII : SilvermanAEC_III_6_4b)
    (hM : ModularityContinuation) (hEu : TwistEulerHalfPlane E N)
    (h2 : Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) ≃+ ZMod 2 × ZMod 2))
    (fullTorsion : ∀ fam : BinaryFamily N, HasFullTwoTorsion ℚ (familyPlaces fam) E) :
    TwistCentralComparisonAll E N L ∧
      ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), RealTwistedTorsionStructure E fam hN x :=
  ⟨twist_proof_of_leaf E N L hM hEu, realTors_proof_of_two_torsion E hV hIII h2 N hN fullTorsion⟩

end ZInQ.Contrib.OneProof.Ms3AppE

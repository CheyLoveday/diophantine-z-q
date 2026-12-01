import ZInQKernel.Contrib.OneProof.Ms3AppE.FamilyScalar
import ZInQKernel.Contrib.OneProof.Ms3AppE.SelConeAssembly
import ZInQKernel.Contrib.OneProof.Ms3AppE.TwistAssembly

/-!
# `AppEGenuineInputs` from the reduced inputs of App. E

Manuscript App. E, Propositions `ex:app-even-scalar` and `ex:app-central-calibration`
(tex 7367–7787), with the normalization step of paragraph 6 (tex 7175–7204).

`AppET3Inputs E N hN L` keeps every field of `AppEGenuineInputs` that is a printed leaf or fixed
local datum of the tree, and replaces the six fields `scalar`, `rankTwo`, `freeLoc`, `selCone`,
`twist`, `realTors` by the inputs from which they are proved:

* `scalar` — `FamilyScalarModels` (`familyDeterminantScalar_of_models`, `FamilyScalar.lean`);
* `twist` — the printed leaf `ModularityContinuation` and the isolated statement
  `TwistEulerHalfPlane` (`twist_proof_of_leaf`);
* `realTors` — the printed leaves `SilvermanAT_V_2_3_1`, `SilvermanAEC_III_6_4b`, the manuscript's
  hypothesis on the curve (`0 < Δ(E)`, equivalently `E[2](ℚ) ≅ (ℤ/2)²`, tex 7368–7369) and
  `fullTorsion` (`realTors_proof`);
* `selCone`, `freeLoc`, `rankTwo` — the two halves of the Selmer cone sequence `head`, `tail`, the
  printed leaf `MilneADT_I_5_1_rat`, the limit statement `eulerLimit` and `l2`
  (`AppEResidualInputs`).

`AppET3Inputs.toGenuine` builds `AppEGenuineInputs`; `evenScalar32_of_T3` gives (3.2).

Kinds: a structure of inputs (each field documented with its kind), definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.LambdaCoef

/-- **The reduced inputs of App. E.** Kinds:
* PRINT / GLUE (unchanged from `AppEGenuineInputs`): `P`, `recip`, `D`, `fullTorsion`, `finLoc`,
  `milne415`, `milne23`, `weil`, `milne21`, `milne410`, `unusedLocal`, `activeLocal`, `gBound`,
  `fixedBound`;
* PRINT (UNREAD): `modularity` (BCDT Thm A with Hecke's continuation), `silvermanV231`
  (Silverman GTM 151, Cor. V.2.3.1), `silvermanIII64b` (Silverman GTM 106, Cor. III.6.4(b)),
  `euler` (Milne ADT Thm I.5.1 over `ℚ`);
* the manuscript's hypothesis on the curve (`0 < Δ(E)`, equivalently `E[2](ℚ) ≅ (ℤ/2)²`,
  tex 7368–7369) is an argument of `toResidual` / `toGenuine`, not a field;
* ISOLATED: `twistEuler` (tex 7190–7204), `head`, `tail` (tex 7695–7729), `eulerLimit`
  (tex 7713, 7740–7745, 7777), `l2` (tex 7637–7638), `models` (tex 7367–7611, 7653–7658). -/
structure AppET3Inputs (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (hN : N ≠ 0)
    (L : CentralNormalization E) where
  P : KatoRetainedPrint E N
  recip : KatoRecipCentral P
  D : FEData E N
  fullTorsion : ∀ fam : BinaryFamily N, HasFullTwoTorsion ℚ (familyPlaces fam) E
  finLoc : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
    Finite (H0Dloc E fam hN x v)
  milne415 : ∀ fam : BinaryFamily N, MilneADTI415All (familyPlaces fam)
  milne23 : ∀ v : HeightOneSpectrum (𝓞 ℚ), MilneADTI23 v
  weil : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
    WeilPairingPrint E fam hN x v
  milne21 : MilneADT_I_2_1_H1 placeTwo
  milne410 : ZInQ.Contrib.MsAppEPerfect.MilneADT_I_4_10_rat
  unusedLocal : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
    UnusedGoodLocal E fam hN x (UPl fam x)
      (fun v => vEuler E fam hN x (Rat.HeightOneSpectrum.natGenerator v))
  activeLocal : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
    ActiveGoodLocal E fam hN x (ActPl fam x)
  gBound : ∃ G : ℤ, ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
    ((gG E fam hN x).toNat : ℤ) ≤ G
  fixedBound : ∃ B : ℤ, ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
    ∑ v ∈ RmPl fam, ((gv E fam hN x v).toNat : ℤ) ≤ B
  modularity : ModularityContinuation
  twistEuler : TwistEulerHalfPlane E N
  silvermanV231 : SilvermanAT_V_2_3_1
  silvermanIII64b : SilvermanAEC_III_6_4b
  head : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (ι : CentralComparison E fam hN x (famLocType fam x)), CorankZero E (fam.h x) →
    SelConeHeadExact ι (famPlaceSet fam)
  tail : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
    SelConeTailExact E fam hN x (famPlaceSet fam) (placeTwo_mem_famPlaceSet fam hN)
  euler : MilneADT_I_5_1_rat
  eulerLimit : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), EulerCharLimitRank E fam hN x
  l2 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), L2Nontrivial E (famLocType fam x)
  models : FamilyScalarModels E N hN D P milne415 (fun fam x => finLoc fam x placeTwo)

namespace AppET3Inputs

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} {hN : N ≠ 0} {L : CentralNormalization E}

/-- The residual inputs of the Selmer-cone lane, with `twist`, `realTors` and `scalar` proved,
for a curve with `0 < Δ(E)`. -/
def toResidual (I : AppET3Inputs E N hN L) (hΔ : 0 < E.Δ) : AppEResidualInputs E N hN L where
  P := I.P
  recip := I.recip
  D := I.D
  twist := twist_proof_of_leaf E N L I.modularity I.twistEuler
  fullTorsion := I.fullTorsion
  finLoc := I.finLoc
  milne415 := I.milne415
  milne23 := I.milne23
  weil := I.weil
  milne21 := I.milne21
  realTors := realTors_proof E I.silvermanV231 I.silvermanIII64b hΔ N hN I.fullTorsion
  milne410 := I.milne410
  unusedLocal := I.unusedLocal
  activeLocal := I.activeLocal
  gBound := I.gBound
  fixedBound := I.fixedBound
  scalar := familyDeterminantScalar_of_models E N hN I.D I.P I.milne415
    (fun fam x => I.finLoc fam x placeTwo) I.models
  head := I.head
  tail := I.tail
  euler := I.euler
  eulerLimit := I.eulerLimit
  l2 := I.l2

/-- **`AppEGenuineInputs` from the reduced inputs**, for a curve with `0 < Δ(E)`. -/
def toGenuine (I : AppET3Inputs E N hN L) (hΔ : 0 < E.Δ) : AppEGenuineInputs E N hN L :=
  (I.toResidual hΔ).toGenuine

/-- The same under the manuscript's hypothesis `E[2](ℚ) ≅ (ℤ/2)²` (tex 7368–7369). -/
def toGenuineOfTwoTors (I : AppET3Inputs E N hN L)
    (h2 : Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) ≃+ ZMod 2 × ZMod 2)) :
    AppEGenuineInputs E N hN L :=
  I.toGenuine (delta_pos_of_two_torsion E I.silvermanV231 h2)

end AppET3Inputs

/-- **(3.2) at the fixed level from the reduced inputs.** PROVED. -/
theorem evenScalar32_of_T3 {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (hN : N ≠ 0)
    {L : CentralNormalization E} (I : AppET3Inputs E N hN L) (hΔ : 0 < E.Δ) :
    EvenScalar32 E N L :=
  evenScalar32_of_genuine hN (I.toGenuine hΔ)

end ZInQ.Contrib.OneProof.Ms3AppE

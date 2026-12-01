import ZInQKernel.Contrib.OneProof.Ms3AppE.RankTwoCentral

/-!
# The fields `selCone`, `freeLoc`, `rankTwo` of `AppEGenuineInputs`, and (3.2)

Manuscript App. E, tex 7684–7787. `AppEGenuineInputs E N hN L` (`Ms2AppE/Assembly32.lean`) has
three fields isolated in `Ms2AppE`: `selCone` (`NekovarPoitouTateSelCone`), `freeLoc`
(`FreeLocInjective`) and `rankTwo` (`CentralRationalRankTwo`). This file replaces them by:

* the two halves of the cone sequence, `head` (`SelConeHeadExact`, the Selmer half) and `tail`
  (`SelConeTailExact`, the `H²` half) — `selCone` is exactly their conjunction
  (`nekovarPoitouTateSelCone_iff`);
* the printed leaf `euler : MilneADT_I_5_1_rat` (Tate's global Euler characteristic, UNREAD);
* the gap `eulerLimit : EulerCharLimitRank` (from the finite-level formula to the ranks of
  `H¹_glob`, `H²_glob`);
* the gap `l2 : L2Nontrivial` (`L₂ ≠ 0`).

`freeLoc` and `rankTwo` are PROVED from these, the Selmer half only (not the `H²` half), and the
other fields of `AppEGenuineInputs`.

* `AppEResidualInputs E N hN L` — the fields of `AppEGenuineInputs` other than `selCone`,
  `freeLoc`, `rankTwo`, unchanged, together with `head`, `tail`, `euler`, `eulerLimit`, `l2`;
* `AppEResidualInputs.selCone`, `.freeLoc`, `.rankTwo` — the three fields, PROVED;
* `AppEResidualInputs.toGenuine` — `AppEGenuineInputs E N hN L`, PROVED;
* `evenScalar32_of_residual` — (3.2), `EvenScalar32 E N L`, PROVED from `evenScalar32_of_genuine`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef

/-- **The residual inputs of the genuine App. E chain.** The fields `P` … `scalar` other than
`selCone`, `freeLoc`, `rankTwo` are those of `AppEGenuineInputs`, with the same kinds. New:
* `head`, `tail` — ISOLATED: the two halves of the cone sequence (`SelConeHead`, `SelConeTail`),
  at corank zero, for the place set `famPlaceSet fam`;
* `euler` — PRINT: Milne ADT Thm. I.5.1 for `K = ℚ` (UNREAD);
* `eulerLimit` — ISOLATED: the limit step `EulerCharLimitRank`;
* `l2` — ISOLATED: `L₂ ≠ 0` at the local type of every constituent. -/
structure AppEResidualInputs (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (hN : N ≠ 0)
    (L : CentralNormalization E) where
  P : KatoRetainedPrint E N
  recip : KatoRecipCentral P
  D : FEData E N
  twist : TwistCentralComparisonAll E N L
  fullTorsion : ∀ fam : BinaryFamily N, HasFullTwoTorsion ℚ (familyPlaces fam) E
  finLoc : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
    Finite (H0Dloc E fam hN x v)
  milne415 : ∀ fam : BinaryFamily N, MilneADTI415All (familyPlaces fam)
  milne23 : ∀ v : HeightOneSpectrum (𝓞 ℚ), MilneADTI23 v
  weil : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
    WeilPairingPrint E fam hN x v
  milne21 : MilneADT_I_2_1_H1 placeTwo
  realTors : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
    RealTwistedTorsionStructure E fam hN x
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
  scalar : FamilyDeterminantScalar E N hN D P milne415 (fun fam x => finLoc fam x placeTwo)
  head : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (ι : CentralComparison E fam hN x (famLocType fam x)), CorankZero E (fam.h x) →
    SelConeHeadExact ι (famPlaceSet fam)
  tail : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
    SelConeTailExact E fam hN x (famPlaceSet fam) (placeTwo_mem_famPlaceSet fam hN)
  euler : MilneADT_I_5_1_rat
  eulerLimit : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), EulerCharLimitRank E fam hN x
  l2 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), L2Nontrivial E (famLocType fam x)

namespace AppEResidualInputs

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} {hN : N ≠ 0}
  {L : CentralNormalization E} (R : AppEResidualInputs E N hN L)

include R

/-- Local duality at the places of `famPlaceSet fam`, from Milne ADT Cor. I.2.3 and the Weil
pairing print. PROVED (`localDualityLimit_all`). -/
theorem localDuality (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∀ v ∈ famPlaceSet fam, LocalDualityLimit E fam hN x v :=
  have := R.fullTorsion fam
  localDualityLimit_all (fun v _ => R.milne23 v) (fun v _ => R.weil fam x v)

/-- **The field `selCone`**, from the two halves. PROVED. -/
theorem selCone (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (ι : CentralComparison E fam hN x (famLocType fam x)) (hcz : CorankZero E (fam.h x)) :
    NekovarPoitouTateSelCone ι (famPlaceSet fam) (placeTwo_mem_famPlaceSet fam hN) :=
  nekovarPoitouTateSelCone_iff.2 ⟨R.head fam x ι hcz, R.tail fam x hcz⟩

/-- **The field `freeLoc`**, from the Selmer half, Tate's Euler characteristic with the limit
step, `L₂ ≠ 0` and the functional `ex_τ` of Kato's clause R2. PROVED. -/
theorem freeLoc (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (ι : CentralComparison E fam hN x (famLocType fam x)) (hcz : CorankZero E (fam.h x)) :
    FreeLocInjective ι := by
  have := R.fullTorsion fam
  obtain ⟨-, -, ex, -, -, -, hinj, -⟩ := R.recip
  obtain ⟨D⟩ := R.head fam x ι hcz
  exact freeLocInjective_of_head ι D hcz (R.localDuality fam x) (fun v _ => R.finLoc fam x v)
    R.euler (R.eulerLimit fam x) (hinj _) (R.l2 fam x)

/-- **The field `rankTwo`**, from the Selmer half for the central identification `centralIdent`,
Tate's Euler characteristic with the limit step, and the printed and glue fields. PROVED. -/
theorem rankTwo (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (hcz : CorankZero E (fam.h x)) :
    CentralModel.CentralRationalRankTwo E fam hN x := by
  have := R.fullTorsion fam
  have := R.finLoc fam x placeTwo
  obtain ⟨D⟩ := R.head fam x (centralIdent E fam hN x) hcz
  exact centralRationalRankTwo_of_head D hcz (R.localDuality fam x) (fun v _ => R.finLoc fam x v)
    R.milne410 (R.milne415 fam) (R.realTors fam x) R.euler (R.eulerLimit fam x)

/-- **`AppEGenuineInputs` from the residual inputs.** PROVED. -/
def toGenuine : AppEGenuineInputs E N hN L where
  P := R.P
  recip := R.recip
  D := R.D
  twist := R.twist
  fullTorsion := R.fullTorsion
  finLoc := R.finLoc
  milne415 := R.milne415
  milne23 := R.milne23
  weil := R.weil
  milne21 := R.milne21
  freeLoc := R.freeLoc
  selCone := R.selCone
  realTors := R.realTors
  milne410 := R.milne410
  rankTwo := R.rankTwo
  unusedLocal := R.unusedLocal
  activeLocal := R.activeLocal
  gBound := R.gBound
  fixedBound := R.fixedBound
  scalar := R.scalar

end AppEResidualInputs

/-- **(3.2) at the fixed level from the residual inputs** (Proposition `ex:sec7-even-scalar`,
tex 1832–1844; App. E, tex 6846–7787). PROVED from `evenScalar32_of_genuine`. -/
theorem evenScalar32_of_residual {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (hN : N ≠ 0)
    {L : CentralNormalization E} (R : AppEResidualInputs E N hN L) : EvenScalar32 E N L :=
  evenScalar32_of_genuine hN R.toGenuine

end ZInQ.Contrib.OneProof.Ms3AppE

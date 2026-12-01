import ZInQKernel.Contrib.OneProof.Ms75Final.Theorem
import ZInQKernel.Contrib.OneProof.Ms74Final.Sweep
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Sweep

/-!
# Theorem 5.3, edition MS7.5: checks at `ℓ = 11`

At the fixed datum `ℓ = 11` (`E₁₁ : y² = x(x − 11)(x + 33)`):

* `levelSupport_at_eleven` (PROVED): the input `hmb` of edition MS7.4, at `ℓ = 11`, asked exactly
  `3 ∣ N₀ 11` and `11 ∣ N₀ 11`; both now follow from the genus leaves;
* `levelPrimes_at_eleven_of_leaves` (PROVED): `2`, `3` and `11` divide `N₀ 11`, from the genus
  leaves;
* `ostrowskiPlace_at_eleven` (PROVED): Ostrowski's place from an embedding at `k = −11`, the input
  `hOst` of edition MS7.4 at that `k`;
* `eq35I_of_inputsMS74` (PROVED): the narrowed `eq35I` is supplied by every input of edition MS7.4,
  at every index.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.OneProof.Ms7E6

/-- **At `ℓ = 11` the dropped level-support input holds from the genus leaves** (PROVED): it asked
exactly `3 ∣ N₀ 11` and `11 ∣ N₀ 11` (`Ms74Final.minimalBadDividesLevel3_at_eleven_iff`). -/
theorem levelSupport_at_eleven (Lv : GenusLeaves) :
    3 ∣ EvenUpperText.N₀ 11 ∧ 11 ∣ EvenUpperText.N₀ 11 :=
  Ms74Final.minimalBadDividesLevel3_at_eleven_iff.1
    (Ms7Mx.Small.hmb3_of_genusLeaves Lv 11 Ms74Final.adm_eleven)

/-- **At `ℓ = 11` the primes `2`, `3`, `11` divide the level** (PROVED, from the genus leaves). -/
theorem levelPrimes_at_eleven_of_leaves (Lv : GenusLeaves) :
    2 ∣ EvenUpperText.N₀ 11 ∧ 3 ∣ EvenUpperText.N₀ 11 ∧ 11 ∣ EvenUpperText.N₀ 11 :=
  Ms7Mx.Small.levelPrimes_at_eleven (Ms3Interface.hM3 Lv)

/-- **Ostrowski's place from an embedding at `k = −11`** (PROVED,
`Ms7E20.ostrowskiPlaceFromEmbedding_proof`): the dropped input `hOst` at `k = −11`. -/
theorem ostrowskiPlace_at_eleven : Ms7E17.OstrowskiPlaceFromEmbedding (-11) :=
  Ms7E20.ostrowskiPlaceFromEmbedding_proof (-11)

/-- **The narrowed `eq35I` from the inputs of edition MS7.4** (PROVED): every
`Eq35InputsMS74` gives (3.5), the target the field now asks (`Eq35InputsMS74.toTarget`). -/
theorem eq35I_of_inputsMS74 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
    {hN : newformLevel (Ecurve ℓ) ≠ 0} {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Ms74Final.Eq35InputsMS74 W pr hN hℓ) : Eq35Target W :=
  I.toTarget hMW

end ZInQ.Contrib.OneProof.Ms75Final

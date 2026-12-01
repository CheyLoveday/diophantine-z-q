import ZInQKernel.Contrib.OneProof.GenusData.Instance
import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Assembly

/-!
# The genus instance with Birch–Manin in the form with one fixed pair of periods

The normalization of `L_*` is taken from `BirchManinRational (E_ℓ)` (one fixed pair `Ω^±` such
that `√|h| · L(E^{(h)}, 1) / Ω^{sgn h}` is rational for every `h ≠ 0`), through
`centralNormalizationOfBirchManin`. The resulting genus instance feeds the staged setup of the odd
leaf (`nonempty_stagedSetup`): its prepared filter and support are those of the given data.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
  ZInQ.Manuscript.RC.OddStagedLeaf

/-- **The genus data with Birch–Manin's normalization.** -/
def genusDataBM (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (hBM : BirchManinRational (Ecurve ℓ))
    (W : WData ℓ) (hW : GenusConventions W) : WData ℓ :=
  genusData L hℓ W hW (centralNormalizationOfBirchManin hBM)

/-- **The genus instance with Birch–Manin's normalization** (definition). -/
def genusOddInstance_of_birchManin (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hBM : BirchManinRational (Ecurve ℓ)) (W : WData ℓ) (hW : GenusConventions W) :
    GenusOddInstance (genusDataBM L hℓ hBM W hW) :=
  genusOddInstance_of_leaves L hℓ W hW (centralNormalizationOfBirchManin hBM)

/-- **The staged setup for the genus instance from the leaves** (PROVED from
`nonempty_stagedSetup`): at an admissible `ℓ` with Selmer corank one, two distinct good primes
`p`, `q` of the integral model and `L₀ > 0`, the genus instance built from the leaves and
Birch–Manin's normalization has a staged setup at the multiplier `L₀ · 4B`. -/
theorem nonempty_stagedSetup_of_leaves (L : GenusLeaves) (hBFH : PrintsAnalytic.BFHTheorem)
    (hSerre : SerreThm3) {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hBM : BirchManinRational (Ecurve ℓ)) (W : WData ℓ) (hW : GenusConventions W)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀) :
    Nonempty (StagedSetup (genusOddInstance_of_birchManin L hadm.1 hBM W hW)
      (multiplierOf ℓ p q L₀)) := by
  obtain ⟨Sunit, hunit, hbase, -, -, heq⟩ := hW.support.prepared_eq
  exact nonempty_stagedSetup L.P hBFH L.shimuraEmbeddings L.carayolEulerFactors
    L.faltingsRigidity hSerre L.cmJ hadm hSel (genusOddInstance_of_birchManin L hadm.1 hBM W hW)
    (Sunit := Sunit) heq hW.support.support_prime hunit hbase hpq hp hq L₀ hL₀

end ZInQ.Manuscript.RC.GenusData

import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Setup
import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Multiplier

/-!
# The odd staged instance up to the theta side

Assembly of the odd leaf: the staged setup (`nonempty_stagedSetup`), the multiplier clause at
`L₀ · 4B` (`multiplierKillsNativeTorsion_Ecurve`) and the odd sign (`admissibleOddSign_withStages`)
leave as the only input of `Nonempty (OddStagedInstance …)` the theta side of (O.7): the theta
form at every stage and the comparison argument at every admissible parameter, for the actual
stage map of the built setup.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.OddStagedLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.Nonvanishing
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Manuscript.SelmerTwoPower

/-- The multiplier `L₀ · 4B` at two good primes of the integral model of `E_ℓ`. -/
abbrev multiplierOf (ℓ p q : ℕ) [Fact p.Prime] [Fact q.Prime] (L₀ : ℕ) : ℕ :=
  L₀ * (4 * (reductionBound (finiteCount (EcurveZ ℓ) p) *
    reductionBound (finiteCount (EcurveZ ℓ) q)))

/-- **The built staged setup** (a choice from `nonempty_stagedSetup`). -/
def builtSetup (P : Prints) (hBFH : PrintsAnalytic.BFHTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hSerre : SerreThm3) (hCM : CMjInteger)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    {V : WData ℓ} (I : GenusOddInstance V) {Sunit : Finset ℕ}
    (hprepV : V.prepared = preparedSeparated Sunit V.S) (hSp : ∀ p ∈ V.S, p.Prime)
    (hunit : Sunit ⊆ V.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀) :
    StagedSetup I (multiplierOf ℓ p q L₀) :=
  Classical.choice (nonempty_stagedSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV hSp
    hunit hbase hpq hp hq L₀ hL₀)

/-- **The odd staged instance from the printed inputs and the theta side** (PROVED): for the data
built at the stage sequence of `builtSetup`, the multiplier clause and the odd sign are proved,
and only the theta side and its comparison argument at the built actual stage map are assumed. -/
theorem nonempty_oddStagedInstance_of_theta (P : Prints) (hBFH : PrintsAnalytic.BFHTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hSerre : SerreThm3) (hCM : CMjInteger)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    {V : WData ℓ} (I : GenusOddInstance V) {Sunit : Finset ℕ}
    (hprepV : V.prepared = preparedSeparated Sunit V.S) (hSp : ∀ p ∈ V.S, p.Prime)
    (hunit : Sunit ⊆ V.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)
    (ω : ℕ) {O : Type} [CommRing O]
    (T : ThetaSide (withStages V (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV
      hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).toRCData O)
    (hcore : ∀ θ D, (withStages V (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV
        hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).admissible θ D →
      ComparisonCore (T.S θ) ((withStages V (builtSetup P hBFH shim car fal hSerre hCM hadm hSel
        I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).Mθ θ) (-V.hstar) D ω
        (lamOf (withStages V (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV hSp
          hunit hbase hpq hp hq L₀ hL₀).q V.prepared).Mθ (multiplierOf ℓ p q L₀) I.selG
          (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV hSp hunit hbase hpq hp hq
            L₀ hL₀).setup.ev θ D) (T.ζ θ D)) :
    Nonempty (OddStagedInstance (withStages V (builtSetup P hBFH shim car fal hSerre hCM hadm hSel
      I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared)) :=
  nonempty_oddStagedInstance _
    (multiplierKillsNativeTorsion_Ecurve I.f I.Lat I.κ V.hstar hpq hp hq L₀ hL₀)
    (admissibleOddSign_withStages (bfhTwistSign_of_fields P shim car fal) P.bcdt hadm.1
      (rootNumberNode_proof P ℓ hadm hSel) hprepV hbase _)
    ω T hcore

end ZInQ.Manuscript.RC.OddStagedLeaf

import ZInQKernel.Contrib.OneProof.MsO6.Support
import ZInQKernel.Contrib.OneProof.MsO6.ApMod
import ZInQKernel.Contrib.OneProof.MsO6.DivisionLocal

/-!
# Assembly of the (O.6) stage cores at the actual stage

`o6Leaves_of_bridge` (PROVED) produces `O6Leaves Φ` — hence the stage cores
`O6Leaves.o6Core` and the valid odd stages `O6Leaves.o6OddStageSource`, with the character and
the support pinned to the actual stage (`o6Eta`, `o6Supp`) — from the two isolated statements
`ApBridge Φ` and `PreparedSieve Φ`; the division-prime local support is PROVED
(`stageDivisionSupport`, from `MsO6.divisionSupport`). The statements involved:

* `ApBridge Φ` (`ApMod.lean`): the Hecke eigenvalues are the Frobenius traces of `E_ℓ` at the
  good primes, and the good primes do not divide `3ℓ`. With it, `a_q ≡ q + 1 (mod 4)` is PROVED
  from the Klein four subgroup of `E_ℓ(𝔽_q)`.
* `StageDivisionSupport Φ` (`LocalSupport.lean`, `Support.lean`): the local support at the
  division prime `ℓ₀` (unit reduced norm with square residue); PROVED (`DivisionLocal.lean`).
* `PreparedSieve Φ` (`Support.lean`): the prepared-filter sieve, absent from the repository's
  actual local weights.

`stageRecurrence_of_uniform` (PROVED) gives the original interface `StageRecurrence eta o6Supp`
for one character `eta` that agrees with every stage character at the stage's good primes
(`EtaUniform`). The manuscript's character `η = η_B χ_{h_*}` has the division-prime root factor
`α_{ℓ₀} = (·/ℓ₀)` (tex 8551–8556, 8593–8596, 8906), and the repository's stage character has the
same factor (`ThetaJoin.localAlpha` at `q = ℓ₀` is `LocalWeights.legendreUnit`); so at a prime `q`
good at two stages the two characters differ by `(q/ℓ₀)(q/ℓ₀')`, and `EtaUniform` is not expected
to hold. The stage-indexed form `O6Leaves` is the one matching the consumer
`Wiring.oddStageSource_of_leaves`, which takes a stage-indexed character.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages

namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- **The (O.6) leaves at the pinned character and support** (PROVED from the three isolated
statements). -/
theorem o6Leaves (B : Φ.ApBridge) (hdiv : Φ.StageDivisionSupport) (hprep : Φ.PreparedSieve) :
    Φ.O6Leaves where
  ap_mod := Φ.ap_mod_of_bridge B
  support := Φ.o6_support hdiv
  support_adm := Φ.o6_support_adm hdiv hprep

/-- **The division-prime local support at every stage** (PROVED). -/
theorem stageDivisionSupport : Φ.StageDivisionSupport := fun θ =>
  MsO6.divisionSupport (Φ.stage θ).mod_four

/-- **The (O.6) leaves at the pinned character and support** (PROVED from `ApBridge` and
`PreparedSieve`). -/
theorem o6Leaves_of_bridge (B : Φ.ApBridge) (hprep : Φ.PreparedSieve) : Φ.O6Leaves :=
  Φ.o6Leaves B Φ.stageDivisionSupport hprep

/-- **The coefficients vanish at indices not prime to `S`** (PROVED, unconditionally). -/
theorem o6_support' (θ n q : ℕ) (hqn : q ∈ n.primeFactors) (hq : q ∈ Φ.o6Supp θ) :
    Φ.stageCoeff θ n = 0 :=
  Φ.o6_support Φ.stageDivisionSupport θ n q hqn hq

/-- One character agreeing with every stage character at the stage's good primes (statement;
not expected to hold, see the module docstring). -/
def EtaUniform (eta : ℕ →* Φ.Coeff) : Prop :=
  ∀ θ q, Good Φ.o6Supp θ q → Φ.etaAt eta θ q = Φ.etaAt (Φ.o6Eta θ) θ q

/-- **The original interface at the pinned support** (PROVED from `O6Leaves` and
`EtaUniform`). -/
theorem stageRecurrence_of_uniform (Lv : Φ.O6Leaves) (eta : ℕ →* Φ.Coeff)
    (hu : Φ.EtaUniform eta) : Φ.StageRecurrence eta Φ.o6Supp where
  two_mem := Φ.two_mem_o6Supp
  ap_mod := Lv.ap_mod
  recur := fun θ q hq => by
    obtain ⟨ε, hε, hr⟩ := Φ.o6_recur θ q hq
    exact ⟨ε, hε, by rw [hu θ q hq]; exact hr⟩
  zero := Φ.o6_zero
  support := Lv.support
  support_adm := Lv.support_adm

end ThetaSideFaithful

end ZInQ.Manuscript.RC.ThetaBound

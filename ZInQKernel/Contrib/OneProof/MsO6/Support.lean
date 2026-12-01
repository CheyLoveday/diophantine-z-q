import ZInQKernel.Contrib.OneProof.MsO6.Stage
import ZInQKernel.Contrib.OneProof.MsO6.LocalSupport

/-!
# The coefficients of the actual stage vanish at indices not prime to `S`

Manuscript: `diophantine_zq.tex`, proof of Proposition `ex:app-coefficient-rules`
(tex 9473–9476): "The coefficients of `g` vanish at all indices not prime to `S`. For the odd
source this is forced at `2, N, h_*, ℓ₀` by the local Schwartz support and the extraction at
`|h_*|`."

`o6_support` (PROVED, given the division-prime local support `DivisionSupport` at each stage,
which `DivisionLocal.lean` proves; the unconditional form is `o6_support'` in `Assembly.lean`):
for `q ∈ S` and `q ∣ n`, every vector on the sphere `Q_B(x) = m n` has a vanishing local weight
at `q` (`MsO6.schwartz_eq_zero_of_dvd`), so `a_M(n) = H_M(m n) = 0`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithful

open MsO6

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- The division-prime local support at every stage (statement; see `MsO6.DivisionSupport`). -/
def StageDivisionSupport : Prop :=
  ∀ θ, DivisionSupport Φ.Coeff (Φ.stage θ).ell (Φ.stage θ).mod_four

/-- **The coefficients vanish at indices not prime to `S`** (PROVED from
`StageDivisionSupport`): the `support` input of `O6Leaves` and of `StageRecurrence`. -/
theorem o6_support (hdiv : Φ.StageDivisionSupport) (θ n q : ℕ) (hqn : q ∈ n.primeFactors)
    (hq : q ∈ Φ.o6Supp θ) : Φ.stageCoeff θ n = 0 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqn
  have hdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqn
  rw [Φ.stageCoeff_eq_aθ θ n]
  unfold ThetaCoeff.Lift.aθ ThetaCoeff.Lift.H thetaCoeff
  rw [Finset.sum_eq_zero, map_zero]
  intro z _
  rw [finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
  rintro x ⟨-, hx⟩
  show ThetaJoin.schwartz _ _ _ _ _ z x = 0
  refine schwartz_eq_zero_of_dvd _ _ _ _ _ (hdiv θ) z x n hx ⟨q, hqp⟩ ?_ hdvd
  exact (ThetaJoin.PhaseData.mem_support _ ⟨q, hqp⟩).mp hq

/-- `(m / ℓ₀) = 1` at every stage (PROVED): `(-m / ℓ₀) = -1` (the discriminant data) and
`(-1 / ℓ₀) = -1` (`ℓ₀ ≡ 3 mod 4`), tex 8437–8438. -/
theorem legendre_m (θ : ℕ) : legendreSym (Φ.stage θ).ell (Φ.m : ℤ) = 1 := by
  have hinert : legendreSym (Φ.stage θ).ell (-(Φ.m : ℤ)) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact (Φ.H θ).inert
  have h2 : (Φ.stage θ).ell ≠ 2 := by
    intro h
    have := (Φ.stage θ).mod_four
    rw [h] at this
    norm_num at this
  have hneg : legendreSym (Φ.stage θ).ell (-1) = -1 := by
    rw [legendreSym.at_neg_one h2]
    exact ZMod.χ₄_nat_three_mod_four (Φ.stage θ).mod_four
  have : -(Φ.m : ℤ) = -1 * (Φ.m : ℤ) := by ring
  rw [this, legendreSym.mul, hneg] at hinert
  linarith

/-- **The prepared-filter sieve** (statement): at a squarefree parameter prime to `S` that passes
the stage test `(D / ℓ₀) = 1` but lies outside the prepared filter, the coefficient vanishes.
The manuscript realizes the prepared unit-squareclass filter as a local characteristic function
multiplying the Schwartz function (tex 8563–8566, 9094–9098, 9477–9479); the repository's actual
local weights `ThetaJoin.schwartz` carry no such factor, and `W.prepared` is a free predicate of
the data, so this is not derivable from the actual stage. -/
def PreparedSieve : Prop :=
  ∀ θ (D : ℕ), Squarefree D → (∀ q ∈ D.primeFactors, q ∉ Φ.o6Supp θ) →
    legendreSym (Φ.stage θ).ell (D : ℤ) = 1 → ¬ W.prepared (D : ℤ) → Φ.stageCoeff θ D = 0

/-- **A squarefree parameter outside the admissible set has coefficient zero** (PROVED from
`StageDivisionSupport` and `PreparedSieve`): the `support_adm` input of `O6Leaves`. Indices not
prime to `S` vanish by `o6_support`; indices with `(D / ℓ₀) ≠ 1` vanish by the division-prime
test (tex 2531–2532: "For admissible `D` with `(D/ℓ₀) ≠ 1` … the local Schwartz support instead
gives `a_{M_θ}(D) = 0`"); the remaining case is `PreparedSieve`. -/
theorem o6_support_adm (hdiv : Φ.StageDivisionSupport) (hprep : Φ.PreparedSieve) (θ : ℕ)
    (D : ℕ) (hD : Squarefree D) (hadm : ¬ W.admissible θ (D : ℤ)) : Φ.stageCoeff θ D = 0 := by
  rw [s.hstages.admissible_eq] at hadm
  simp only [stageTest, not_and] at hadm
  by_cases hS : ∀ q ∈ D.primeFactors, q ∉ Φ.o6Supp θ
  · by_cases hleg : legendreSym (Φ.stage θ).ell (D : ℤ) = 1
    · by_cases hp : W.prepared (D : ℤ)
      · exact absurd hleg (hadm hp)
      · exact hprep θ D hD hS hleg hp
    · rw [Φ.stageCoeff_eq_aθ θ D]
      unfold ThetaCoeff.Lift.aθ ThetaCoeff.Lift.H thetaCoeff
      rw [Finset.sum_eq_zero, map_zero]
      intro z _
      rw [finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
      rintro x ⟨-, hx⟩
      show ThetaJoin.schwartz _ _ _ _ _ z x = 0
      refine schwartz_eq_zero_of_legendre _ _ _ _ _ (hdiv θ) z x D hx ?_
      intro h1
      apply hleg
      have hmD : ((Φ.m * D : ℕ) : ℤ) = (Φ.m : ℤ) * (D : ℤ) := by push_cast; rfl
      rw [hmD, legendreSym.mul, Φ.legendre_m θ, one_mul] at h1
      exact h1
  · simp only [not_forall, not_not] at hS
    obtain ⟨q, hqD, hq⟩ := hS
    exact Φ.o6_support hdiv θ D q hqD hq

end ThetaSideFaithful

end ZInQ.Manuscript.RC.ThetaBound

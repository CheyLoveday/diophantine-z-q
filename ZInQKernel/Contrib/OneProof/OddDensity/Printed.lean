import ZInQKernel.Contrib.OneProof.OddDensity.Stage

/-!
# Printed leaves of the odd stage models, in printed form

The fields `unr` and `hcont` of `StageModel` concern the Galois representations of the
constituents of the forms `F_U = θ H_U`. They are reduced here to

* the PRINT leaf `CarayolUnramified` (Carayol, Théorème A: the `λ`-adic representation of a
  weight-two newform of level `N` is unramified at the primes not dividing `N` and the residue
  characteristic of `λ`, here two), stated for every constituent with its level;
* the PRINT leaf `CarayolContinuous` (Carayol, Théorème A: the representation is continuous);
* the manuscript input `ConstituentLevels` (tex 9524–9548: the constituents occurring in `F_U`
  have level supported on the fixed bad primes and on `U`).

Locators. Carayol, *Sur les représentations `ℓ`-adiques associées aux formes modulaires de
Hilbert*, Ann. Sci. ÉNS (4) 19 (1986), §§0.3–0.7, Théorème A, pp. 409–411 (cited at tex 9778).
Status: UNREAD (the locator has not been checked against the journal pages).

PROVED: `unr_of_carayol` (the field `unr`, with the exceptional set the fixed support) and
`hcont_of_carayol` (the field `hcont`, `continuousOperators_of_matrix`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.OddDensity

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} {T : TypeData L ε}
  {R : Finset ℕ → ZMod 2} {ap : ℕ → ℤ} {B : ℕ} {χ : GalQ →* Multiplicative L}

/-- **PRINT, UNREAD** (Carayol 1986, Théorème A, pp. 409–411): the representation of every
constituent `i`, of level `level i`, is unramified at every prime `q ∤ 2 · level i`: inertia at
every prime of `ℤ̄` above `q` acts trivially. -/
def CarayolUnramified (X : GaloisConstituentModel T R ap B χ) (level : X.I → ℕ) : Prop :=
  ∀ i (q : ℕ), q.Prime → ¬ q ∣ 2 * level i → ∀ Q : Ideal Zbar, Q.IsMaximal →
    ((q : ℤ) : Zbar) ∈ Q → ∀ σ ∈ Q.inertia GalQ, X.ρ i σ = 1

/-- **PRINT, UNREAD** (Carayol 1986, Théorème A, pp. 409–411): the representation of every
constituent is continuous, for the given topology of the coefficient field. -/
def CarayolContinuous (X : GaloisConstituentModel T R ap B χ) [TopologicalSpace X.K] : Prop :=
  ∀ i, Continuous fun g => ((X.ρ i g : GL (Fin 2) X.K) : Matrix (Fin 2) (Fin 2) X.K)

/-- **Manuscript input** (tex 9524–9548): every constituent occurring in `F_{U'}` has level
supported on the fixed set `Sfix` and on `U'` (together with two). -/
def ConstituentLevels (X : GaloisConstituentModel T R ap B χ) (level : X.I → ℕ)
    (Sfix : Finset ℕ) : Prop :=
  ∀ (U' : Finset ℕ) (i : X.I), (X.F U' : X.I → X.K) i ≠ 0 →
    ∀ q : ℕ, q.Prime → q ∣ 2 * level i → q ∈ Sfix ∪ U'

/-- **The field `unr` of `StageModel` from Carayol's unramifiedness and the levels of the
constituents** (PROVED; the exceptional set is `Sfix`, for every `U`). -/
theorem unr_of_carayol (X : GaloisConstituentModel T R ap B χ) (level : X.I → ℕ)
    (Sfix : Finset ℕ) (hC : CarayolUnramified X level) (hlev : ConstituentLevels X level Sfix) :
    ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B →
      ∃ Sx : Finset ℕ, ∀ q : ℕ, T.Good q → q ∉ U → q ∉ Sx →
        ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
          ∀ σ ∈ Q.inertia GalQ, ∀ g : GalQ, ∀ U' ⊆ U,
            tV X.ρ (g * σ) (X.F U' : X.I → X.K) = tV X.ρ g (X.F U') := by
  intro U _ _
  refine ⟨Sfix, fun q hq hqU hqS Q hQ hqQ σ hσ g U' hU' => ?_⟩
  funext i
  by_cases hv : (X.F U' : X.I → X.K) i = 0
  · simp [tV, hv]
  · have hnd : ¬ q ∣ 2 * level i := by
      intro hd
      rcases Finset.mem_union.mp (hlev U' i hv q hq.1 hd) with h | h
      · exact hqS h
      · exact hqU (hU' h)
    simp [tV, map_mul, hC i q hq.1 hnd Q hQ hqQ σ hσ]

/-- **The field `hcont` of `StageModel` from Carayol's continuity** (PROVED,
`continuousOperators_of_matrix`). -/
theorem hcont_of_carayol (X : GaloisConstituentModel T R ap B χ) [TopologicalSpace X.K]
    [IsTopologicalRing X.K] (hC : CarayolContinuous X) : ContinuousOperators X.ρ X.Λ :=
  continuousOperators_of_matrix hC

end ZInQ.Manuscript.RC.OddDensity

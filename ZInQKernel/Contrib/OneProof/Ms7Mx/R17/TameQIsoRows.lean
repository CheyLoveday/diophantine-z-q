import ZInQKernel.Contrib.OneProof.RC.Local.TameFreeModelCochains

/-!
# Cohomological inputs for the tame comparison

Three statements about the continuous cohomology of the absolute Galois group `G_K` of a
nonarchimedean local field `K` of odd residue characteristic, for a finite discrete module `M` of
`2`-power exponent. Each is quantified exactly as the tame comparison `TameCochainQuasiIso`
consumes it.

* `LocalCohVanishGe3Tame`: `Hⁿ(G_K, M) = 0` for `n ≥ 3` (`cd₂ G_K = 2`).
* `LocalH2CardTame`: `H²(G_K, M)` is finite, of order at most that of the degree-two cohomology of
  the tame model, `M / ((g − 1)M + (Φ − N_q(g))M)`.
* `TameH1SurjLocal`: every model one-cocycle `(v, w)`, `−(g − 1)v + (Φ − N_q(g))w = 0`, is
  `(c(φ), c(σ))` for a continuous one-cocycle `c` (the tame quotient is presented by
  `⟨φ, σ | φ σ φ⁻¹ = σ^q⟩` on such modules).

Kinds: definitions (statements).
-/

noncomputable section

namespace ZInQ.Contrib.Ms7Mx.R17.TameQIso

open CategoryTheory TauCeti ValuativeRel
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local ZInQ.Contrib.RC53Assist.InnerLimitArith
open ZInQ.Contrib.CloudB3RC53.SwitchInputs ZInQ.Contrib.RC53Assist.TameBijective

/-- **`Hⁿ(G_K, M) = 0` for `n ≥ 3`**, for a nonarchimedean local field `K` of odd residue
characteristic and a finite discrete module `M` of `2`-power exponent. Kind: definition
(statement). -/
def LocalCohVanishGe3Tame : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
    [SMulCommClass (Field.absoluteGaloisGroup K) R M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (Field.absoluteGaloisGroup K) M] [Finite M],
    ringChar 𝓀[K] ≠ 2 → (∃ e : ℕ, ∀ m : M, 2 ^ e • m = 0) →
    ∀ n : ℕ, 3 ≤ n → Subsingleton (contCohomology R (Field.absoluteGaloisGroup K) M n)

/-- **The order of `H²(G_K, M)`**: finite and at most `#M / ((g − 1)M + (Φ − N_q(g))M)`, in the
setting of `TameCochainQuasiIso`. Kind: definition (statement). -/
def LocalH2CardTame : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
    [SMulCommClass (Field.absoluteGaloisGroup K) R M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (Field.absoluteGaloisGroup K) M] [Finite M]
    (φ σ : Field.absoluteGaloisGroup K) (P : Subgroup (Field.absoluteGaloisGroup K))
    (Φ g : M →ₗ[R] M) (q : ℕ), Odd q → (∀ m, Φ m = φ • m) → (∀ m, g m = σ • m) →
    g ∘ₗ g = LinearMap.id → Φ ∘ₗ g = g ∘ₗ Φ → φ * σ * φ⁻¹ = σ ^ q →
    IsArithFrobeniusLift K φ → σ ∈ inertiaSubgroup K → q = Nat.card 𝓀[K] →
    ringChar 𝓀[K] ≠ 2 → P.Normal → IsClosed (P : Set (Field.absoluteGaloisGroup K)) →
    TauCeti.IsProP (ringChar 𝓀[K]) P → P ≤ inertiaSubgroup K →
    (Subgroup.zpowers σ ⊔ P).topologicalClosure = inertiaSubgroup K →
    (∀ x ∈ P, ∀ m : M, x • m = m) → (∃ e : ℕ, ∀ m : M, 2 ^ e • m = 0) →
    Finite (contCohomology R (Field.absoluteGaloisGroup K) M 2) ∧
      Nat.card (contCohomology R (Field.absoluteGaloisGroup K) M 2) ≤
        Nat.card (M ⧸ (LinearMap.range (g - LinearMap.id) ⊔ LinearMap.range (Φ - tameNorm q g)))

/-- **Model one-cocycles come from continuous one-cocycles**: in the setting of
`TameCochainQuasiIso`, every `(v, w)` with `−(g − 1)v + (Φ − N_q(g))w = 0` is `(c(φ), c(σ))` for a
continuous one-cocycle `c`. Kind: definition (statement). -/
def TameH1SurjLocal : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
    [SMulCommClass (Field.absoluteGaloisGroup K) R M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (Field.absoluteGaloisGroup K) M] [Finite M]
    (φ σ : Field.absoluteGaloisGroup K) (P : Subgroup (Field.absoluteGaloisGroup K))
    (Φ g : M →ₗ[R] M) (q : ℕ), Odd q → (∀ m, Φ m = φ • m) → (∀ m, g m = σ • m) →
    g ∘ₗ g = LinearMap.id → Φ ∘ₗ g = g ∘ₗ Φ → φ * σ * φ⁻¹ = σ ^ q →
    IsArithFrobeniusLift K φ → σ ∈ inertiaSubgroup K → q = Nat.card 𝓀[K] →
    ringChar 𝓀[K] ≠ 2 → P.Normal → IsClosed (P : Set (Field.absoluteGaloisGroup K)) →
    TauCeti.IsProP (ringChar 𝓀[K]) P → P ≤ inertiaSubgroup K →
    (Subgroup.zpowers σ ⊔ P).topologicalClosure = inertiaSubgroup K →
    (∀ x ∈ P, ∀ m : M, x • m = m) → (∃ e : ℕ, ∀ m : M, 2 ^ e • m = 0) →
    ∀ v w : M, -(g v - v) + (Φ w - tameNorm q g w) = 0 →
      ∃ c : (contCochains R (Field.absoluteGaloisGroup K) M).X 1,
        ((contCochains R (Field.absoluteGaloisGroup K) M).d 1 2).hom c = 0 ∧
          evalOne R M φ c = v ∧ evalOne R M σ c = w

end ZInQ.Contrib.Ms7Mx.R17.TameQIso

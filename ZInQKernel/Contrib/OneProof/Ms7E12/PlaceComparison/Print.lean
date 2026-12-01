import ZInQKernel.Contrib.OneProof.Ms3Calibration.PlaceDictionary

/-!
# The printed input of row 44: completions of `K = ℚ(√k)` inside `ℚ_pˢ`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4005–4021): the
place dictionaries of the calibration leaf compare the localization at an embedding
`τ : ℚˢ → ℚ_pˢ` with the localization at a place `w` of `K = ℚ(√k)`.

This file states the purely field-theoretic classical input that the comparison data
`KcEmbeddingComparison`, `KcPlaceComparisonS` are reduced to (the reduction is PROVED in
`PlaceComparison.Reduction`).

* `locField k τ`: the local field `ℚ_p(τ √k)` inside `ℚ_pˢ`.
* `CompletionMatch k τ w`: a ring isomorphism `j : K_w ≃ ℚ_p(τ √k)` extending `τ|_K`, i.e. the
  closure of `τ(K)` in `ℚ_pˢ` is the completion of `K` at `w`.
* `LocalCompletionPrint k` (PRINT, UNREAD): (A) every embedding `τ : ℚˢ → ℚ_pˢ` induces a place
  `w ∣ p` of `K` with a completion match at `τ`, `w`; (B) every place `w` of `K` lies above a
  prime `p` and is induced by some embedding `τ : ℚˢ → ℚ_pˢ` with a completion match.

Classical source (UNREAD; locators not checked): Neukirch, *Algebraic Number Theory*, Ch. II, §8,
Extension Theorem (8.1) and Proposition (8.2)/(8.3) (the valuations of `K = ℚ(α)` above `p`
correspond to the conjugacy classes of embeddings `τ : K → ℚ̄_p`, and the completion is
`K_w = ℚ_p(τ α)`); Cassels–Fröhlich, *Algebraic Number Theory*, Ch. II (Cassels, *Global
fields*), §10.

Kind: definitions (one PRINT statement). Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent (SepEmb sqrtK)
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)

/-- **The local field `ℚ_p(τ √k)`** inside `ℚ_pˢ`, for an embedding `τ : ℚˢ → ℚ_pˢ`.
Kind: definition. -/
abbrev locField (k : ℤ) {p : Nat.Primes} (τ : SepEmb ℚ (QpCompletion p)) :
    IntermediateField (QpCompletion p) (SeparableClosure (QpCompletion p)) :=
  IntermediateField.adjoin (QpCompletion p) {τ (sqrtK k)}

/-- **A completion match at `τ` and `w`**: a ring isomorphism `j : K_w ≃ ℚ_p(τ √k)` restricting to
`τ` on `K = ℚ(√k)`. Kind: definition (the statement). -/
def CompletionMatch (k : ℤ) {p : Nat.Primes} (τ : SepEmb ℚ (QpCompletion p))
    (w : HeightOneSpectrum (𝓞 (QuadraticField k))) : Prop :=
  ∃ j : w.adicCompletion (QuadraticField k) ≃+* locField k τ,
    ∀ x : QuadraticField k,
      (j (algebraMap (QuadraticField k) (w.adicCompletion (QuadraticField k)) x) :
        SeparableClosure (QpCompletion p)) = τ (x : SeparableClosure ℚ)

/-- **PRINT (UNREAD) — places of `K = ℚ(√k)` and embeddings into `ℚ_pˢ`** (Neukirch, *Algebraic
Number Theory*, Ch. II, §8, (8.1)–(8.3); locators not checked).

(A) Every embedding `τ : ℚˢ → ℚ_pˢ` induces a place `w` of `K` above `p` (the valuation
`x ↦ |τ x|_p`), and the closure `ℚ_p(τ √k)` of `τ(K)` is the completion `K_w`, by an isomorphism
extending `τ|_K`.
(B) Every place `w` of `K` lies above some prime `p` and is induced in this way by some embedding
`τ : ℚˢ → ℚ_pˢ`.

Kind: definition (the printed statement; a hypothesis of the reduction). -/
def LocalCompletionPrint (k : ℤ) : Prop :=
  (∀ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
    ∃ w : HeightOneSpectrum (𝓞 (QuadraticField k)),
      ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal ∧ CompletionMatch k τ w) ∧
  ∀ w : HeightOneSpectrum (𝓞 (QuadraticField k)),
    ∃ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
      ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal ∧ CompletionMatch k τ w

end ZInQ.Contrib.OneProof.Ms7E12

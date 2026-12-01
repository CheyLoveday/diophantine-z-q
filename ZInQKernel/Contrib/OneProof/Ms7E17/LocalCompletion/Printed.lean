import ZInQKernel.Contrib.OneProof.Ms7E17.LocalCompletion.Embedding

/-!
# Row 44: `LocalCompletionPrint k` from Ostrowski's printed theorem on places and embeddings

* `OstrowskiPlaceFromEmbedding k` (PRINT): Ostrowski, *Untersuchungen zur arithmetischen
  Theorie der Körper. Teil I*, Math. Z. 39 (1935), §4, Satz III (p. 301): every place of an
  algebraic number field above `p` is induced by an embedding of the field into an algebraic
  closure of the completion `ℚ_p`. Stated for `K = ℚ(√k)`, non-archimedean case only, with the
  base specialized to `ℚ_p` and the algebraic closure realized as `ℚ_pˢ` (characteristic `0`);
  "induced" means that the valuation `w` and `x ↦ ‖σ x‖` have the same elements of value `< 1`
  (equivalence of valuations). The norm on `ℚ_pˢ` is the extension of `|·|_p` (unique by §3,
  Satz IV, p. 299; in Mathlib it is the spectral norm, see `norm_algebraMap_Qp`).
* Part (A) (`exists_place_of_emb`) needs no print: the unique extension of `|·|_p`, the
  completeness of `ℚ_p(τ √k)` (Ostrowski 1917, Satz 1) and the uniqueness of completions are all
  available in Mathlib, and the prime ideal is `{α : |α| < 1}` (Artin 1932, p. 158) by
  construction.
* Part (B) (`partB_of_printed`) uses the print, the extension of `σ : K → ℚ_pˢ` to `ℚˢ`
  (`ℚ_pˢ` is algebraically closed) and part (A).
* `localCompletionPrint_of_printed`: the adapter. `hLC_of_printed`: the consumer form
  (`∀ k < 0`).
* Satisfiability (`ostrowskiPlaceFromEmbedding_at_emb`, `ostrowski_check_neg_one_two`,
  `ostrowski_check_neg_one_five`): for every `k` and `p` there is a place `w ∣ p` at which the
  conclusion of the print holds; instantiated at `k = -1`, `p = 2` and `p = 5`.

Kinds: one PRINT definition; everything else PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent (SepEmb sqrtK)
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)
open ZInQ.Contrib.OneProof.Ms7E12 (locField CompletionMatch LocalCompletionPrint)

/-- **PRINT — Ostrowski 1935, Math. Z. 39, §4, Satz III (p. 301)**, non-archimedean case, base
specialized to `ℚ_p`, field `K = ℚ(√k)`: every place `w` of `K` above `p` is induced by an
embedding `σ : K → ℚ_pˢ` (into the algebraic closure of the completion), i.e. `w` and
`x ↦ ‖σ x‖` are equivalent valuations (same elements of value `< 1`). Kind: definition (the
printed statement). -/
def OstrowskiPlaceFromEmbedding (k : ℤ) : Prop :=
  ∀ (p : Nat.Primes) (w : HeightOneSpectrum (𝓞 (QuadraticField k))),
    ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal →
    ∃ σ : QuadraticField k →ₐ[ℚ] SeparableClosure (QpCompletion p),
      ∀ x : QuadraticField k, w.valuation (QuadraticField k) x < 1 ↔ ‖σ x‖ < 1

/-- The norm on `ℚ_pˢ` extends `|·|_p`. PROVED. -/
theorem norm_algebraMap_Qp (p : Nat.Primes) (c : QpCompletion p) :
    ‖algebraMap (QpCompletion p) (SeparableClosure (QpCompletion p)) c‖ = ‖c‖ :=
  norm_algebraMap' _ c

/-- Every place of `K` lies above a rational prime. PROVED. -/
theorem exists_prime_mem (k : ℤ) (w : HeightOneSpectrum (𝓞 (QuadraticField k))) :
    ∃ p : Nat.Primes, ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal := by
  obtain ⟨q, -, -, hq, hqp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow (S := 𝓞 (QuadraticField k))
    w.asIdeal
  exact ⟨⟨q, hqp⟩, hq⟩

/-- Every embedding `σ : K → ℚ_pˢ` extends to `ℚˢ → ℚ_pˢ`. PROVED. -/
theorem exists_sepEmb_extending (k : ℤ) (p : Nat.Primes)
    (σ : QuadraticField k →ₐ[ℚ] SeparableClosure (QpCompletion p)) :
    ∃ τ : SepEmb ℚ (QpCompletion p),
      ∀ x : QuadraticField k, τ (x : SeparableClosure ℚ) = σ x := by
  have : IsAlgClosed (SeparableClosure (QpCompletion p)) :=
    IsSepClosed.isAlgClosed_of_perfectField _
  let _ : Algebra (QuadraticField k) (SeparableClosure (QpCompletion p)) := σ.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic (QuadraticField k) (SeparableClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (QuadraticField k)
  have : Module.IsTorsionFree (QuadraticField k) (SeparableClosure ℚ) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree (QuadraticField k) (SeparableClosure (QpCompletion p)) :=
    DivisionSemiring.to_moduleIsTorsionFree
  let ψ : SeparableClosure ℚ →ₐ[QuadraticField k] SeparableClosure (QpCompletion p) :=
    IsAlgClosed.lift
  refine ⟨ψ.toRingHom.toRatAlgHom, fun x => ?_⟩
  exact ψ.commutes x

/-- **Part (B) from the print**: every place `w` of `K` lies above a prime `p` and has a
completion match at some `τ : ℚˢ → ℚ_pˢ`. PROVED. -/
theorem partB_of_printed (k : ℤ) (hO : OstrowskiPlaceFromEmbedding k)
    (w : HeightOneSpectrum (𝓞 (QuadraticField k))) :
    ∃ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
      ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal ∧ CompletionMatch k τ w := by
  obtain ⟨p, hp⟩ := exists_prime_mem k w
  obtain ⟨σ, hσ⟩ := hO p w hp
  obtain ⟨τ, hτ⟩ := exists_sepEmb_extending k p σ
  obtain ⟨w', -, hw', -, hm'⟩ := exists_place_of_emb k τ
  have hww' : w = w' := by
    apply HeightOneSpectrum.ext
    ext r
    rw [hw', hτ, ← hσ, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨p, τ, hp, hww' ▸ hm'⟩

/-- **Adapter (row 44)**: `LocalCompletionPrint k` from Ostrowski's Satz III. PROVED. -/
theorem localCompletionPrint_of_printed (k : ℤ) (hO : OstrowskiPlaceFromEmbedding k) :
    LocalCompletionPrint k := by
  refine ⟨fun p τ => ?_, partB_of_printed k hO⟩
  obtain ⟨w, hp, -, -, hm⟩ := exists_place_of_emb k τ
  exact ⟨w, hp, hm⟩

/-- **The consumer form** (`hLC` of the E12 final assembly). PROVED. -/
theorem hLC_of_printed (hO : ∀ k : ℤ, k < 0 → OstrowskiPlaceFromEmbedding k) :
    ∀ k : ℤ, k < 0 → LocalCompletionPrint k :=
  fun k hk => localCompletionPrint_of_printed k (hO k hk)

/-- An embedding `ℚˢ → ℚ_pˢ` exists. PROVED. -/
theorem nonempty_sepEmb (p : Nat.Primes) : Nonempty (SepEmb ℚ (QpCompletion p)) := by
  have : IsAlgClosed (SeparableClosure (QpCompletion p)) :=
    IsSepClosed.isAlgClosed_of_perfectField _
  have : Module.IsTorsionFree ℚ (SeparableClosure ℚ) := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree ℚ (SeparableClosure (QpCompletion p)) :=
    DivisionSemiring.to_moduleIsTorsionFree
  exact ⟨IsAlgClosed.lift⟩

/-- **Satisfiability of the print**: for every `k` and `p` there is a place `w ∣ p` of `K`
(so the hypothesis of the print is satisfiable) at which its conclusion holds. PROVED. -/
theorem ostrowskiPlaceFromEmbedding_at_emb (k : ℤ) (p : Nat.Primes) :
    ∃ w : HeightOneSpectrum (𝓞 (QuadraticField k)),
      ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal ∧
      ∃ σ : QuadraticField k →ₐ[ℚ] SeparableClosure (QpCompletion p),
        ∀ x : QuadraticField k, w.valuation (QuadraticField k) x < 1 ↔ ‖σ x‖ < 1 := by
  obtain ⟨τ⟩ := nonempty_sepEmb p
  obtain ⟨w, hp, -, hv, -⟩ := exists_place_of_emb k τ
  exact ⟨w, hp, τ.comp (IsScalarTower.toAlgHom ℚ (QuadraticField k) (SeparableClosure ℚ)), hv⟩

/-- Satisfiability check at `k = -1`, `p = 2` (ramified). PROVED. -/
theorem ostrowski_check_neg_one_two :
    ∃ w : HeightOneSpectrum (𝓞 (QuadraticField (-1))),
      (((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ) : 𝓞 (QuadraticField (-1))) ∈ w.asIdeal ∧
      ∃ σ : QuadraticField (-1) →ₐ[ℚ] SeparableClosure (QpCompletion ⟨2, Nat.prime_two⟩),
        ∀ x : QuadraticField (-1), w.valuation (QuadraticField (-1)) x < 1 ↔ ‖σ x‖ < 1 :=
  ostrowskiPlaceFromEmbedding_at_emb (-1) ⟨2, Nat.prime_two⟩

/-- Satisfiability check at `k = -1`, `p = 5` (split). PROVED. -/
theorem ostrowski_check_neg_one_five :
    ∃ w : HeightOneSpectrum (𝓞 (QuadraticField (-1))),
      (((⟨5, Nat.prime_five⟩ : Nat.Primes) : ℕ) : 𝓞 (QuadraticField (-1))) ∈ w.asIdeal ∧
      ∃ σ : QuadraticField (-1) →ₐ[ℚ] SeparableClosure (QpCompletion ⟨5, Nat.prime_five⟩),
        ∀ x : QuadraticField (-1), w.valuation (QuadraticField (-1)) x < 1 ↔ ‖σ x‖ < 1 :=
  ostrowskiPlaceFromEmbedding_at_emb (-1) ⟨5, Nat.prime_five⟩

end ZInQ.Contrib.OneProof.Ms7E17

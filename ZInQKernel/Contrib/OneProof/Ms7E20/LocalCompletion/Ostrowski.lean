import ZInQKernel.Contrib.OneProof.Ms7E17.LocalCompletion.Printed

/-!
# Row 44 without a print: every place of `ℚ(√k)` above `p` comes from an embedding into `ℚ_pˢ`

E17 reduced `LocalCompletionPrint k` to the printed statement `OstrowskiPlaceFromEmbedding k`
(Ostrowski 1935, §4, Satz III). This file proves that statement outright.

Argument (Neukirch, *Algebraic Number Theory*, Ch. I, Proposition 9.1, transitivity of
the Galois action on the primes above `p`; Ch. II, Proposition 8.1, for the places given by
embeddings):

* Some embedding `τ₀ : ℚˢ → ℚ_pˢ` exists, and E17's part (A) attaches to it a place `w' ∣ p`
  of `K = ℚ(√k)` whose prime ideal is `{r ∈ 𝓞 K : ‖τ₀ r‖ < 1}`.
* `K/ℚ` is Galois (degree `1` or `2`, characteristic `0`: `isGalois_adjoin_sq`), so the Galois
  group acts transitively on the primes of `𝓞 K` above `p` (Mathlib,
  `Ideal.exists_comap_galRestrict_eq`): `w = g⁻¹ w'` for some `g ∈ Gal(K/ℚ)`.
* `σ := τ₀|_K ∘ g` then has `{r : ‖σ r‖ < 1} = w`, and `‖σ r‖ ≤ 1` on `𝓞 K`; E17's
  `valuation_lt_one_iff_norm_lt_one` passes from integers to all of `K`.

Kinds: everything PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E20

open NumberField IsDedekindDomain Polynomial IntermediateField
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent (SepEmb sqrtK sqrtK_sq)
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)
open ZInQ.Contrib.OneProof.Ms7E12 (LocalCompletionPrint)

/-! ### Generic part: number fields Galois over `ℚ` -/

section Generic

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- A prime of `𝓞 K` containing the rational prime `p` lies over `pℤ`. PROVED. -/
theorem span_eq_under_of_mem (P : HeightOneSpectrum (𝓞 K)) (p : ℕ) (hp : p.Prime)
    (hP : (p : 𝓞 K) ∈ P.asIdeal) :
    Ideal.span {(p : ℤ)} = P.asIdeal.under ℤ := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  refine hmax.eq_of_le Ideal.IsPrime.ne_top' ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  show algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P.asIdeal
  simpa using hP

/-- **Transitivity of the Galois action on the primes above `p`** (Neukirch, Ch. I, Prop. 9.1),
in the form used below: two primes `P`, `Q` of `𝓞 K` above `p` differ by an element of
`Gal(K/ℚ)`. PROVED (Mathlib). -/
theorem exists_galRestrict_conj [IsGalois ℚ K] (P Q : HeightOneSpectrum (𝓞 K)) (p : ℕ)
    (hp : p.Prime) (hP : (p : 𝓞 K) ∈ P.asIdeal) (hQ : (p : 𝓞 K) ∈ Q.asIdeal) :
    ∃ g : K ≃ₐ[ℚ] K, ∀ r : 𝓞 K,
      r ∈ Q.asIdeal ↔ galRestrict ℤ ℚ K (𝓞 K) g r ∈ P.asIdeal := by
  have h1 : P.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    ⟨P.isPrime, ⟨span_eq_under_of_mem P p hp hP⟩⟩
  have h2 : Q.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    ⟨Q.isPrime, ⟨span_eq_under_of_mem Q p hp hQ⟩⟩
  obtain ⟨g, hg⟩ := Ideal.exists_comap_galRestrict_eq ℤ ℚ K (𝓞 K) h1 h2
  refine ⟨g, fun r => ?_⟩
  rw [← hg, Ideal.mem_comap]

/-- **From one embedding to all places above `p`.** If `f₀ : K → L` (ultrametric `L`) cuts out
the prime `P ∣ p` as `{r : ‖f₀ r‖ < 1}`, then every prime `Q ∣ p` is cut out the same way by
`f₀ ∘ g` for some `g ∈ Gal(K/ℚ)`, and `Q`'s valuation and `‖f₀ (g ·)‖` have the same elements of
value `< 1`. PROVED. -/
theorem exists_algHom_of_one_algHom [IsGalois ℚ K] {L : Type*} [NormedField L]
    [IsUltrametricDist L] [Algebra ℚ L] (f₀ : K →ₐ[ℚ] L) (P Q : HeightOneSpectrum (𝓞 K))
    (p : ℕ) (hp : p.Prime)
    (hP₀ : ∀ r : 𝓞 K, r ∈ P.asIdeal ↔ ‖f₀ (algebraMap (𝓞 K) K r)‖ < 1)
    (hP : (p : 𝓞 K) ∈ P.asIdeal) (hQ : (p : 𝓞 K) ∈ Q.asIdeal) :
    ∃ σ : K →ₐ[ℚ] L, ∀ x : K, Q.valuation K x < 1 ↔ ‖σ x‖ < 1 := by
  obtain ⟨g, hg⟩ := exists_galRestrict_conj P Q p hp hP hQ
  refine ⟨f₀.comp (g : K →ₐ[ℚ] K), fun x => ?_⟩
  refine Ms7E17.valuation_lt_one_iff_norm_lt_one
    (f₀.comp (g : K →ₐ[ℚ] K)).toRingHom Q (fun r => ?_) (fun r => ?_) x
  · exact Ms7E17.norm_le_one_of_isIntegral_int _
      ((RingOfIntegers.isIntegral_coe r).map (f₀.comp (g : K →ₐ[ℚ] K)).toRingHom.toIntAlgHom)
  · have h := algebraMap_galRestrict_apply ℤ (K := ℚ) (L := K) (B := 𝓞 K) g r
    change ‖f₀ (g (algebraMap (𝓞 K) K r))‖ < 1 ↔ _
    rw [← h, ← hP₀, hg]

end Generic

/-- **`F(α)/F` is Galois when `α² ∈ F`** (characteristic `0`): the degree is `1` or `2`, and a
quadratic extension is normal. PROVED. -/
theorem isGalois_adjoin_sq {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    (α : E) (a : F) (hα : α ^ 2 = algebraMap F E a) : IsGalois F F⟮α⟯ := by
  have hint : IsIntegral F α := by
    refine ⟨X ^ 2 - C a, monic_X_pow_sub_C a (by norm_num), ?_⟩
    simp [hα]
  have hle : Module.finrank F F⟮α⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    have hdvd : minpoly F α ∣ X ^ 2 - C a := minpoly.dvd F α (by simp [hα])
    have hne : (X ^ 2 - C a : F[X]) ≠ 0 := (monic_X_pow_sub_C a (by norm_num)).ne_zero
    calc (minpoly F α).natDegree ≤ (X ^ 2 - C a : F[X]).natDegree :=
          natDegree_le_of_dvd hdvd hne
      _ = 2 := natDegree_X_pow_sub_C
  have : FiniteDimensional F F⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hpos : 0 < Module.finrank F F⟮α⟯ := Module.finrank_pos
  rcases (show Module.finrank F F⟮α⟯ = 1 ∨ Module.finrank F F⟮α⟯ = 2 by omega) with h | h
  · exact IsGalois.of_algEquiv ((Algebra.botEquiv F F⟮α⟯).symm.trans ((Subalgebra.equivOfEq _ _
      (Subalgebra.bot_eq_top_of_finrank_eq_one h)).trans Subalgebra.topEquiv))
  · have : Algebra.IsQuadraticExtension F F⟮α⟯ := ⟨h⟩
    have := Algebra.IsQuadraticExtension.normal F F⟮α⟯
    exact { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField, to_normal := this }

/-! ### `K = ℚ(√k)` -/

/-- `ℚ(√k)/ℚ` is Galois. PROVED. -/
theorem isGalois_quadraticField (k : ℤ) : IsGalois ℚ (QuadraticField k) :=
  isGalois_adjoin_sq (sqrtK k) (k : ℚ) (sqrtK_sq k)

/-- **Ostrowski 1935, §4, Satz III, for `ℚ(√k)` (E17's printed leaf of row 44), PROVED**: every
place `w` of `K = ℚ(√k)` above `p` is induced by an embedding `σ : K → ℚ_pˢ`. PROVED. -/
theorem ostrowskiPlaceFromEmbedding_proof (k : ℤ) : Ms7E17.OstrowskiPlaceFromEmbedding k := by
  intro p w hp
  have := isGalois_quadraticField k
  obtain ⟨τ⟩ := Ms7E17.nonempty_sepEmb p
  obtain ⟨w', hp', hmem, -, -⟩ := Ms7E17.exists_place_of_emb k τ
  exact exists_algHom_of_one_algHom
    (τ.comp (IsScalarTower.toAlgHom ℚ (QuadraticField k) (SeparableClosure ℚ))) w' w p p.2
    hmem hp' hp

/-- **Row 44 with no print**: `LocalCompletionPrint k` for every `k`. PROVED. -/
theorem localCompletionPrint_proof (k : ℤ) : LocalCompletionPrint k :=
  Ms7E17.localCompletionPrint_of_printed k (ostrowskiPlaceFromEmbedding_proof k)

/-- **The consumer form** (`hLC` of the E12 final assembly) with no print. PROVED. -/
theorem hLC_proof : ∀ k : ℤ, k < 0 → LocalCompletionPrint k :=
  fun k _ => localCompletionPrint_proof k

end ZInQ.Contrib.OneProof.Ms7E20

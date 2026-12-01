import Mathlib

/-!
# Every prime above `2` of a number field is the place of an embedding into `ℚ̄₂`

For an embedding `τ : F → ℚ̄₂` the integers sent into the open unit ball form a prime above `2`.
Every prime `v` above `2` arises: take a Galois number field `L ⊇ F` (a normal closure), any
embedding `τ₁ : L → ℚ̄₂`, a prime `W` of `𝓞_L` above `v` (going up), and an automorphism `g` with
`g • W = W₁` (transitivity of the Galois group on the primes above `2`, in Mathlib); then
`τ₁ ∘ g⁻¹` restricted to `F` has place `v`.

Main result: **`exists_embedding_padicAlgCl_place`** (PROVED).
-/

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms3AddrEven.PlaceEmb

/-- An element of `ℚ̄₂` integral over `ℤ` has norm at most one (ultrametric inequality). -/
lemma norm_le_one_of_isIntegral {x : PadicAlgCl 2} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨p, hpm, hp⟩ := hx
  by_contra h
  push Not at h
  set n := p.natDegree with hn
  have hsum := congrArg (Polynomial.eval₂ (algebraMap ℤ (PadicAlgCl 2)) x) hpm.as_sum
  rw [hp] at hsum
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hsum
  have hn0 : n ≠ 0 := by
    intro h0
    rw [← hn, h0] at hsum
    simp at hsum
  have hxn : x ^ n = -∑ i ∈ Finset.range n, (algebraMap ℤ (PadicAlgCl 2)) (p.coeff i) * x ^ i := by
    rw [← hn] at hsum
    linear_combination hsum.symm
  have hle : ‖x ^ n‖ ≤ ‖x‖ ^ (n - 1) := by
    rw [hxn, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    intro i hi
    rw [norm_mul, norm_pow]
    have hc : ‖(algebraMap ℤ (PadicAlgCl 2)) (p.coeff i)‖ ≤ 1 := by
      rw [eq_intCast]
      exact IsUltrametricDist.norm_intCast_le_one _ _
    have hi' : i ≤ n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    calc ‖(algebraMap ℤ (PadicAlgCl 2)) (p.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) := by
          gcongr
          · exact h.le
      _ = ‖x‖ ^ (n - 1) := one_mul _
  rw [norm_pow] at hle
  have hlt : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ h (by omega)
  linarith

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
lemma norm_le_one (τ : K →+* PadicAlgCl 2) (a : 𝓞 K) : ‖τ (a : K)‖ ≤ 1 :=
  norm_le_one_of_isIntegral ((RingOfIntegers.isIntegral_coe a).map τ.toIntAlgHom)

/-- The prime ideal of integers sent into the open unit ball by an embedding. -/
def placeIdeal (τ : K →+* PadicAlgCl 2) : Ideal (𝓞 K) where
  carrier := {a | ‖τ (a : K)‖ < 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
    calc ‖τ c‖ * ‖τ a‖ ≤ 1 * ‖τ a‖ := by gcongr; exact norm_le_one τ c
      _ < 1 := by simpa using ha

lemma mem_placeIdeal (τ : K →+* PadicAlgCl 2) (a : 𝓞 K) :
    a ∈ placeIdeal τ ↔ ‖τ (a : K)‖ < 1 := Iff.rfl

lemma placeIdeal_isPrime (τ : K →+* PadicAlgCl 2) : (placeIdeal τ).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_placeIdeal]
    simp
  · intro a b hab
    rw [mem_placeIdeal, mem_placeIdeal]
    rw [mem_placeIdeal] at hab
    simp only [map_mul, norm_mul] at hab
    by_contra hc
    push Not at hc
    nlinarith [hc.1, hc.2]

lemma two_mem_placeIdeal (τ : K →+* PadicAlgCl 2) : (2 : 𝓞 K) ∈ placeIdeal τ := by
  rw [mem_placeIdeal]
  have h1 : τ ((2 : 𝓞 K) : K) = algebraMap ℚ_[2] (PadicAlgCl 2) ((2 : ℕ) : ℚ_[2]) := by
    have h : ((2 : 𝓞 K) : K) = 2 := map_ofNat _ 2
    rw [h, map_ofNat, Nat.cast_ofNat, map_ofNat]
  rw [h1, PadicAlgCl.norm_extends, Padic.norm_p]
  norm_num

/-- A prime of `ℤ` containing `2` is `(2)`. -/
lemma int_prime_eq (p : Ideal ℤ) [hp : p.IsPrime] (h2 : (2 : ℤ) ∈ p) :
    p = Ideal.span {2} := by
  have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  exact (hmax.eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h2)).symm

theorem main_aux (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois ℚ L]
    (v : HeightOneSpectrum (𝓞 F)) (h2 : (2 : 𝓞 F) ∈ v.asIdeal) :
    ∃ τ : F →+* PadicAlgCl 2, ∀ a : 𝓞 F, a ∈ v.asIdeal ↔ ‖τ (a : F)‖ < 1 := by
  let τ₁ : L →+* PadicAlgCl 2 :=
    (IsAlgClosed.lift (R := ℚ) (S := L) (M := PadicAlgCl 2)).toRingHom
  let W₁ := placeIdeal τ₁
  have hW₁ : W₁.IsPrime := placeIdeal_isPrime τ₁
  obtain ⟨W, -, hWp, hW⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    v.asIdeal ⊥ (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
  have := hWp
  have hunder : Ideal.under ℤ W₁ = Ideal.under ℤ W := by
    rw [int_prime_eq (Ideal.under ℤ W₁), int_prime_eq (Ideal.under ℤ W)]
    · rw [← Ideal.under_under (B := 𝓞 F), hW]
      rw [Ideal.under, Ideal.mem_comap]
      simpa using h2
    · rw [Ideal.under, Ideal.mem_comap]
      simpa using two_mem_placeIdeal τ₁
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 L) (L ≃ₐ[ℚ] L) W₁ W hunder
  refine ⟨τ₁.comp ((g⁻¹ : L ≃ₐ[ℚ] L).toRingHom.comp (algebraMap F L)), fun a => ?_⟩
  rw [← hW, Ideal.under, Ideal.mem_comap, hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    mem_placeIdeal]
  rfl

end ZInQ.Contrib.OneProof.Ms3AddrEven.PlaceEmb

namespace ZInQ.Contrib.OneProof.Ms3AddrEven

/-- Every height-one prime above `2` of a number field is the place of some embedding into `ℚ̄₂`. -/
theorem exists_embedding_padicAlgCl_place (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (h2 : (2 : 𝓞 F) ∈ v.asIdeal) :
    ∃ τ : F →+* PadicAlgCl 2, ∀ a : 𝓞 F, a ∈ v.asIdeal ↔ ‖τ (a : F)‖ < 1 := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)
  have : IsAlgClosure ℚ (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ (AlgebraicClosure F) := IsAlgClosure.normal ℚ _
  have : NumberField (IntermediateField.normalClosure ℚ F (AlgebraicClosure F)) := ⟨⟩
  have : IsGalois ℚ (IntermediateField.normalClosure ℚ F (AlgebraicClosure F)) := ⟨⟩
  exact PlaceEmb.main_aux F (IntermediateField.normalClosure ℚ F (AlgebraicClosure F)) v h2

end ZInQ.Contrib.OneProof.Ms3AddrEven

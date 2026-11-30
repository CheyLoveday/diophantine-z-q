import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEval

/-!
# Appendix E, Lane RC-even: the cyclotomic (κ-free) evaluation maps on `ℤ₂[[T]]`

Mathlib only beyond `AppEKatoEval`. On `𝐇¹(T₂E′(χ)) = 𝐇¹(V(f)(1) ⊗ χ)` the twisted specialization
at a finite-order character `χ′` of `G_∞` is semilinear along `σ ↦ χ′(σ)^{∓1}`, a character of
finite order; no cyclotomic factor `κ` occurs (that factor belongs to `𝐇¹(V(f))`, before the first
arrow of (13.7.1)). With `1 + T = [5]`, evaluation at such a character is `T ↦ u − 1` for a
`2`-power root of unity `u` (`katoEvPointNat`).

Construction, as in `AppEKatoEval`: `u − 1` is a root of the distinguished polynomial
`h_n = (X + 1) ^ (2 ^ n) − 1` (`katoDistNat`), and Weierstrass division gives
`ℤ₂[[T]]/(h_n) ≃ ℤ₂[T]/(h_n)`. All PROVED:

* `katoDistNat_isDistinguishedAt`: `h_n` is distinguished at `2ℤ₂`;
* `katoEvPSNat`: the ring hom `ℤ₂[[T]] → F̄`, `T ↦ u − 1`, with `katoEvPSNat_C`, `katoEvPSNat_X`,
  `katoEvPSNat_coe`; `katoEvPointNat_injective`;
* `katoOddCharInv`: `u ↦ u⁻¹` on `2`-power roots of unity;
* `katoPowerSeries_ringHom_ext`: two ring homs out of `ℤ₂[[T]]` agreeing on constants and on `T`,
  and both killing a distinguished polynomial, are equal.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open PowerSeries

attribute [local instance] Nat.fact_prime_two

/-! ## The distinguished polynomial `h_n = (X + 1) ^ (2 ^ n) − 1` -/

/-- `h_n = (X + 1) ^ (2 ^ n) − 1`. -/
def katoDistNat (n : ℕ) : Polynomial ℤ_[2] := (Polynomial.X + 1) ^ (2 ^ n) - Polynomial.C 1

theorem katoDistNat_natDegree (n : ℕ) : (katoDistNat n).natDegree = 2 ^ n := by
  rw [katoDistNat, Polynomial.natDegree_sub_C, katoMonic_X_add_one.natDegree_pow,
    katoNatDegree_X_add_one, mul_one]

theorem katoDistNat_monic (n : ℕ) : (katoDistNat n).Monic := by
  refine (katoMonic_X_add_one.pow _).sub_of_left (Polynomial.degree_C_le.trans_lt ?_)
  rw [← Polynomial.natDegree_pos_iff_degree_pos, katoMonic_X_add_one.natDegree_pow,
    katoNatDegree_X_add_one, mul_one]
  exact pow_pos two_pos n

/-- **`h_n` is distinguished at `2ℤ₂`** (PROVED). -/
theorem katoDistNat_isDistinguishedAt (n : ℕ) :
    (katoDistNat n).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2]) := by
  refine ⟨⟨fun {k} hk => ?_⟩, katoDistNat_monic n⟩
  rw [katoDistNat_natDegree] at hk
  rw [katoDistNat, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X_add_one_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · simp only [hk0.ne', ↓reduceIte, sub_zero]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact Nat.cast_dvd_cast (Nat.Prime.dvd_choose_pow Nat.prime_two hk0.ne' hk.ne)

/-! ## The evaluation maps -/

/-- The point `t = u − 1`. -/
def katoEvPointNat (u : katoOddChar) : AlgebraicClosure ℚ_[2] := u.1 - 1

/-- **Distinct roots of unity give distinct points** (PROVED). -/
theorem katoEvPointNat_injective : Function.Injective katoEvPointNat := fun _ _ h =>
  Subtype.ext (sub_left_injective h)

/-- **`h_N(u − 1) = 0`** whenever `u ^ (2 ^ N) = 1` (PROVED). -/
theorem katoDistNat_eval₂_of_pow (u : katoOddChar) (N : ℕ) (hN : u.1 ^ (2 ^ N) = 1) :
    (katoDistNat N).eval₂ katoCoeff (katoEvPointNat u) = 0 := by
  rw [katoDistNat, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C, map_one, katoEvPointNat,
    sub_add_cancel, hN, sub_self]

/-- Evaluation `ℤ₂[T]/(h_n) → F̄` at `u − 1`. -/
def katoEvPolyNat (u : katoOddChar) :
    Polynomial ℤ_[2] ⧸ Ideal.span {katoDistNat (katoExp u)} →+* AlgebraicClosure ℚ_[2] :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom katoCoeff (katoEvPointNat u)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, Polynomial.coe_eval₂RingHom, katoDistNat_eval₂_of_pow u _ (katoExp_spec u),
      mul_zero]

theorem katoEvPolyNat_mk (u : katoOddChar) (p : Polynomial ℤ_[2]) :
    katoEvPolyNat u (Ideal.Quotient.mk _ p) = p.eval₂ katoCoeff (katoEvPointNat u) := by
  rw [katoEvPolyNat, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom]

/-- **Evaluation `ℤ₂[[T]] → F̄` at `T ↦ u − 1`**, through `ℤ₂[[T]] → ℤ₂[[T]]/(h_n) ≃ ℤ₂[T]/(h_n)`. -/
def katoEvPSNat (u : katoOddChar) : PowerSeries ℤ_[2] →+* AlgebraicClosure ℚ_[2] :=
  ((katoEvPolyNat u).comp
    (katoDistNat_isDistinguishedAt (katoExp u)).algEquivQuotient.symm.toRingEquiv.toRingHom).comp
    (Ideal.Quotient.mk _)

theorem katoEvPSNat_apply (u : katoOddChar) (f : PowerSeries ℤ_[2]) :
    katoEvPSNat u f = katoEvPolyNat u
      ((katoDistNat_isDistinguishedAt (katoExp u)).algEquivQuotient.symm
        (Ideal.Quotient.mk _ f)) := rfl

/-- **Constants** (PROVED). -/
theorem katoEvPSNat_C (u : katoOddChar) (a : ℤ_[2]) :
    katoEvPSNat u (C a) = algebraMap ℚ_[2] _ (a : ℚ_[2]) := by
  have hC : (C a : PowerSeries ℤ_[2]) = algebraMap ℤ_[2] (PowerSeries ℤ_[2]) a := by
    simp
  have hP : (Polynomial.C a : Polynomial ℤ_[2]) = algebraMap ℤ_[2] (Polynomial ℤ_[2]) a := by
    simp
  rw [katoEvPSNat_apply, hC, Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes,
    ← Ideal.Quotient.mk_algebraMap, ← hP, katoEvPolyNat_mk, Polynomial.eval₂_C, katoCoeff_apply]

/-- **`T ↦ u − 1`** (PROVED). -/
theorem katoEvPSNat_X (u : katoOddChar) : katoEvPSNat u X = katoEvPointNat u := by
  have H := katoDistNat_isDistinguishedAt (katoExp u)
  have h1 : (Ideal.Quotient.mk (Ideal.span {(katoDistNat (katoExp u) : PowerSeries ℤ_[2])}) X) =
      H.algEquivQuotient (Ideal.Quotient.mk _ Polynomial.X) := by
    rw [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    simp
  rw [katoEvPSNat_apply, h1, AlgEquiv.symm_apply_apply, katoEvPolyNat_mk, Polynomial.eval₂_X]

/-- **On polynomials, `katoEvPSNat u` is evaluation at `u − 1`** (PROVED). -/
theorem katoEvPSNat_coe (u : katoOddChar) (p : Polynomial ℤ_[2]) :
    katoEvPSNat u (p : PowerSeries ℤ_[2]) = p.eval₂ katoCoeff (katoEvPointNat u) := by
  have h : (katoEvPSNat u).comp Polynomial.coeToPowerSeries.ringHom =
      Polynomial.eval₂RingHom katoCoeff (katoEvPointNat u) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [katoEvPSNat_C, katoCoeff_apply]
    · simp [katoEvPSNat_X]
  exact RingHom.congr_fun h p

/-- **`[5] = 1 + T ↦ u`** (PROVED). -/
theorem katoEvPSNat_one_add_X (u : katoOddChar) : katoEvPSNat u (1 + X) = u.1 := by
  rw [map_add, map_one, katoEvPSNat_X, katoEvPointNat, add_sub_cancel]

/-- `u ↦ u⁻¹` on `2`-power roots of unity. -/
def katoOddCharInv (u : katoOddChar) : katoOddChar :=
  ⟨u.1⁻¹, katoExp u, by rw [inv_pow, katoExp_spec, inv_one]⟩

theorem katoOddCharInv_val (u : katoOddChar) : (katoOddCharInv u).1 = u.1⁻¹ := rfl

/-- **`u ↦ u⁻¹` is injective** (PROVED). -/
theorem katoOddCharInv_injective : Function.Injective katoOddCharInv := fun _ _ h =>
  Subtype.ext (inv_injective (congrArg Subtype.val h))

/-! ## Uniqueness of ring homs killing a distinguished polynomial -/

/-- **Two ring homs out of `ℤ₂[[T]]` that agree on constants and on `T` and kill a distinguished
polynomial are equal** (PROVED: Weierstrass division reduces every power series to a polynomial
modulo `g`). -/
theorem katoPowerSeries_ringHom_ext {F : Type} [CommRing F] {g : Polynomial ℤ_[2]}
    (hg : g.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2])) (φ ψ : PowerSeries ℤ_[2] →+* F)
    (hφ : φ (g : PowerSeries ℤ_[2]) = 0) (hψ : ψ (g : PowerSeries ℤ_[2]) = 0)
    (hC : ∀ a, φ (C a) = ψ (C a)) (hX : φ X = ψ X) : φ = ψ := by
  have hpoly : φ.comp Polynomial.coeToPowerSeries.ringHom = ψ.comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simpa using hC a
    · simpa using hX
  refine RingHom.ext fun f => ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (hg.algEquivQuotient.symm (Ideal.Quotient.mk _ f))
  have hfp : Ideal.Quotient.mk (Ideal.span {(g : PowerSeries ℤ_[2])}) f =
      Ideal.Quotient.mk _ (p : PowerSeries ℤ_[2]) := by
    have h1 : hg.algEquivQuotient (Ideal.Quotient.mk _ p) =
        Ideal.Quotient.mk (Ideal.span {(g : PowerSeries ℤ_[2])}) (p : PowerSeries ℤ_[2]) := by
      rw [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
      simp
    rw [← h1, hp, AlgEquiv.apply_symm_apply]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hfp)
  have hf : f = (p : PowerSeries ℤ_[2]) + q * (g : PowerSeries ℤ_[2]) := by
    rw [hq, add_sub_cancel]
  have hpe := RingHom.congr_fun hpoly p
  simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] at hpe
  rw [hf, map_add, map_add, map_mul, map_mul, hφ, hψ, mul_zero, mul_zero, add_zero, add_zero, hpe]

end ZInQ.Manuscript.RC.Even.AppE

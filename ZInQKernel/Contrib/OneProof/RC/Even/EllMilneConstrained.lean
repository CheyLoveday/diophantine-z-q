import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneEcurve
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs

/-!
# Theorem 5.3, Lane RC11-even: the constrained Milne nodes at `E_ℓ`

The constrained nodes `MilneEC2Prop81C` and `MilneEC2Prop83C` are defined in
`EllMilneConstrainedDefs.lean`. This file proves their side conditions at `E_ℓ` (PROVED):
`two_mem_ellBadSet`, `good_of_not_mem_ellBadSet` and `ecurve_Δ_unit_outside`. It also gives the
consumers in constrained form, `ecurve_unram_of_milne81C` and `ecurve_charpoly_of_milne83C`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53 Polynomial

/-- `2 ∈ S` for `E_ℓ` (PROVED). -/
theorem two_mem_ellBadSet (ℓ : ℕ) : 2 ∈ ellBadSet ℓ := by
  simp [ellBadSet]

/-- A prime outside `S` is a good place (PROVED). -/
theorem good_of_not_mem_ellBadSet {ℓ p : ℕ} (hℓ0 : ℓ ≠ 0) (hp : p.Prime) (h : p ∉ ellBadSet ℓ) :
    ellPlaceGood ℓ p := by
  intro hdvd
  apply h
  rw [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.mem_primeFactors]
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  rw [h6, mul_assoc] at hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h2 | h3ℓ
  · exact Or.inl (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))
  · rcases (Nat.Prime.dvd_mul hp).mp h3ℓ with h3 | hℓ
    · exact Or.inl (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
    · exact Or.inr ⟨hp, hℓ, hℓ0⟩

/-- **`E_ℓ` has unit discriminant outside `S`** (PROVED). -/
theorem ecurve_Δ_unit_outside {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∉ ellBadSet ℓ → padicValRat p (Ecurve ℓ).Δ = 0 := by
  intro p hp hpS
  have : Fact p.Prime := ⟨hp⟩
  exact ecurve_Δ_padicValRat_eq_zero hℓ (good_of_not_mem_ellBadSet hℓ hp hpS)

/-- **`ℚ(E_ℓ[2ⁿ])` is unramified outside `S`** (PROVED from the constrained Prop. 8.1 node). -/
theorem ecurve_unram_of_milne81C {ℓ : ℕ} [NeZero ℓ]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero (NeZero.ne ℓ)) (ellBadSet ℓ)) :
    @EllUnramifiedOutside (Ecurve ℓ) (AlgebraicClosure ℚ) _ _ _ _
      (ecurve_isElliptic_of_ne_zero (NeZero.ne ℓ)) (ellBadSet ℓ) :=
  hM (ecurveZ ℓ) (ecurveZ_map ℓ) (two_mem_ellBadSet ℓ) (ecurve_Δ_unit_outside (NeZero.ne ℓ))

/-- **The characteristic polynomial of Frobenius at a good place of `E_ℓ`** (PROVED from the
constrained Prop. 8.3 node). -/
theorem ecurve_charpoly_of_milne83C {ℓ : ℕ} [NeZero ℓ]
    (hM : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) {q : ℕ} (hq : q.Prime) (hg : ellPlaceGood ℓ q)
    (σ : Gal(AlgebraicClosure ℚ/ℚ)) (hσ : IsGalArithFrobAt (AlgebraicClosure ℚ) σ q) :
    (ellTateRep ((ecurveZ ℓ).map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap.charpoly =
      X ^ 2 - C (((ellTraceOfFrob (ecurveZ ℓ) q : ℤ)) : ℤ_[2]) * X + C (((q : ℕ)) : ℤ_[2]) := by
  have hgood : ∀ p : ℕ, p.Prime → p ∉ ellBadSet ℓ →
      padicValRat p ((ecurveZ ℓ).map (Int.castRingHom ℚ)).Δ = 0 := by
    rw [ecurveZ_map]
    exact ecurve_Δ_unit_outside (NeZero.ne ℓ)
  exact ecurve_charpoly_of_milne (hM (two_mem_ellBadSet ℓ) hgood) hq hg σ hσ

end ZInQ.Manuscript.RC.Even

import ZInQKernel.Contrib.OneProof.K16KatoPlacePrime

/-! # `hmatch` at `E_ℓ` with the one-directional level hypothesis

`katoK16Ell_hmatch'`: as `katoK16Ell_hmatch` (cp5a), with `hWN : ∀ p prime, p ∣ W.N → p ∣ 6ℓ` (no
squarefreeness of `ℓ`; lane (a)'s `katoLevel_ecurve_dvd`) and
`hgood : ∀ p ∈ prime(F), p ∤ h_x → p ∤ 6ℓ` (from `EllPinnedN` and `unused_disjoint_fixed`).
-/

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Match

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

attribute [local instance] katoK16EllM_neZero

/-- **The place matching `hmatch` at `E_ℓ`, one-directional level hypothesis.** As
`katoK16Ell_hmatch`, with `hWN : p ∣ W.N → p ∣ 6ℓ` (lane (a)'s `katoLevel_ecurve_dvd`, any `ℓ`) and
`hgood : p ∣ F, p ∤ h_x → p ∤ 6ℓ` (under `EllPinnedN`: `p ∤ 2N` by `unused_disjoint_fixed`, and
the odd primes of `6ℓ` divide `N`). -/
theorem katoK16Ell_hmatch' [Fintype (oddClosedSupport ℚ (ellFamilyM ℓ fam))]
    (W : KatoNewformRep (Ecurve ℓ)) (hN0 : W.N ≠ 0)
    (hWN : ∀ p, p.Prime → p ∣ W.N → p ∣ 6 * ℓ)
    (hgood : ∀ p ∈ (familyF fam).primeFactors, ¬ (p : ℤ) ∣ fam.h x → ¬ p ∣ 6 * ℓ)
    [NeZero (fam.h x).natAbs] (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ)
    (hψ : ∀ σ, familyChar Qb fam x σ = ψ (katoCycD (fam.h x).natAbs σ)) :
    ∏ q ∈ Finset.univ.filter
        (fun q : oddClosedSupport ℚ (ellFamilyM ℓ fam) => katoK16EllType ℓ fam x q = .inactiveGood),
      katoK16EllE ℓ fam x 𝔭 q =
    cycToLocalization 𝔭 (∏ p ∈ katoNewPrimes W (fam.h x).natAbs (familyF fam),
      katoEulerFactorD (W.a p) (katoPsiAt ψ p) p) := by
  rw [map_prod]
  have hmem : ∀ q : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      katoK16EllType ℓ fam x q = .inactiveGood ↔
        ellPlaceGood ℓ (katoPlaceP q) ∧ ¬ ((katoPlaceP q : ℕ) : ℤ) ∣ fam.h x := by
    intro q
    rw [katoK16EllType, katoPlace_card, ellPlaceType_inactiveGood_iff]
  have hodd : ∀ q : oddClosedSupport ℚ (ellFamilyM ℓ fam), katoPlaceP q ≠ 2 := by
    intro q h
    have := k16Place_q_odd ℚ q (katoGapAΩ ℚ q) (katoGapAΩ' ℚ q)
    rw [katoPlace_card, h] at this
    exact (Nat.not_even_iff_odd.mpr this) even_two
  refine Finset.prod_nbij (fun q => katoPlaceP q) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, hmem] at hq
    obtain ⟨-, hg, hnd⟩ := hq
    have hp := katoPlaceP_prime q
    have hdel : katoPlaceP q ∈ ellDeletedPlaces ℓ fam := by
      rw [ellDeletedPlaces, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, katoPlaceP_dvd q, ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩, hodd q⟩
    have hF := dvd_familyF_of_good_mem hdel hg
    rw [katoNewPrimes, Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    refine ⟨⟨hp, hF, familyF_ne_zero fam⟩, fun ⟨_, hdvd, _⟩ => ?_⟩
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h2d | hN
    · rcases (Nat.Prime.dvd_mul hp).mp h2d with h2 | hd
      · exact hodd q ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hnd (Int.natCast_dvd.mpr hd)
    · exact hg (hWN _ hp hN)
  · intro q _ q' _ h
    exact katoPlaceP_injective h
  · intro p hp
    rw [Finset.mem_coe, katoNewPrimes, Finset.mem_sdiff, Nat.mem_primeFactors,
      Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpF, -⟩, hn⟩ := hp
    have hne : 2 * (fam.h x).natAbs * W.N ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne _)) hN0
    have hnot : ¬ p ∣ 2 * (fam.h x).natAbs * W.N := fun hdvd => hn ⟨hpp, hdvd, hne⟩
    have hp2 : p ≠ 2 := fun h => hnot (by rw [h, mul_assoc]; exact dvd_mul_right 2 _)
    have hpM : p ∣ ellFamilyM ℓ fam := dvd_mul_of_dvd_right hpF _
    obtain ⟨q, hq⟩ := katoPlace_exists hpp hp2 hpM
    refine ⟨q, ?_, hq⟩
    rw [Finset.mem_coe, Finset.mem_filter, hmem, hq]
    have hFp : p ∈ (familyF fam).primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpF, familyF_ne_zero fam⟩
    have hnd : ¬ (p : ℤ) ∣ fam.h x := fun hd =>
      hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hd) 2) _)
    exact ⟨Finset.mem_univ _, hgood p hFp hnd, hnd⟩
  · intro q hq
    rw [Finset.mem_filter, hmem] at hq
    obtain ⟨-, hg, hnd⟩ := hq
    have hp := katoPlaceP_prime q
    have hpd : Nat.Coprime (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))) (fam.h x).natAbs := by
      rw [katoPlace_card]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => hnd (Int.natCast_dvd.mpr hd))
    have ha : W.a (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))) =
        ellTraceOfFrob (ecurveZ ℓ) (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))) := by
      rw [katoPlace_card]
      exact W.a_good (ecurveZ ℓ) (ecurveZ_map ℓ) _ hp (katoEcurveZ_not_dvd_Δ hp hg)
    rw [katoK16EllE_eq ℓ fam x 𝔭 ψ hψ W.a q hpd ha, katoPlace_card]

end Match

end ZInQ.Manuscript.RC.KatoSupport

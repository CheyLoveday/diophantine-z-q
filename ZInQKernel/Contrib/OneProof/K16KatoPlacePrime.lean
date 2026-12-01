import ZInQKernel.Contrib.OneProof.K16KatoE1Ell

/-! # The places of `Spec 𝓞_ℚ` and their primes; the place matching `hmatch` at `E_ℓ`

* `katoPlaceP v`: the rational prime of a deleted odd place `v` (the generator of `v ∩ ℤ`), with
  `katoPlace_card : #κ(v) = katoPlaceP v`, `katoPlaceP_prime`, `katoPlaceP_dvd`,
  `katoPlaceP_injective`, and `katoPlace_exists` (every odd prime `p ∣ M` is some `katoPlaceP v`).
* **`katoK16Ell_hmatch`**: for the `E_ℓ` cone at constituent `x` (`M = 3ℓF`, `d = |h_x|`), with
  `χ_x = ψ ∘ κ_d` and `hWN : ∀ p ∣ F prime, p ∣ W.N ↔ p ∣ 6ℓ`, the product of the receiver's `E q`
  over the inactive good places is the image of `∏_{ℓ ∈ prime(F) \ prime(2dN)} katoEulerFactor
  (a_ℓ) (ψ ℓ) ℓ` — the `hmatch` of `katoZDE1_hE1`.
-/

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Places

variable {M : ℕ} [NeZero M]

/-- The ideal of `ℤ` under a place `v` of `𝓞_ℚ`. -/
def katoPlaceIdealZ (v : oddClosedSupport ℚ M) : Ideal ℤ :=
  v.1.asIdeal.map Rat.ringOfIntegersEquiv

theorem katoPlaceIdealZ_isMaximal (v : oddClosedSupport ℚ M) : (katoPlaceIdealZ v).IsMaximal :=
  Ideal.map_isMaximal_of_equiv _

/-- **The rational prime of `v`.** -/
def katoPlaceP (v : oddClosedSupport ℚ M) : ℕ :=
  (Submodule.IsPrincipal.generator (katoPlaceIdealZ v)).natAbs

omit [NeZero M] in
theorem katoPlaceIdealZ_eq (v : oddClosedSupport ℚ M) :
    katoPlaceIdealZ v = Ideal.span {((katoPlaceP v : ℕ) : ℤ)} := by
  rw [katoPlaceP, Int.span_natAbs, Ideal.span_singleton_generator]

theorem katoPlaceP_ne_zero (v : oddClosedSupport ℚ M) : ((katoPlaceP v : ℕ) : ℤ) ≠ 0 := by
  intro h
  have hm := katoPlaceIdealZ_isMaximal v
  rw [katoPlaceIdealZ_eq, h, Ideal.span_singleton_eq_bot.mpr rfl] at hm
  exact Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField rfl

theorem katoPlaceP_prime (v : oddClosedSupport ℚ M) : (katoPlaceP v).Prime := by
  have hm := katoPlaceIdealZ_isMaximal v
  rw [katoPlaceIdealZ_eq] at hm
  have hp := (Ideal.span_singleton_prime (katoPlaceP_ne_zero v)).mp hm.isPrime
  exact Nat.prime_iff_prime_int.mpr hp

/-- **`#κ(v) = katoPlaceP v`.** -/
theorem katoPlace_card (v : oddClosedSupport ℚ M) :
    Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) = katoPlaceP v := by
  have hp := katoPlaceP_prime v
  have : NeZero (katoPlaceP v) := ⟨hp.ne_zero⟩
  have e1 := (katoOddPlaceQuotientEquiv ℚ v).symm.toEquiv
  have e2 := (Ideal.quotientEquiv v.1.asIdeal (Ideal.span {((katoPlaceP v : ℕ) : ℤ)})
    Rat.ringOfIntegersEquiv (katoPlaceIdealZ_eq v).symm).toEquiv
  have e3 := (Int.quotientSpanNatEquivZMod (katoPlaceP v)).toEquiv
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card, ZMod.card]

omit [NeZero M] in
theorem katoPlaceP_dvd (v : oddClosedSupport ℚ M) : katoPlaceP v ∣ M := by
  have hM : ((M : ℤ)) ∈ katoPlaceIdealZ v := by
    have := Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv v.2.1
    rwa [map_natCast] at this
  rw [katoPlaceIdealZ_eq, Ideal.mem_span_singleton] at hM
  exact_mod_cast hM

omit [NeZero M] in
theorem katoPlaceP_injective : Function.Injective (katoPlaceP (M := M)) := by
  intro v w h
  have h1 : katoPlaceIdealZ v = katoPlaceIdealZ w := by
    rw [katoPlaceIdealZ_eq, katoPlaceIdealZ_eq, h]
  have h2 : v.1.asIdeal = w.1.asIdeal := by
    have hv := Ideal.map_of_equiv (I := v.1.asIdeal) Rat.ringOfIntegersEquiv
    have hw := Ideal.map_of_equiv (I := w.1.asIdeal) Rat.ringOfIntegersEquiv
    rw [← hv, ← hw]
    exact congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm) h1
  exact Subtype.ext (PrimeSpectrum.ext h2)

omit [NeZero M] in
/-- **Every odd prime `p ∣ M` is the prime of a place.** -/
theorem katoPlace_exists {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p ∣ M) :
    ∃ v : oddClosedSupport ℚ M, katoPlaceP v = p := by
  set J : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have hJ : J.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  set I : Ideal (𝓞 ℚ) := J.map Rat.ringOfIntegersEquiv.symm
  have hI : I.IsPrime := Ideal.map_isPrime_of_equiv _
  have hIJ : I.map Rat.ringOfIntegersEquiv = J := by
    have := Ideal.map_of_equiv (I := J) Rat.ringOfIntegersEquiv.symm
    rwa [RingEquiv.symm_symm] at this
  have hMI : (M : 𝓞 ℚ) ∈ I := by
    have h := Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv.symm
      (Ideal.mem_span_singleton.mpr (Int.natCast_dvd_natCast.mpr hpM) : ((M : ℕ) : ℤ) ∈ J)
    rwa [map_natCast] at h
  have h2I : (2 : 𝓞 ℚ) ∉ I := by
    intro h
    have h' := Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv h
    rw [hIJ, map_ofNat, Ideal.mem_span_singleton] at h'
    have : p ∣ 2 := by exact_mod_cast h'
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hp2 h1
  refine ⟨⟨⟨I, hI⟩, hMI, h2I⟩, ?_⟩
  have h3 : katoPlaceIdealZ (M := M) ⟨⟨I, hI⟩, hMI, h2I⟩ = J := hIJ
  rw [katoPlaceIdealZ_eq, Ideal.span_singleton_eq_span_singleton] at h3
  have := Int.associated_iff_natAbs.mp h3
  simpa using this

end Places


section Match

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

/-- **`p ∤ Δ(ecurveZ ℓ)` at a good prime** (`p ∤ 6ℓ`). -/
theorem katoEcurveZ_not_dvd_Δ {ℓ p : ℕ} [NeZero ℓ] (hp : p.Prime) (hg : ellPlaceGood ℓ p) :
    ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ := by
  have := Fact.mk hp
  have := katoK16Ell_isElliptic ℓ
  intro hd
  have h0 := ecurve_Δ_padicValRat_eq_zero (q := p) (NeZero.ne ℓ) hg
  have hΔ : (Ecurve ℓ).Δ = (((ecurveZ ℓ).Δ : ℤ) : ℚ) := by
    rw [← ecurveZ_map, WeierstrassCurve.map_Δ]
    rfl
  have hne : (ecurveZ ℓ).Δ ≠ 0 := by
    intro h
    have := (Ecurve ℓ).isUnit_Δ.ne_zero
    rw [hΔ, h, Int.cast_zero] at this
    exact this rfl
  rw [hΔ, padicValRat.of_int] at h0
  have h1 := (padicValInt_dvd_iff (p := p) 1 ((ecurveZ ℓ).Δ)).mp (by rwa [pow_one])
  rcases h1 with h | h
  · exact hne h
  · have : padicValInt p (ecurveZ ℓ).Δ = 0 := by exact_mod_cast h0
    omega

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

attribute [local instance] katoK16EllM_neZero

/-- **The place matching `hmatch` at `E_ℓ`.** The inactive good places of the `E_ℓ` cone at the
constituent `x` correspond (`q ↦ #κ(q)`) to `prime(F) \ prime(2dN)` (`d = |h_x|`, `F = familyF`,
`N = W.N` with `hWN`), and the receiver's `E q` is the (E.1) factor there. -/
theorem katoK16Ell_hmatch [Fintype (oddClosedSupport ℚ (ellFamilyM ℓ fam))]
    (W : KatoNewformRep (Ecurve ℓ)) (hN0 : W.N ≠ 0)
    (hWN : ∀ p ∈ (familyF fam).primeFactors, p ∣ W.N ↔ p ∣ 6 * ℓ)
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
    · have hFp : katoPlaceP q ∈ (familyF fam).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hF, familyF_ne_zero fam⟩
      exact hg ((hWN _ hFp).mp hN)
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
    refine ⟨Finset.mem_univ _, fun h6 => hnot ?_, fun hd => hnot ?_⟩
    · exact dvd_mul_of_dvd_right ((hWN p hFp).mpr h6) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hd) 2) _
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

import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfLocalization
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLambdaRing
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Length

/-!
# Theorem 5.3, Lane RC11-even: Kato's Iwasawa algebra and the real cyclotomic `A`

Kato's Iwasawa algebra for `p = 2` is `ℤ₂[[G_∞]] = ℤ₂[Δ][[T]]`, with `Δ = Gal(ℚ(i)/ℚ)` of order
two. Appendix E works over `Λ = ℤ₂[[Γ]] = ℤ₂[[t]]` for the real cyclotomic `Γ`, and over
`A = Λ[1/2]` (tex 6835–6838). The passage is "the integral quotient of group bases, equivalently
corestriction to the real subfield. No factor `(1+τ)/2` occurs" (tex, proof of (K1)/(E.1)). In
other words, it is the augmentation `δ ↦ 1` on `Δ`. This file proves the ring-theoretic part of
that passage, at every prime `𝔭` of `A`:

* (from `KatoLambdaRing.lean`, Mathlib only) `deltaAug`, `katoAug`: the augmentation `δ ↦ 1`,
  and `katoSum_mul_eq_zero`: `(1 + δ) x = 0` for `x` of augmentation `0`;
* `katoPrime 𝔭`: the preimage of `𝔭` in `ℤ₂[Δ][[T]]`. It is prime and `2 ∉ katoPrime 𝔭`;
* `katoLocalization_isLocalization` (PROVED): `A_𝔭` is the localization of `ℤ₂[Δ][[T]]` at
  `katoPrime 𝔭`;
* `katoPrime_height` (PROVED): `height (katoPrime 𝔭) = height 𝔭`;
* `length_eq_of_semilinearEquiv` (PROVED): lengths agree along a semilinear isomorphism over a
  ring isomorphism.

So Kato's Theorem 13.4 (2) at the height-one prime `katoPrime 𝔭`, which does not contain `2`, is a
statement over `A_𝔭`, as in (K15).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open PowerSeries

attribute [local instance] Nat.fact_prime_two lamHalfAlgebra

/-! ## Primes of `A` and their localizations -/

/-- `ℤ₂[Δ][[T]] → A`. -/
def katoToLamHalf : KatoLam →+* lamHalf := lamToLamHalf.comp katoAug

theorem katoToLamHalf_katoIncl (f : PowerSeries ℤ_[2]) :
    katoToLamHalf (katoIncl f) = lamToLamHalf f := by
  simp [katoToLamHalf, katoAug_katoIncl]

/-- The preimage of `𝔭` in `ℤ₂[Δ][[T]]`. -/
def katoPrime (𝔭 : Ideal lamHalf) : Ideal KatoLam := 𝔭.comap katoToLamHalf

scoped instance katoPrime_isPrime (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : (katoPrime 𝔭).IsPrime :=
  Ideal.comap_isPrime _ _

theorem katoToLamHalf_two : katoToLamHalf 2 = 2 := map_ofNat _ 2

theorem two_notMem_of_isPrime (𝔭 : Ideal lamHalf) [h𝔭 : 𝔭.IsPrime] : (2 : lamHalf) ∉ 𝔭 :=
  fun h => h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_two_lamHalf)

/-- `2 ∉ katoPrime 𝔭` (PROVED). -/
theorem two_notMem_katoPrime (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : (2 : KatoLam) ∉ katoPrime 𝔭 := by
  change katoToLamHalf 2 ∉ 𝔭
  rw [katoToLamHalf_two]
  exact two_notMem_of_isPrime 𝔭

/-- `ℤ₂[Δ][[T]] → A_𝔭`. -/
def katoToLocalization (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    KatoLam →+* Localization.AtPrime 𝔭 :=
  (algebraMap lamHalf (Localization.AtPrime 𝔭)).comp katoToLamHalf

/-- The algebra structure `ℤ₂[Δ][[T]] → A_𝔭` (used as a local instance). -/
abbrev katoLocalizationAlgebra (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Algebra KatoLam (Localization.AtPrime 𝔭) :=
  (katoToLocalization 𝔭).toAlgebra

theorem notMem_of_mul_unit {𝔭 : Ideal lamHalf} [h𝔭 : 𝔭.IsPrime] {s u : lamHalf} (hs : s ∉ 𝔭)
    (hu : IsUnit u) : s * u ∉ 𝔭 := by
  intro h
  rcases h𝔭.mem_or_mem h with h | h
  · exact hs h
  · exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

/-- **`A_𝔭` is the localization of `ℤ₂[Δ][[T]]` at `katoPrime 𝔭`** (PROVED). -/
theorem katoLocalization_isLocalization (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    @IsLocalization.AtPrime KatoLam _ (Localization.AtPrime 𝔭) _ (katoLocalizationAlgebra 𝔭)
      (katoPrime 𝔭) _ := by
  let _ := katoLocalizationAlgebra 𝔭
  have hL := lamHalf_isLocalization
  have hinj : Function.Injective (algebraMap lamHalf (Localization.AtPrime 𝔭)) :=
    IsLocalization.injective (Localization.AtPrime 𝔭) (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  have hunit : ∀ j : ℕ, IsUnit (lamToLamHalf (2 ^ j)) := fun j => by
    rw [map_pow, map_ofNat]
    exact isUnit_two_lamHalf.pow j
  rw [IsLocalization.AtPrime, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨katoToLamHalf s, hs⟩ : 𝔭.primeCompl)
  · intro z
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl z
    obtain ⟨⟨a', ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (2 : PowerSeries ℤ_[2])) a
    obtain ⟨⟨s', ⟨_, m, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (2 : PowerSeries ℤ_[2]))
      (s : lamHalf)
    change a * lamToLamHalf (2 ^ k) = lamToLamHalf a' at ha
    change (s : lamHalf) * lamToLamHalf (2 ^ m) = lamToLamHalf s' at hs
    have hk : katoToLamHalf (2 ^ k : KatoLam) = lamToLamHalf (2 ^ k) := by
      rw [map_pow, map_pow, katoToLamHalf_two, map_ofNat]
    have hm : katoToLamHalf (2 ^ m : KatoLam) = lamToLamHalf (2 ^ m) := by
      rw [map_pow, map_pow, katoToLamHalf_two, map_ofNat]
    have hmem : katoIncl s' * 2 ^ k ∈ (katoPrime 𝔭).primeCompl := by
      change katoToLamHalf (katoIncl s' * 2 ^ k) ∉ 𝔭
      rw [map_mul, katoToLamHalf_katoIncl, hk, ← hs, mul_assoc]
      exact notMem_of_mul_unit s.2 ((hunit m).mul (hunit k))
    refine ⟨⟨katoIncl a' * 2 ^ m, ⟨_, hmem⟩⟩, ?_⟩
    change IsLocalization.mk' (Localization.AtPrime 𝔭) a s *
        katoToLocalization 𝔭 (katoIncl s' * 2 ^ k) = katoToLocalization 𝔭 (katoIncl a' * 2 ^ m)
    simp only [katoToLocalization, RingHom.comp_apply, map_mul, katoToLamHalf_katoIncl, hk, hm]
    rw [← hs, ← ha, map_mul, map_mul]
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime 𝔭) a s
    calc _ = (IsLocalization.mk' (Localization.AtPrime 𝔭) a s *
            algebraMap lamHalf (Localization.AtPrime 𝔭) (s : lamHalf)) *
            (algebraMap lamHalf (Localization.AtPrime 𝔭) (lamToLamHalf (2 ^ m)) *
            algebraMap lamHalf (Localization.AtPrime 𝔭) (lamToLamHalf (2 ^ k))) := by ring
      _ = _ := by rw [hspec]; ring
  · intro x y h
    change katoToLocalization 𝔭 x = katoToLocalization 𝔭 y at h
    have h1 : katoToLamHalf x = katoToLamHalf y := hinj h
    have h2 : katoAug (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact lamToQ_injective (congrArg Subtype.val h1)
    have hc : katoSum ∈ (katoPrime 𝔭).primeCompl := by
      change katoToLamHalf katoSum ∉ 𝔭
      rw [katoToLamHalf, RingHom.comp_apply, katoAug_katoSum, map_ofNat]
      exact two_notMem_of_isPrime 𝔭
    refine ⟨⟨katoSum, hc⟩, ?_⟩
    have := katoSum_mul_eq_zero h2
    rw [mul_sub, sub_eq_zero] at this
    exact this

/-- **`height (katoPrime 𝔭) = height 𝔭`** (PROVED). -/
theorem katoPrime_height (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : (katoPrime 𝔭).height = 𝔭.height := by
  let _ := katoLocalizationAlgebra 𝔭
  have := katoLocalization_isLocalization 𝔭
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height (katoPrime 𝔭) (Localization.AtPrime 𝔭)
  have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height (R := lamHalf) 𝔭 (Localization.AtPrime 𝔭)
  rw [h1] at h2
  exact_mod_cast h2

/-! ## Lengths along a ring isomorphism -/

/-- **Lengths agree along a semilinear isomorphism** (PROVED). -/
theorem length_eq_of_semilinearEquiv {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (f : M ≃ₛₗ[σ] N) :
    Module.length R M = Module.length S N := by
  rw [Module.length_eq_height, Module.length_eq_height]
  have h := Order.height_orderIso (Submodule.orderIsoMapComap f) ⊤
  rw [OrderIso.map_top] at h
  exact h.symm

end ZInQ.Manuscript.RC.Even

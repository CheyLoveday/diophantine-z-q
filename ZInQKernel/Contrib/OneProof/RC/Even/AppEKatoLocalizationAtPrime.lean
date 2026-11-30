import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLocalization
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfLocalization
import ZInQKernel.Contrib.OneProof.RC.Even.CycIwasawaFlat

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `A_𝔭` as a localization of the Iwasawa rings

The instance `R = A_𝔭` of `AppEKatoLocalization.lean` (all PROVED):

* `two_mem_comap_primeCompl`, `zero_not_mem_comap_primeCompl`: `2` lies in the preimage of `A ∖ 𝔭`
  in `ℤ₂[[T]]`, and `0` does not.
* `isLocalization_atPrime_powerSeries`: `A_𝔭` is the localization of `ℤ₂[[T]]` at that preimage,
  since `A = ℤ₂[[T]][1/2]` and `2 ∉ 𝔭`.
* `isLocalization_atPrime_cyc`, `two_mem_comap_cycToLamHalf`, `zero_not_mem_comap_cycToLamHalf`:
  the same over the cyclotomic Iwasawa ring, with the algebra structure `cycLocalizationAlgebra 𝔭`.
* `tmul_ne_zero_atPrime_cyc`: `1 ⊗ y ≠ 0` in `A_𝔭 ⊗_{KatoLam} H` for a `KatoLam`-structure on `A_𝔭`
  through `cycToLocalization 𝔭 ∘ iwasawaEquiv ∘ katoAug`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro PowerSeries

attribute [local instance] Nat.fact_prime_two

attribute [local instance] lamHalfAlgebra

/-- `2` lies in the preimage of `A ∖ 𝔭` in `ℤ₂[[T]]` (PROVED). -/
theorem two_mem_comap_primeCompl (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (2 : PowerSeries ℤ_[2]) ∈ 𝔭.primeCompl.comap (algebraMap (PowerSeries ℤ_[2]) lamHalf) := by
  rw [Submonoid.mem_comap, map_ofNat]
  intro h
  exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem 𝔭 h isUnit_two_lamHalf)

/-- `0` is not in the preimage of `A ∖ 𝔭` (PROVED). -/
theorem zero_not_mem_comap_primeCompl (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (0 : PowerSeries ℤ_[2]) ∉ 𝔭.primeCompl.comap (algebraMap (PowerSeries ℤ_[2]) lamHalf) := by
  rw [Submonoid.mem_comap, map_zero]
  exact fun h => h 𝔭.zero_mem

/-- **`A_𝔭` is a localization of `ℤ₂[[T]]`** (PROVED): at the preimage of `A ∖ 𝔭`. -/
theorem isLocalization_atPrime_powerSeries (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    IsLocalization (𝔭.primeCompl.comap (algebraMap (PowerSeries ℤ_[2]) lamHalf))
      (Localization.AtPrime 𝔭) := by
  have hloc : IsLocalization.Away (2 : PowerSeries ℤ_[2]) lamHalf := lamHalf_isLocalization
  have h := IsLocalization.localization_localization_isLocalization
    (Submonoid.powers (2 : PowerSeries ℤ_[2])) 𝔭.primeCompl (Localization.AtPrime 𝔭)
  have heq : IsLocalization.localizationLocalizationSubmodule
      (Submonoid.powers (2 : PowerSeries ℤ_[2])) 𝔭.primeCompl =
      𝔭.primeCompl.comap (algebraMap (PowerSeries ℤ_[2]) lamHalf) := by
    have hle : Submonoid.map (algebraMap (PowerSeries ℤ_[2]) lamHalf)
        (Submonoid.powers (2 : PowerSeries ℤ_[2])) ≤ 𝔭.primeCompl := by
      rw [Submonoid.map_le_iff_le_comap, Submonoid.powers_le]
      exact two_mem_comap_primeCompl 𝔭
    rw [IsLocalization.localizationLocalizationSubmodule, sup_eq_left.mpr hle]
  rwa [heq] at h

/-- **`A_𝔭` is a localization of the cyclotomic Iwasawa ring** (PROVED). Under the algebra structure
`cycLocalizationAlgebra 𝔭`, `A_𝔭` is the localization at the preimage of `A ∖ 𝔭` under
`cycToLamHalf`. -/
theorem isLocalization_atPrime_cyc (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    @IsLocalization cycIwasawaRing _ (𝔭.primeCompl.comap cycToLamHalf)
      (Localization.AtPrime 𝔭) _ (cycLocalizationAlgebra 𝔭) := by
  have hloc := isLocalization_atPrime_powerSeries 𝔭
  have h := @isLocalization_comap_of_surjective cycIwasawaRing _ (PowerSeries ℤ_[2]) _
    (Localization.AtPrime 𝔭) _ (cycLocalizationAlgebra 𝔭) _ iwasawaEquiv.symm.toRingHom
    iwasawaEquiv.symm.surjective (fun _ => rfl) _ hloc (fun x hx => ⟨1, by
      rw [map_one]
      exact Submonoid.one_mem _, by
      rw [one_mul]
      exact iwasawaEquiv.symm.injective (hx.trans (map_zero _).symm)⟩)
  exact h

/-- `iwasawaEquiv 2` lies in the preimage of `A ∖ 𝔭` under `cycToLamHalf` (PROVED). -/
theorem two_mem_comap_cycToLamHalf (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ 𝔭.primeCompl.comap cycToLamHalf := by
  have h := two_mem_comap_primeCompl 𝔭
  rw [Submonoid.mem_comap] at h ⊢
  have he : cycToLamHalf (iwasawaEquiv (2 : PowerSeries ℤ_[2])) =
      algebraMap (PowerSeries ℤ_[2]) lamHalf 2 := by
    change lamToLamHalf (iwasawaEquiv.symm (iwasawaEquiv 2)) = lamToLamHalf 2
    rw [RingEquiv.symm_apply_apply]
  rw [he]
  exact h

/-- `0` is not in the preimage of `A ∖ 𝔭` under `cycToLamHalf` (PROVED). -/
theorem zero_not_mem_comap_cycToLamHalf (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (0 : cycIwasawaRing) ∉ 𝔭.primeCompl.comap cycToLamHalf := by
  rw [Submonoid.mem_comap, map_zero]
  exact fun h => h 𝔭.zero_mem

/-- **`1 ⊗ y ≠ 0` at `A_𝔭` over `KatoLam`, for the cyclotomic structure** (PROVED; tex 7209–7222).
The `KatoLam`-algebra structure on `A_𝔭` is through `cycToLocalization 𝔭 ∘ iwasawaEquiv ∘ katoAug`.
The specializations are as in `tmul_ne_zero_of_katoLam`. -/
theorem tmul_ne_zero_atPrime_cyc (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    [Algebra KatoLam (Localization.AtPrime 𝔭)]
    (halg : ∀ a, algebraMap KatoLam (Localization.AtPrime 𝔭) a =
      cycToLocalization 𝔭 (iwasawaEquiv (katoAug a)))
    {H : Type} [AddCommGroup H] [Module KatoLam H]
    {ι : Type} [Infinite ι] {F : Type} [Field F] [CharZero F] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (ι₀ : ℤ_[2] →+* F)
    (ev : ι → PowerSeries ℤ_[2] →+* F) (hC : ∀ i (a : ℤ_[2]), ev i (C a) = ι₀ a)
    (hx : Function.Injective fun i => ev i X) (sp : ∀ i, H →+ V i)
    (hsp : ∀ i (l : KatoLam) (m : H), sp i (l • m) = (ev i).comp katoAug l • sp i m) (y : H)
    (hy : {i | sp i y = 0}.Finite) : (1 : Localization.AtPrime 𝔭) ⊗ₜ[KatoLam] y ≠ 0 :=
  @tmul_ne_zero_of_katoLam cycIwasawaRing _ (Localization.AtPrime 𝔭) _ _ (cycLocalizationAlgebra 𝔭)
    iwasawaEquiv.toRingHom iwasawaEquiv.bijective halg _ (isLocalization_atPrime_cyc 𝔭)
    (two_mem_comap_cycToLamHalf 𝔭) (zero_not_mem_comap_cycToLamHalf 𝔭) H _ _ ι _ F _ _ V _ _ ι₀
    ev hC hx sp hsp y hy

end ZInQ.Manuscript.RC.Even.AppE

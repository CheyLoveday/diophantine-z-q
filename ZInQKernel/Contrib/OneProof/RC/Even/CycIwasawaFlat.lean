import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfLocalization
import ZInQKernel.Contrib.OneProof.KatoK16IwasawaPowerSeries

/-!
# Theorem 5.3, Lane RC11-even: `A_𝔭` is a flat algebra over the Iwasawa algebra `lim ℤ/2ⁿ[Γ_n]`

The (K16) Iwasawa modules live over `cycIwasawaRing = lim_n ℤ/2ⁿ[Γ_n]`. Appendix E works over
`A_𝔭`, the localization of `A = Λ[1/2]` (`lamHalf`) at a height-one prime. This file gives the
algebra structure `cycIwasawaRing → ℤ₂[[T]] → A → A_𝔭`, through the inverse of the Iwasawa
isomorphism `iwasawaEquiv` (`1 + T ↦ [γ]`) and the inclusion `ℤ₂[[T]] ⊆ A`. It proves that
`A_𝔭` is flat over `cycIwasawaRing` (`cycLocalization_flat`, PROVED): the isomorphism is flat,
`A` is the localization of `ℤ₂[[T]]` at `2`, and `A_𝔭` is a localization of `A`. This flatness is
the input `[Module.Flat O R]` for the base change of the Iwasawa form of (K16) to `R = A_𝔭`. The
map is also injective (`cycToLocalization_injective`, PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] lamHalfAlgebra

/-- `cycIwasawaRing → A`: the inverse Iwasawa isomorphism, then `ℤ₂[[T]] → A`. -/
def cycToLamHalf : cycIwasawaRing →+* lamHalf :=
  lamToLamHalf.comp iwasawaEquiv.symm.toRingHom

/-- `cycIwasawaRing → A_𝔭`. -/
def cycToLocalization (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    cycIwasawaRing →+* Localization.AtPrime 𝔭 :=
  (algebraMap lamHalf (Localization.AtPrime 𝔭)).comp cycToLamHalf

/-- The algebra structure `cycIwasawaRing → A_𝔭` (used as a local instance). -/
abbrev cycLocalizationAlgebra (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Algebra cycIwasawaRing (Localization.AtPrime 𝔭) :=
  (cycToLocalization 𝔭).toAlgebra

theorem cycToLamHalf_flat : cycToLamHalf.Flat := by
  refine RingHom.Flat.comp (RingHom.Flat.of_bijective iwasawaEquiv.symm.bijective) ?_
  have := lamHalf_flat
  exact (RingHom.flat_algebraMap_iff (R := PowerSeries ℤ_[2]) (S := lamHalf)).mpr this

theorem cycToLocalization_flat (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (cycToLocalization 𝔭).Flat := by
  refine RingHom.Flat.comp cycToLamHalf_flat ?_
  have : Module.Flat lamHalf (Localization.AtPrime 𝔭) :=
    IsLocalization.flat (Localization.AtPrime 𝔭) 𝔭.primeCompl
  exact RingHom.flat_algebraMap_iff.mpr this

/-- **`A_𝔭` is flat over the Iwasawa algebra** (PROVED). -/
theorem cycLocalization_flat (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    @Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) _ _
      (cycLocalizationAlgebra 𝔭).toModule :=
  cycToLocalization_flat 𝔭

/-- **`cycIwasawaRing → A_𝔭` is injective** (PROVED): the Iwasawa isomorphism, the inclusion
`ℤ₂[[T]] ⊆ A` and the localization of the domain `A` are injective. -/
theorem cycToLocalization_injective (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Function.Injective (cycToLocalization 𝔭) := by
  have h1 : Function.Injective (algebraMap lamHalf (Localization.AtPrime 𝔭)) :=
    IsLocalization.injective (Localization.AtPrime 𝔭) (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  have h3 : Function.Injective lamToLamHalf := fun _ _ h =>
    lamToQ_injective (congrArg Subtype.val h)
  have h2 : Function.Injective cycToLamHalf := h3.comp iwasawaEquiv.symm.injective
  exact h1.comp h2

/-- `cycIwasawaRing → A_𝔭` sends `[γ] = 1 + T` to the image of `1 + t`. -/
theorem cycToLocalization_cycGamma (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    cycToLocalization 𝔭 cycGamma =
      algebraMap lamHalf (Localization.AtPrime 𝔭) (lamToLamHalf (1 + PowerSeries.X)) := by
  simp only [cycToLocalization, cycToLamHalf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [← iwasawaEquiv_one_add_X, RingEquiv.symm_apply_apply]

end ZInQ.Manuscript.RC.Even

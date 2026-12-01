import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoAlg
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # The localizations `A_𝔭` of `A = cycIwasawaRing` as cone coefficient rings

The cone data of the glue and the rank statements ask of `R`: a domain, flat over `A`, with
`A → R` injective. For `R = A_𝔭`:

* `katoCKCycDomain`: `A = cycIwasawaRing ≅ ℤ₂[[T]]` is a domain.
* `katoCKAtPrime_isDomain`, `katoCKAtPrime_flat`, `katoCKAtPrime_injective`: `A_𝔭` is a domain, flat
  over `A`, and `A → A_𝔭` is injective.
* `katoCKAtPrime_tower`, `katoCKAtPrime_fractionRing`, `katoCKCyc_fractionRing`: `K = Frac A` is a
  fraction field of both `A_𝔭` and `A`, compatibly (the field `K` of the rank statements). -/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro

/-- `cycIwasawaRing ≅ ℤ₂[[T]]` is a domain. -/
theorem katoCKCycDomain : IsDomain cycIwasawaRing :=
  MulEquiv.isDomain (PowerSeries ℤ_[2]) iwasawaEquiv.symm.toMulEquiv

variable (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime]

/-- `A_𝔭` is a domain. -/
theorem katoCKAtPrime_isDomain : IsDomain (Localization.AtPrime 𝔭) :=
  have := katoCKCycDomain
  inferInstance

/-- `A_𝔭` is flat over `A`. -/
theorem katoCKAtPrime_flat : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) :=
  inferInstance

/-- `A → A_𝔭` is injective. -/
theorem katoCKAtPrime_injective :
    Function.Injective (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)) :=
  have := katoCKCycDomain
  IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors

attribute [local instance] katoCKCycDomain

/-- `A → A_𝔭 → Frac A` is the canonical map. -/
theorem katoCKAtPrime_tower :
    IsScalarTower cycIwasawaRing (Localization.AtPrime 𝔭) (FractionRing cycIwasawaRing) :=
  inferInstance

/-- `Frac A` is a fraction field of `A_𝔭`. -/
theorem katoCKAtPrime_fractionRing :
    IsFractionRing (Localization.AtPrime 𝔭) (FractionRing cycIwasawaRing) :=
  inferInstance

/-- `Frac A` is a fraction field of `A`. -/
theorem katoCKCyc_fractionRing : IsFractionRing cycIwasawaRing (FractionRing cycIwasawaRing) :=
  inferInstance

end ZInQ.Manuscript.RC.KatoSupport

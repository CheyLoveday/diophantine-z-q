import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalKer
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Flat

/-! # Flatness through `katoKLAlgOfCyc`, and `(L4)` at a prime of `cycIwasawaRing`

* `katoR1_flat_katoKLAlgOfCyc`: a flat `cycIwasawaRing`-algebra `R` with `2 ∈ Rˣ` is flat over
  `fullIwasawaRing` through `katoKLAlgOfCyc R` (`katoR1_flat_of_cyc`).
* `katoR1_flat_katoKLAlgOfCyc_atPrime`: the case `R = (cycIwasawaRing)_𝔭`.
* `katoR1KerKatoAtPrime`: `katoKLKerKato` for `R = (cycIwasawaRing)_𝔭`, the flatness hypothesis
  discharged. -/

open AlgebraicGeometry CategoryTheory

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16Finiteness
  ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

/-- **Flatness through `katoKLAlgOfCyc`.** -/
theorem katoR1_flat_katoKLAlgOfCyc (R : Type) [CommRing R] [Algebra cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) [Module.Flat cycIwasawaRing R] :
    @Module.Flat fullIwasawaRing R _ _ (katoKLAlgOfCyc R).toModule :=
  katoR1_flat_of_cyc R h2

/-- **Flatness of `(cycIwasawaRing)_𝔭` through `katoKLAlgOfCyc`.** -/
theorem katoR1_flat_katoKLAlgOfCyc_atPrime (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime]
    (h2 : IsUnit (2 : Localization.AtPrime 𝔭)) :
    @Module.Flat fullIwasawaRing (Localization.AtPrime 𝔭) _ _
      (katoKLAlgOfCyc (Localization.AtPrime 𝔭)).toModule :=
  katoR1_flat_atPrime 𝔭 h2

section Kernel

/-- The `fullIwasawaRing`-module structure of `katoKLAlgOfCyc` on `(cycIwasawaRing)_𝔭`. With
`katoKLAlgOfCyc` a local instance, `(cycIwasawaRing)_𝔭` also receives the localized module structure
of `cycIwasawaRing` (over `fullIwasawaRing` through `katoKLAlgOfCyc cycIwasawaRing`); this local
instance selects the structure used by `katoKLKerKato`. -/
abbrev katoR1ModAtPrime (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime] :
    Module fullIwasawaRing (Localization.AtPrime 𝔭) :=
  (katoKLAlgOfCyc (Localization.AtPrime 𝔭)).toModule

attribute [local instance high] katoKLAlgOfCyc katoR1ModAtPrime

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)
  (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime] (h2 : IsUnit (2 : Localization.AtPrime 𝔭))
  (H : Type) [AddCommGroup H] [Module fullIwasawaRing H]
  (locK : H →ₗ[fullIwasawaRing] katoKLHlocKato E χ hχ q)
  (eG : Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] katoCKLim M E χ hχ q ≃ₗ[Localization.AtPrime 𝔭]
    Localization.AtPrime 𝔭 ⊗[fullIwasawaRing] H)

/-- **(L4) at `A_𝔭`**: `katoKLKerKato` for `R = (cycIwasawaRing)_𝔭` with `2 ∈ A_𝔭ˣ`, flatness over
`fullIwasawaRing` supplied by `katoR1_flat_katoKLAlgOfCyc_atPrime`. -/
def katoR1KerKatoAtPrime
    (hcompat : katoKLLocKato M E χ hχ q (Localization.AtPrime 𝔭) h2 =
      locK.baseChange (Localization.AtPrime 𝔭) ∘ₗ eG.toLinearMap) :
    LinearMap.ker (LinearMap.baseChange (Localization.AtPrime 𝔭) (katoGPLocLim M E χ hχ q)) ≃ₗ[
      Localization.AtPrime 𝔭] Localization.AtPrime 𝔭 ⊗[fullIwasawaRing] LinearMap.ker locK :=
  have := katoR1_flat_katoKLAlgOfCyc_atPrime 𝔭 h2
  katoKLKerKato M E χ hχ q (Localization.AtPrime 𝔭) h2 H locK eG hcompat

end Kernel

end ZInQ.Manuscript.RC.KatoSupport

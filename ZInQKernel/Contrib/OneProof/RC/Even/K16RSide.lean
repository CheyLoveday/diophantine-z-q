import ZInQKernel.Contrib.OneProof.RC.Even.K16Instantiation

/-!
# Theorem 5.3, Lane RC11-even: the `R`-side inputs of the (K16) cone constructor at `A_𝔭`

The final (K16) cone-data constructor takes, for its coefficient ring `R`, the binders
`[CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]`,
`hR : Function.Injective (algebraMap cycIwasawaRing R)` and `h2 : IsUnit (2 : R)`. At
`R = A_𝔭`, the localization of `A = Λ[1/2]` at a prime `𝔭`, all of them are PROVED:

* the algebra is `cycLocalizationAlgebra 𝔭`;
* `IsDomain`: a localization of the domain `A` (`k16R_isDomain`);
* flatness: `cycLocalization_flat 𝔭`;
* injectivity: `cycToLocalization_injective 𝔭`;
* `2` a unit: `isUnit_two_localization 𝔭`.

`k16RSide 𝔭` bundles them in the binder order of the constructor.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript.RC.IwasawaLimit

/-- The `R`-side inputs of the (K16) cone constructor, in its binder order. -/
structure K16RSide (R : Type) [CommRing R] where
  isDomain : IsDomain R
  alg : Algebra cycIwasawaRing R
  flat : @Module.Flat cycIwasawaRing R _ _ alg.toModule
  hR : Function.Injective (@algebraMap cycIwasawaRing R _ _ alg)
  h2 : IsUnit (2 : R)

/-- `A_𝔭` is a domain (PROVED). -/
theorem k16R_isDomain (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : IsDomain (Localization.AtPrime 𝔭) :=
  inferInstance

/-- **The `R`-side inputs at `A_𝔭`** (PROVED). -/
def k16RSide (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : K16RSide (Localization.AtPrime 𝔭) where
  isDomain := k16R_isDomain 𝔭
  alg := cycLocalizationAlgebra 𝔭
  flat := cycLocalization_flat 𝔭
  hR := cycToLocalization_injective 𝔭
  h2 := isUnit_two_localization 𝔭

/-- The binders resolve at `A_𝔭` once the algebra is installed (PROVED): flatness and injectivity in
the instance-argument form the constructor uses. -/
theorem k16RSide_binders (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    letI := cycLocalizationAlgebra 𝔭
    IsDomain (Localization.AtPrime 𝔭) ∧ Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) ∧
      Function.Injective (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)) ∧
      IsUnit (2 : Localization.AtPrime 𝔭) :=
  ⟨k16R_isDomain 𝔭, cycLocalization_flat 𝔭, cycToLocalization_injective 𝔭,
    isUnit_two_localization 𝔭⟩

end ZInQ.Manuscript.RC.Even

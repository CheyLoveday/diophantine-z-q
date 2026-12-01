import ZInQKernel.Contrib.OneProof.RC.Even.CycIwasawaFlat

/-!
# Theorem 5.3, Lane RC11-even: instantiating the Iwasawa form of (K16) at `A_𝔭` (in progress)

Inputs for `K16ConeData.ofEtaleCycWithActive` at `R = A_𝔭`, the localization of `A = Λ[1/2]`
(`lamHalf`) at a prime `𝔭`:

* `cycLocalizationAlgebra 𝔭` and `cycLocalization_flat 𝔭` (`CycIwasawaFlat.lean`): the algebra
  structure over `cycIwasawaRing` and its flatness;
* `cycToLocalization_injective 𝔭`: injectivity of `cycIwasawaRing → A_𝔭`;
* `isUnit_two_localization 𝔭` (PROVED here): `2` is a unit in `A_𝔭`, so the summands killed by `2`
  at the active primes vanish.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

/-- **`2` is a unit in `A_𝔭`** (PROVED): `2` is a unit in `A = Λ[1/2]`. -/
theorem isUnit_two_localization (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    IsUnit (2 : Localization.AtPrime 𝔭) := by
  have h := isUnit_two_lamHalf.map (algebraMap lamHalf (Localization.AtPrime 𝔭))
  rwa [map_ofNat] at h

end ZInQ.Manuscript.RC.Even

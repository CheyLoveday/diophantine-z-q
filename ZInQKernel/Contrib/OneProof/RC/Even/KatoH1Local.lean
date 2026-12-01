import ZInQKernel.Contrib.OneProof.RC.Even.KatoLambdaRing
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.FiniteType
import Mathlib.Data.ZMod.Defs

/-!
# Theorem 5.3, Lane RC11-even: `𝐇¹` at a height-one prime is free of rank one

Mathlib only. The manuscript (tex ¶7, after (K15)) argues that `𝐇¹_𝔭` is free of rank one: "The
finiteness and Euler characteristic (12.2.1)–(12.2.2), p. 220, give generic rank one in `𝐇¹`. Its
localization away from two is torsion-free … Localization commutes with `Hom` for this finitely
presented module." The literature input is Kato, Astérisque 295, (12.2.1), p. 220: "𝐇^q(T) = 0 if
q ≠ 1, 2 and 𝐇¹(T) and 𝐇²(T) are finitely generated ℤ_p[[G_∞]]-modules". It is stated for every prime
`p`, for `𝐇^q(T) = lim_n H^q(ℤ[ζ_{p^n}, 1/p], T)` with `j_*` coefficients (§8.2, p. 180), and for
`T` finitely generated over `ℤ_p` with continuous `Gal(ℚ̄/ℚ)`-action unramified at almost all primes.
For `p = 2`, `ℤ₂[[G_∞]] = ℤ₂[Δ][[T]]` (§12.1, p. 219), which is `KatoLam`. The generic rank one comes
from (12.2.2), p. 220, together with the torsion of `𝐇²` (Theorem 13.4 (1)). Torsion-freeness is the
manuscript's own argument. This file proves the algebra:

* `katoGroupRing_isNoetherianRing`, `katoLam_isNoetherianRing` (PROVED): `ℤ₂[Δ]` and
  `ℤ₂[Δ][[T]]` are Noetherian;
* `katoLam_finitePresentation` (PROVED): a finitely generated `ℤ₂[Δ][[T]]`-module is finitely
  presented (the hypothesis of `iwasawaJ_map_localization`);
* `nonempty_linearEquiv_of_torsionFree_finrank_one` (PROVED): over a principal ideal domain, a
  finitely generated torsion-free module of rank one is isomorphic to the ring.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

attribute [local instance] Nat.fact_prime_two

/-- `ℤ₂[Δ]` is Noetherian (PROVED): it is a finite `ℤ₂`-algebra. -/
theorem katoGroupRing_isNoetherianRing : IsNoetherianRing KatoGroupRing := by
  have : Finite KatoDelta := inferInstanceAs (Finite (ZMod 2))
  have : Module.Finite ℤ_[2] KatoGroupRing := MonoidAlgebra.moduleFinite
  have : IsNoetherian ℤ_[2] KatoGroupRing := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact isNoetherian_of_tower ℤ_[2] this

/-- `ℤ₂[Δ][[T]]` is Noetherian (PROVED). -/
theorem katoLam_isNoetherianRing : IsNoetherianRing KatoLam := by
  have := katoGroupRing_isNoetherianRing
  infer_instance

/-- **A finitely generated `ℤ₂[Δ][[T]]`-module is finitely presented** (PROVED). -/
theorem katoLam_finitePresentation (H : Type*) [AddCommGroup H] [Module KatoLam H]
    [Module.Finite KatoLam H] : Module.FinitePresentation KatoLam H := by
  have := katoLam_isNoetherianRing
  exact Module.finitePresentation_of_finite KatoLam H

/-- **Free of rank one** (PROVED): over a principal ideal domain, a finitely generated torsion-free
module of rank one is isomorphic to the ring. -/
theorem nonempty_linearEquiv_of_torsionFree_finrank_one {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [NoZeroSMulDivisors R M] (h : Module.finrank R M = 1) : Nonempty (M ≃ₗ[R] R) := by
  have : Module.Free R M := Module.free_of_finite_type_torsion_free'
  exact ⟨(Module.finBasisOfFinrankEq R M h).equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)⟩

end ZInQ.Manuscript.RC.Even

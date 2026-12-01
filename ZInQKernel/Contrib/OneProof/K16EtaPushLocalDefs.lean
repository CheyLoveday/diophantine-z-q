import ZInQKernel.Contrib.OneProof.K16EtaPushEpi
import ZInQKernel.Contrib.OneProof.KatoEtaleStrictLocalize
import ZInQKernel.Contrib.OneProof.StrictHenselizationGaloisInertia

/-! # `η_*` on unramified modules: the local algebra at a closed point of `U`

`U = Spec A₀` with `A₀ = 𝓞_ℚ[1/(2M)]`, `η : Spec ℚ → U` the generic point, `Qb = AlgebraicClosure ℚ`.
For a maximal ideal `p` of `A₀`:

* `etaRp p = (A₀)_p` (a discrete valuation ring), `etaΩp p` a separable closure of its residue
  field, `etaShp p = StrictHenselization (A₀)_p (etaΩp p)`, `etaKshp p = Frac (etaShp p)`;
* `etaqp p : ℚ →+* etaKshp p` and `etagp p : StrictHenselization A₀ (etaΩp p) →+* etaKshp p` (through
  `strictLocalizationEquiv`), with `etaKshp_isPushout`: `Kˢʰ = ℚ ⊗_{A₀} A₀ˢʰ`;
* `etaιp p : etaKshp p →+* Qb` over `ℚ`, with `Qb` separable over `Kˢʰ`;
* `etaUnram_trivial`: an element of `Gal(Qb/ℚ)` fixing `Kˢʰ` acts trivially on every module
  unramified at every closed point of `U` (`EtaUnramOutside`).
-/

noncomputable section

universe u

namespace ZInQ.Contrib.K16EtaPush

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField StrictHenselization
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.K16CoeffSheaf
open ZInQ.Manuscript.RC.KatoSupport

variable (M : ℕ) [NeZero M]

/-- `A₀ = 𝓞_ℚ[1/(2M)]`, the coordinate ring of `U`. -/
abbrev EtaA := Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))

/-- The structure map `A₀ → ℚ` of the generic point. -/
abbrev etaAlgebra : Algebra (EtaA M) ℚ :=
  (IsLocalization.Away.lift ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)) (k16_isUnit_twoM ℚ M (NeZero.ne M))).toAlgebra

attribute [local instance] etaAlgebra

/-- The generic point is `Spec` of the structure map. -/
theorem k16GenericPoint_eq :
    k16GenericPoint ℚ M (NeZero.ne M) = Spec.map (CommRingCat.ofHom (algebraMap (EtaA M) ℚ)) := rfl

variable (p : Ideal (EtaA M)) [p.IsMaximal]

/-- `(A₀)_p`. -/
abbrev etaRp := Localization.AtPrime p

/-- A separable closure of the residue field of `(A₀)_p`. -/
abbrev etaΩp := SeparableClosure (ResidueField (etaRp M p))

/-- `(A₀)_p → κ(p) → Ω_p`. -/
abbrev etaRpAlgebra : Algebra (etaRp M p) (etaΩp M p) :=
  ((algebraMap (ResidueField (etaRp M p)) (etaΩp M p)).comp (residue (etaRp M p))).toAlgebra

attribute [local instance] etaRpAlgebra

/-- `A₀ → (A₀)_p → Ω_p`. -/
abbrev etaAΩAlgebra : Algebra (EtaA M) (etaΩp M p) :=
  ((algebraMap (etaRp M p) (etaΩp M p)).comp (algebraMap (EtaA M) (etaRp M p))).toAlgebra

attribute [local instance] etaAΩAlgebra

/-- `(A₀)_pˢʰ`. -/
abbrev etaShp := StrictHenselization (etaRp M p) (etaΩp M p)

/-- `Kˢʰ = Frac (A₀)_pˢʰ`. -/
abbrev etaKshp := FractionRing (etaShp M p)

end ZInQ.Contrib.K16EtaPush

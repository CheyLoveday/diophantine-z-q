module

public import ZInQKernel.Contrib.OneProof.KatoEtaleArithmeticOpen
public import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage
public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisCohomology
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.NumberTheory.LocalField.Basic

/-! # The finiteness input (F), as one documented literature hypothesis

This file states, once, the finiteness theorems of arithmetic duality that the
K16 argument uses. They are cited from the literature and are **not** proved
here. Other files take `FinitenessLiterature` as a hypothesis; it must not be
restated elsewhere.

Setting (the K16 setting at one finite level): `K` a number field, `M ≠ 0`,
`U = Spec 𝓞_K[1/(2M)]`, `Y = Spec 𝓞_K[1/2]`, and `j : U ⟶ Y` the open immersion
`katoFullOpen K M`. Coefficients are finite locally constant sheaves of 2-power
order on `U`, in the sense of `IsFiniteLocallyConstantTwoPower`: trivialised
by a finite étale surjective cover with constant value a finite group of order
`2^k`. Since `2` is invertible on `U` and on `Y`, such a sheaf is killed by an
integer invertible on `U`.

## Sources (read in full; verbatim quotations are kept with the evidence)

* J. S. Milne, *Arithmetic Duality Theorems*, second edition, BookSurge 2006
  (electronic version of the paperback text; page numbers as printed).
  - Ch. I, Theorem 4.10 (pp. 56–57) and Corollary 4.15 (p. 62): "If `S` is
    finite and `M` is a finite `G_S`-module whose order is a unit in `R_{K,S}`,
    then the groups `H^r(G_S, M)` are finite for all `r`."
  - Ch. II, Theorem 2.13 (p. 174): "Let `F` be a constructible sheaf on `U`
    such that `mF = 0` for some `m` that is invertible on `U`: (a) The groups
    `H^r(U, F)` are finite, and [Euler characteristic formula]."
    Here `U` is an open subscheme of `X = Spec 𝓞_K` (Ch. II, §2).
  - Ch. II, §0, "Constructible sheaves" (p. 146): on a scheme of Krull
    dimension one, `F` is constructible if there is a dense open `U` such that
    (a) for some finite étale covering `U' → U` the restriction of `F` to `U'`
    is the constant sheaf defined by a finite group, and (b) for all `x ∉ U`
    the stalk `F_x` is finite.
  - Ch. II, Prop. 1.1, proof (p. 149): over a henselian trait, the functor
    `F ↦ i^* j_* F` is identified with `M ↦ M^I` on Galois modules.
  - Ch. II, Prop. 2.9 (p. 170) with Theorem 2.13's proof (p. 174):
    `H^r(V, F) ≃ H^r(G_S, M)`, which makes the étale and Galois forms of (F)
    equivalent. See `KatoEtaleGaloisComparison` for that comparison.
  - Ch. I, §2 (p. 26): `K` a nonarchimedean local field, complete with finite
    residue field, `G = Gal(K^s/K)`; Theorem 2.1 (pp. 26–27): "The groups
    `Ext^r_G(M, K^{s×})` and `H^r(G, M)` are finite for all `r` if `M` is of
    finite order prime to `char(K)`."
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*,
  Astérisque 295 (2004), 117–290, §12.2, p. 220, (12.2.1)–(12.2.3): for a
  finitely generated `ℤ_p`-module `T` with continuous `Gal(ℚ̄/ℚ)`-action,
  unramified at almost all primes, and `H^q(T) = lim_n H^q(ℤ[ζ_{p^n}, 1/p], T)`
  (inverse limit along traces): `H^q(T) = 0` if `q ≠ 1, 2`, and `H^1(T)`,
  `H^2(T)` are finitely generated `ℤ_p[[G_∞]]`-modules (12.2.1); for height-0
  primes `q`, `dim H^1(T)_q − dim H^2(T)_q = rank T^-` (12.2.2); the local
  analogue (12.2.3). These Iwasawa-level statements are recorded here as
  documentation only; they are not encoded as Lean fields, because the
  Iwasawa algebra and these inverse limits are not set up in this package.
  The fields below are the finite-level inputs from which the inverse-limit
  lane works.

## Scope

* `global`: Milne II.2.13(a), verbatim content specialised to `U = Spec 𝓞_K[1/(2M)]`.
  A sheaf satisfying `IsFiniteLocallyConstantTwoPower` is constructible in
  the sense of p. 146 (take the dense open to be `U` itself; condition (b) is
  vacuous) and is killed by `2^k`, which is invertible on `U`.
* `directImage`: Milne II.2.13(a) **applied on `Y`** (where `2` is invertible) to
  the sheaf `j_* F`. That `j_* F` is constructible on `Y` follows from the
  definition on p. 146 (the restriction to `U` is `F`) together with the stalk
  description `M^I` of p. 149 at the finitely many points of `Y \ U`; this is
  an application, not a statement printed in the source.
* `localField`: Milne I.2.1, finiteness clause, for a nonarchimedean local
  field in Mathlib's sense (`IsNonarchimedeanLocalField`: locally compact,
  nontrivially valued, valuative topology), with `H^r(G, M)` taken in the
  field package's convention `Ext^r_{Mod_G}(ℤ, M)` on discrete modules.
  Henselian (non-complete) fields are not covered: for `K_v^h` combine this
  field with an identification of `Gal` of the henselisation and the
  completion. The inertia–Frobenius terms `H^i(I_v, ·)^{Frob}` are not covered.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Limits

namespace ZInQ.Contrib.K16Finiteness

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

/-- `U = Spec 𝓞_K[1/(2M)]`, the source of the wiring's `katoFullOpen K M`. -/
abbrev k16U (K : Type u) [Field K] (M : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))

/-- A sheaf on `X_ét` is finite locally constant of 2-power order if some
finite étale surjective cover `p : V ⟶ X` trivialises it, with value a finite
abelian group of order `2^k` (Milne, ADT II §0, p. 146, condition (a) with the
dense open equal to `X`). -/
def IsFiniteLocallyConstantTwoPower {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  ∃ (V : Scheme.{u}) (p : V ⟶ X) (_ : IsFinite p) (_ : Etale p) (_ : Surjective p)
    (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (k : ℕ),
    Nat.card A = 2 ^ k ∧
    Nonempty ((etaleInverseImage p).obj F ≅
      (constantSheaf V.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of A))

/-- **The finiteness input (F).** A single named hypothesis collecting the
cited finiteness theorems; see the module docstring for the exact sources,
pages and the scope of each field. Nothing here is proved in Lean. -/
structure FinitenessLiterature : Prop where
  /-- Milne, ADT (2nd ed.), II, Theorem 2.13(a), p. 174, on `U = Spec 𝓞_K[1/(2M)]`
  (equivalently, via ADT II, Prop. 2.9, p. 170, Milne ADT I, Cor. 4.15, p. 62:
  `H^r(G_S, M)` is finite for finite `M` of order invertible on `U`). -/
  global : ∀ (K : Type u) [Field K] [NumberField K] (M : ℕ), M ≠ 0 →
    ∀ (F : Sheaf (k16U K M).smallEtaleTopology AddCommGrpCat.{u}),
      IsFiniteLocallyConstantTwoPower F → ∀ q : ℕ, Finite (Sheaf.H F q)
  /-- Milne, ADT (2nd ed.), II, Theorem 2.13(a), p. 174, applied on
  `Y = Spec 𝓞_K[1/2]` to the constructible sheaf `j_* F` (constructibility:
  II §0, p. 146 and II, Prop. 1.1, p. 149). In degree 2 this is
  `Finite (H²(Y, j_* F))`. -/
  directImage : ∀ (K : Type u) [Field K] [NumberField K] (M : ℕ), M ≠ 0 →
    ∀ (F : Sheaf (k16U K M).smallEtaleTopology AddCommGrpCat.{u}),
      IsFiniteLocallyConstantTwoPower F →
        ∀ q : ℕ, Finite (Sheaf.H ((katoFullDirectImage K M).obj F) q)
  /-- Milne, ADT (2nd ed.), I, Theorem 2.1, pp. 26–27 (finiteness clause): for a
  nonarchimedean local field `L` and a finite discrete `Gal(Ω/L)`-module of
  order invertible in `L`, every `H^r(Gal(Ω/L), M) = Ext^r(ℤ, M)` is finite. -/
  localField : ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (Ω : Type u) [Field Ω] [Algebra L Ω]
    [IsSepClosed Ω] [Algebra.IsSeparable L Ω] (N : DiscreteGMod (Ω ≃ₐ[L] Ω)),
      Finite N.obj.V → (Nat.card N.obj.V : L) ≠ 0 →
        ∀ q : ℕ, Finite (Abelian.Ext (trivialZ (Ω ≃ₐ[L] Ω)) N q)

end ZInQ.Contrib.K16Finiteness

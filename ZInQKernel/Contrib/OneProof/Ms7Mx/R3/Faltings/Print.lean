import ZInQKernel.HDecomp.Conductor.LadicCond
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic

/-!
# Faltings 1983, Korollar 2 (iii ⇒ i), at `K = ℚ`, in the printed Tate-module form

**The print.** G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*,
Invent. Math. 73 (1983), 349–366, §5, p. 361 (setting of §5 on p. 360). Verbatim:

* p. 360, §5: "Sei `K` Zahlkörper, `A/K` eine abelsche Varietät der Dimension `g`, `l` eine
  Primzahl, `T_l = T_l(A)` der Tate-Modul, auf dem `π = Gal(K̄/K)` operiert."
* p. 361: "Die `L`-Reihe eines `A`'s ist bekanntlich definiert als
  `L(A, s) = ∏_v 1/det(1 − (N_v)^{−s}·F_v | T_l(A)) = ∏_v L_v(A, s)`, wobei das Produkt über
  fast alle Stellen von `K` zu erstrecken ist. Die lokalen `L`-Faktoren `L_v(A, s)` sind
  unabhängig von `l`."
* p. 361: "**Korollar 2.** Seien `A₁, A₂` wie im Korollar 1. Es sind äquivalent
  i) `A₁` und `A₂` sind isogen. […] iii) `L_v(s, A₁) = L_v(s, A₂)` für fast alle Stellen `v`
  von `K`." (Korollar 1: "Seien `A₁` und `A₂` abelsche Varietäten über `K`.")
* Proof, p. 361: "Die Äquivalenz von i) und ii) folgt aus Satz 4, die von ii) und iii) aus
  Satz 3 (+Čebotarev), und aus ii) folgt iv) folgt iii) ist trivial."

**Formalized** (`Faltings1983Kor2TateQ`): the implication iii) ⇒ i) for `K = ℚ` and `A₁, A₂`
elliptic curves over `ℚ`, given by Weierstrass equations `E₁, E₂` with `E.IsElliptic`.

**Reading steps.**
1. `K = ℚ`, `K̄ = ℚ̄ = PkgI4.Qbar`, `π = Gal(ℚ̄/ℚ) = PkgI4.GQ`; the finite places of `ℚ` are the
   primes `p`, and "fast alle Stellen" is "all primes outside a finite set `S`".
2. An elliptic curve over `ℚ` (an abelian variety of dimension `1`) is given by a Weierstrass
   equation `E` with nonzero discriminant; "isogen" is read as the existence of an isogeny
   `E₁ → E₂` over `ℚ`, Tau Ceti's `TauCeti.Isogeny E₁.toAffine E₂.toAffine` (as in the consumer
   `Faltings1983Kor2EllipticQ`).
3. `T_l(A)` is Tau Ceti's Tate module `TauCeti.TateModule ℓ (E⁄ℚ̄).toAffine.Point` (the
   homological `lim E[ℓⁿ]`) with the Galois action
   `WeierstrassCurve.tateModuleGaloisRepresentation`.
4. `F_v` is an arithmetic Frobenius at a place `v` of `ℚ̄` above `p` (`PkgI4.LiesOver`,
   `PkgI4.IsArithFrob`), and the statement is asked for every such place and every such
   Frobenius element.
5. `det(1 − (N_v)^{−s}·F_v | T_l(A))` is the reversed characteristic polynomial
   `det(1 − X·F_v)` (Mathlib's `Matrix.charpolyRev`) of the matrix of `F_v` in a `ℤ_ℓ`-basis of
   `T_ℓ`, at `X = N_v^{−s}`; so iii) is read as equality of these polynomials in `ℤ_ℓ[X]`, in all
   bases, for one fixed prime `ℓ` (the print says the factors do not depend on `l`).

This file states the proposition only; nothing here asserts it.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open PkgI4
open scoped WeierstrassCurve

open scoped Classical in
/-- **PRINT**, Faltings, Invent. Math. 73 (1983), §5, Korollar 2, iii) ⇒ i), p. 361, at `K = ℚ`
for elliptic curves (reading steps in the module docstring): if for a prime `ℓ` the local
factors `det(1 − X·F_v | T_ℓ(E_i))` of `E₁` and `E₂` agree at all primes outside a finite set,
then `E₁` and `E₂` are isogenous. -/
def Faltings1983Kor2TateQ : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ), E₁.IsElliptic → E₂.IsElliptic →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
        ∀ (v : ValuationSubring Qbar), LiesOver v p → ∀ σ : GQ, IsArithFrob σ v p →
          ∀ (b₁ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₁⁄Qbar).toAffine.Point))
            (b₂ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₂⁄Qbar).toAffine.Point)),
            (LinearMap.toMatrix b₁ b₁ (E₁.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
              (LinearMap.toMatrix b₂ b₂ (E₂.tateModuleGaloisRepresentation ℓ σ)).charpolyRev) →
        Nonempty (TauCeti.Isogeny E₁.toAffine E₂.toAffine)

end ZInQ.Contrib.OneProof.Ms7Mx.R3

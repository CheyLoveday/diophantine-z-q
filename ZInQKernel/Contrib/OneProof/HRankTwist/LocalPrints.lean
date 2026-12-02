import ZInQKernel.HDecomp.Conductor.LadicCond
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Newform
import ZInQKernel.Contrib.OneProof.HRankTwist.Prints

/-!
# Local print rows for the twist route to `hRank` (Phase 0, rows R2–R6)

Single-print rows, stated as propositions over existing objects. Nothing here asserts them and
nothing here is proved. Each docstring quotes the print with its locator and lists the reading
steps (dictionary items) a reader has to accept.

* `DDTProp212a`: Darmon–Diamond–Taylor, *Fermat's Last Theorem* (2007 revision), Prop. 2.12 (a),
  p. 57.
* `Serre1972Sec56a`: Serre, Invent. Math. 15 (1972), §5.6 a), pp. 311–312 (setting §5.1, p. 303);
  `Serre1972Sec56a3` adds the sub-case a₃) (`p = 2`), as a separate optional row.
* `DDTThm31ae`: Darmon–Diamond–Taylor, Thm 3.1 (a) and (e), pp. 85–86.
* `ALThm3`: Atkin–Lehner, Math. Ann. 185 (1970), Thm 3, p. 147.
* `TateThm2`: Tate, Invent. Math. 23 (1974), Thm 2 and display (28), p. 187.
* `TateThm4`: Tate, Invent. Math. 23 (1974), Thm 4, p. 190 (setting §6, pp. 188–189).
* `Serre1972Sec41Rem2` (R6S′): Serre, Invent. Math. 15 (1972), §4.1, Remarques 2), p. 294
  (notation §4.1, p. 293; §3.6, pp. 290–291; §5.1, p. 303).

## Objects used (all existing unless marked added)

* `G_ℚ = Gal(ℚ̄/ℚ)` is `PkgI4.GQ`; `G_{ℚ_p} = Gal(ℚ̄_p/ℚ_p)` is `PkgI4.GQp p`, mapped to `G_ℚ` by
  `PkgI4.decomp p` (restriction along an embedding `ℚ̄ → ℚ̄_p`; its image is a decomposition group,
  defined up to conjugation). Inertia `I_p ⊂ G_{ℚ_p}` is `LadicCond.inertiaSet`, the absolute upper
  filtration `I_p^u` is `LadicCond.upperAbs p u`, and `codim ρ^S` is `LadicCond.codimInv ρ S`.
  Places of `ℚ̄` above `p`, their inertia subgroups and arithmetic Frobenius elements are
  `PkgI4.LiesOver`, Mathlib's `ValuationSubring.inertiaSubgroup` and `PkgI4.IsArithFrob`.
* The `ℓ`-adic representation of an elliptic curve is Tau Ceti's
  `WeierstrassCurve.tateModuleGaloisRepresentation` on `T_ℓ E = lim E[ℓⁿ]` (the homological Tate
  module); the action on `E_n = E[n]` is `WeierstrassCurve.torsionGaloisAction`.
* Reduction types are Mathlib's `HasGoodReduction`, `HasMultiplicativeReduction`,
  `HasSplitMultiplicativeReduction` and `IsMinimal` over `ℤ_p` (for `E/ℚ`, after base change to
  `ℚ_p`) or over a discrete valuation ring `R`.
* The cyclotomic character is Mathlib's `cyclotomicCharacter`; newforms are Tau Ceti's
  `HeckeRing.GL2.Newform`; `T_p`, `U_q` are `heckeTCuspNat`, `heckeUCuspNat`; the Atkin–Lehner
  matrices are `IsALWMatrix` (`HRankTwist.Prints`).
* Added: `IsLocalArithFrob` (an arithmetic Frobenius in `G_{ℚ_p}`), `epsLocal` (the `ℓ`-adic
  cyclotomic character of `G_{ℚ_p}`, as a `ℚ_ℓ`-valued function) and `IsTateMatrixRep` (a matrix
  form of `ρ_{E,ℓ}|_{G_p}` in a `ℤ_ℓ`-basis of `T_ℓ E`).
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist.Local

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane MeasureTheory Polynomial
open scoped WeierstrassCurve ModularForm MatrixGroups

/-- **DEFINITION (added)**, an arithmetic Frobenius in `G_{ℚ_p}`: `σ` induces `x ↦ x^p` on the
residue field `𝔽̄_p` of `ℚ̄_p`, i.e. `|σx − x^p| < 1` for every `|x| ≤ 1`. This is the local
counterpart of `PkgI4.IsArithFrob`; Darmon–Diamond–Taylor, p. 50: "the Frobenius element
`Frob_p`, the automorphism of `𝔽̄_p` which raises elements of `𝔽̄_p` to their `p`th power", lifted
along `G_{ℚ_p} → G_{𝔽_p}`. -/
def IsLocalArithFrob (p : ℕ) [Fact p.Prime] (σ : GQp p) : Prop :=
  ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1

/-- **DEFINITION (added)**, the `ℓ`-adic cyclotomic character of `G_{ℚ_p}`, read
in `ℚ_ℓ`: Mathlib's `cyclotomicCharacter` of `ℚ̄_p` at `ℓ`, applied to `σ`. Darmon–Diamond–Taylor,
p. 50: "`ε_ℓ : G_F → ℤ_ℓ^×` denote the `ℓ`-adic cyclotomic character, i.e. if `ζ` is an `ℓ`-power
root of unity in `F̄` then `σ(ζ) = ζ^{ε_ℓ(σ)}`" (`cyclotomicCharacter.spec`). -/
def epsLocal (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (σ : GQp p) : ℚ_[ℓ] :=
  ((cyclotomicCharacter (PadicAlgCl p) ℓ σ.toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ])

open Classical in
/-- **DEFINITION (added)**, a matrix form of `ρ_{E,ℓ}|_{G_p}` over `ℚ_ℓ`: `ρ'` sends `σ ∈ G_{ℚ_p}`
to the matrix of `ρ_{E,ℓ}(decomp σ)` on `T_ℓ E` in some `ℤ_ℓ`-basis `b`, read in `ℚ_ℓ`. This is
the representation on `V_ℓ E = T_ℓ E ⊗ ℚ_ℓ` in the basis `b ⊗ 1`. Two such forms differ by
conjugation in `GL₂(ℤ_ℓ)` (change of `b`). -/
def IsTateMatrixRep (E : WeierstrassCurve ℚ) (ℓ p : ℕ) [Fact ℓ.Prime] [Fact p.Prime]
    (ρ' : GQp p →* GL (Fin 2) ℚ_[ℓ]) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E⁄Qbar).toAffine.Point),
    ∀ σ : GQp p, ((ρ' σ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
      (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ (decomp p σ))).map
        (algebraMap ℤ_[ℓ] ℚ_[ℓ])

/-- **PRINT (R2)**, Darmon–Diamond–Taylor, *Fermat's Last Theorem*, in *Elliptic curves, modular
forms and Fermat's Last Theorem* (2nd ed.), 2007 revision of the 1995 text, Prop. 2.12 (a),
p. 57 (printed page = PDF page). This is a proposition; nothing here asserts it.

Verbatim printed text, p. 57 (lines 22–31 of the text extract of that page):
"**Proposition 2.12** *Suppose that `E` has
multiplicative reduction at `p`. Let `q = q_{E,p} ∈ pℤ_p` be the multiplicative Tate period
attached to `E`, defined as in section 1.1. Let `δ : G_p/I_p → {±1}` be the unique non-trivial
unramified quadratic character of `G_p` if `E` has non-split multiplicative reduction, and let `δ`
be the trivial character if `E` has split multiplicative reduction. Then (a)
`ρ_{E,ℓ}|_{G_p} ∼ (ε_ℓ ∗; 0 1) ⊗ δ`, and if `ℓ ≠ p` then `m_p(ρ_{E,ℓ}) = 1`.* [(b) on p. 57 and
(c), (d) on p. 58 omitted]"
Conventions: p. 50 (`ε_ℓ`, `Frob_p` arithmetic, `I_p`); the upper filtration `I_p^u` (introduced
on pp. 50–51; p. 51 gives its range and properties and refers to Serre, *Corps locaux*,
Ch. IV, §3, for its definition); p. 54:
"If `p ≠ ℓ` then we define the conductor, `m_p(ρ)`, of `ρ` at `p` by
`m_p(ρ) = ∫_{−1}^∞ codim ρ^{I_p^u} du = codim ρ^{I_p} + ∫_0^∞ codim ρ^{I_p^u} du`"; p. 56:
"`T_ℓ E = lim← E[ℓⁿ](ℚ̄)` […] so we get a representation (defined up to conjugation)
`ρ_{E,ℓ} : G_ℚ → GL₂(ℤ_ℓ)`".

Formalized: clause (a), both parts; clauses (b), (c), (d) (the mod `ℓ` statement with the Tate
period on p. 57, and the unramifiedness criterion for `ρ̄_{E,ℓ}` and the finite flat group scheme
on p. 58) are dropped as a stated reading step (as for R1). `q` does not appear in the
formalized conclusion (of the printed clauses, only (b) uses it), but it is essential to the
proof of (a): the sketch on p. 58 starts from Tate's `E(ℚ̄_p) ≅ (ℚ̄_p^×/q^ℤ)(δ)` as
`G_p`-modules, and, for the conductor clause, `v_p(q) > 0` (`q ∈ pℤ_p`, p. 20) is what makes
`I_p` act non-trivially on `T_ℓ E` when `ℓ ≠ p` (through the Kummer character of `q`), so that
`codim ρ^{I_p} = 1`. Reading
steps: (i) `E/ℚ`
is a Weierstrass equation that is minimal at `p` (Mathlib's `HasMultiplicativeReduction` over
`ℤ_p` includes `IsMinimal`); the print speaks of the curve, and `ρ_{E,ℓ}` does not depend on the
model; (ii) "split" is Mathlib's `HasSplitMultiplicativeReduction`; (iii) "the unique non-trivial
unramified quadratic character" is read as every continuous `δ : G_{ℚ_p} → {±1}` trivial on
`I_p` and non-trivial (unique, since `G_{ℚ_p}/I_p ≅ Ẑ`); in the split case `δ = 1`; (iv)
`ρ_{E,ℓ}|_{G_p}` is read through any matrix form `ρ'` (`IsTateMatrixRep`; such forms exist once
`T_ℓ E` is free of rank 2, `WeierstrassCurve.finrank_tateModule`); "`∼`" is conjugation in
`GL₂(ℚ_ℓ)` (equivalence of the representations on `V_ℓ E`), "`∗`" is some entry depending on `σ`,
and `⊗ δ` multiplies by `δ(σ)`; (v) `ε_ℓ` is `epsLocal`; (vi) `m_p` is `LadicCond`'s
`codimInv ρ' I_p + ∫_0^∞ codimInv ρ' I_p^u du`, the second printed form; it is invariant under
conjugation, so the choice of `ρ'` does not matter; (vii) `ℓ` ranges over all primes,
`ℓ = p` included, as printed. -/
def DDTProp212a : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime],
    (E.baseChange ℚ_[p]).HasMultiplicativeReduction ℤ_[p] →
    ∀ δ : GQp p →* ℤˣ, Continuous δ → (∀ σ ∈ (inertiaSet : Set (GQp p)), δ σ = 1) →
      ((E.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p] → δ = 1) →
      (¬ (E.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p] → δ ≠ 1) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ' : GQp p →* GL (Fin 2) ℚ_[ℓ]), IsTateMatrixRep E ℓ p ρ' →
      (∃ g : GL (Fin 2) ℚ_[ℓ], ∀ σ : GQp p, ∃ c : ℚ_[ℓ],
        ((g * ρ' σ * g⁻¹ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
          (((δ σ : ℤ) : ℚ_[ℓ])) • !![epsLocal p ℓ σ, c; 0, 1]) ∧
      (ℓ ≠ p →
        (codimInv ρ' (inertiaSet : Set (GQp p)) : ℝ) +
            ∫ u in Set.Ioi (0 : ℝ), (codimInv ρ' (upperAbs p u) : ℝ) = 1)

open Classical in
/-- **PRINT (R3)**, Serre, *Propriétés galoisiennes des points d'ordre fini des courbes
elliptiques*, Invent. Math. 15 (1972), 259–331, §5.6 a), pp. 311–312, with the setting of §5.1
(which begins on p. 302), p. 303, and the definition of semi-stability, §5.4, pp. 305–306 (printed
page = PDF page + 257).
This is a proposition; nothing here asserts it.

Verbatim printed text. §5.1 (begins p. 302), p. 303: "Dans tout le § (n° 5.10 excepté), *le
corps de base est le corps* **Q** *des nombres rationnels*, et l'équation (∗) est choisie de
manière à donner un *modèle standard* de `E`, au sens de Néron [16]. En particulier, les
coefficients `a₁, …, c₆` sont *entiers*." §5.4, pp. 305–306: "le modèle de Néron de `E` est
*semi-stable*. Cela signifie (cf. n° 4.2) que, si `E` a mauvaise réduction en un nombre premier
`p` (i.e. si `p ∈ S_E`), cette mauvaise réduction est *de type multiplicatif*". §5.6, p. 311:
"Lorsque `E` n'est pas semi-stable en un nombre premier `p`, il y a lieu d'introduire un certain
groupe fini `Φ_p ≠ {1}` qui mesure le défaut de semi-stabilité en `p`; […] On le définit de façon
différente suivant que `j` est, ou non, entier en `p`. *a) Définition de `Φ_p` lorsque `j` est
entier en `p`* Il y a «potentiellement bonne réduction» en `p`, et l'on peut appliquer les
résultats de Serre-Tate [30], § 2. Notons `I_p` le sous-groupe d'inertie de `G` en `p` (défini à
conjugaison près). D'après [30], *loc. cit.*, l'action de `I_p` sur les `E_n` (avec `n` non
divisible par `p`) se fait par l'intermédiaire d'un certain quotient fini `Φ_p` de `I_p`:
`I_p → Φ_p → Aut(E_n)`," p. 312: "et `Φ_p → Aut(E_n)` est injectif si `n ≥ 3`."

Formalized, exactly as printed: for `E/ℚ` with integral
coefficients, minimal at every prime, not semi-stable at `p` (neither good nor multiplicative
reduction at `p`) and with `j` integral at `p`, and for the inertia group `I_p` at any place `v`
of `ℚ̄` above `p`: there is a normal subgroup `N` of `I_p` of finite index with `I_p/N ≠ {1}`
(`Φ_p = I_p/N ≠ {1}`, p. 311, first paragraph of §5.6), acting trivially on every `E_n` with
`p ∤ n` (the action factors through `Φ_p`), such that `I_p/N` acts faithfully on `E_n` for
`n ≥ 3`, `p ∤ n`. Reading steps: (i) **transport to Serre's model** (not a synonym): the row
quantifies over Weierstrass equations over `ℚ` with integral coefficients that are minimal at
every prime (Mathlib's `IsMinimal` over every `ℤ_q`); any such equation is `ℚ`-isomorphic to
Serre's "*modèle standard* de `E`, au sens de Néron" (p. 303) (both are global minimal integral
equations, related by a change of variables), and `j`, the reduction types at every `p` and the
Galois modules `E_n` with their action carry over along that isomorphism, so the row states
Serre's assertion transported to the given equation; (ii) `I_p` "défini à conjugaison près" is read
at every place `v` above `p` (`PkgI4.LiesOver`), the inertia subgroup of Mathlib's decomposition
subgroup; (iii) `E_n` is `E(ℚ̄)[n]` with `torsionGaloisAction`; (iv) "`j` est entier en `p`" (p.
311, heading of §5.6 a)) is `v_p(j) ≥ 0`; (v) not stated here, all on p. 312: the sub-cases a₁)–a₃)
(a₃) is `Serre1972Sec56a3`), the interpretation `Φ_p ≅ Gal(L/ℚ_{p,nr})` ([30], p. 498, cor. 3), the
embedding of `Φ_p` into the automorphism group of the reduction `Ẽ` over `𝔽̄_p` ([30], p. 497, dém.
du th. 2), and the congruence `Card(Φ_p) · v_p(Δ) ≡ 0 (mod. 12)`. -/
def Serre1972Sec56a : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆) →
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    ∀ (p : ℕ) [Fact p.Prime],
      ¬ ((E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] ∨
        (E.baseChange ℚ_[p]).HasMultiplicativeReduction ℤ_[p]) →
      0 ≤ padicValRat p E.j →
      ∀ v : ValuationSubring Qbar, LiesOver v p →
        ∃ N : Subgroup (v.inertiaSubgroup ℚ), N.Normal ∧ N.FiniteIndex ∧ N ≠ ⊤ ∧
          (∀ n : ℕ, ¬ p ∣ n → ∀ τ ∈ N,
            E.torsionGaloisAction (K := Qbar) (n : ℤ)
              ((τ : v.decompositionSubgroup ℚ) : Qbar ≃ₐ[ℚ] Qbar) = 1) ∧
          (∀ n : ℕ, ¬ p ∣ n → 3 ≤ n → ∀ τ : v.inertiaSubgroup ℚ,
            E.torsionGaloisAction (K := Qbar) (n : ℤ)
              ((τ : v.decompositionSubgroup ℚ) : Qbar ≃ₐ[ℚ] Qbar) = 1 → τ ∈ N)

open Classical in
/-- **PRINT (R3, optional sub-case a₃))**, Serre, Invent. Math. 15 (1972), §5.6 a₃), p. 312:
"a₃) `p = 2`. Le groupe `Φ_p` est isomorphe à un sous-groupe de **SL**₂(**F**₃). Son ordre est 2,
3, 4, 6, 8 ou 24." This is a proposition; nothing here asserts it.

Formalized: the conclusion of `Serre1972Sec56a` at `p = 2`, with the same `N`, together with an
injective homomorphism `Φ_2 = I_2/N → SL₂(𝔽₃)` and `|Φ_2| ∈ {2, 3, 4, 6, 8, 24}`. Same
hypotheses and reading steps as `Serre1972Sec56a`, including reading step (i), the transport of
the statement from Serre's standard model (setting §5.1, which begins on p. 302) to any integral,
everywhere-minimal equation. -/
def Serre1972Sec56a3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆) →
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    ∀ [Fact (Nat.Prime 2)],
      ¬ ((E.baseChange ℚ_[2]).HasGoodReduction ℤ_[2] ∨
        (E.baseChange ℚ_[2]).HasMultiplicativeReduction ℤ_[2]) →
      0 ≤ padicValRat 2 E.j →
      ∀ v : ValuationSubring Qbar, LiesOver v 2 →
        ∃ (N : Subgroup (v.inertiaSubgroup ℚ)) (_ : N.Normal), N.FiniteIndex ∧ N ≠ ⊤ ∧
          (∀ n : ℕ, ¬ 2 ∣ n → ∀ τ ∈ N,
            E.torsionGaloisAction (K := Qbar) (n : ℤ)
              ((τ : v.decompositionSubgroup ℚ) : Qbar ≃ₐ[ℚ] Qbar) = 1) ∧
          (∀ n : ℕ, ¬ 2 ∣ n → 3 ≤ n → ∀ τ : v.inertiaSubgroup ℚ,
            E.torsionGaloisAction (K := Qbar) (n : ℤ)
              ((τ : v.decompositionSubgroup ℚ) : Qbar ≃ₐ[ℚ] Qbar) = 1 → τ ∈ N) ∧
          (∃ φ : (v.inertiaSubgroup ℚ) ⧸ N →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
            Function.Injective φ) ∧
          Nat.card ((v.inertiaSubgroup ℚ) ⧸ N) ∈ ({2, 3, 4, 6, 8, 24} : Finset ℕ)

/-- **PRINT (R4)**, Darmon–Diamond–Taylor, *Fermat's Last Theorem* (2007 revision), Theorem 3.1,
clauses (a) and (e), pp. 85–86 (page image of p. 86 read). This is a proposition; nothing here
asserts it.

Verbatim printed text. Setting, p. 85: "We regard `K` as a subfield of `ℚ̄_ℓ` and fix embeddings
`ℚ̄ ↪ ℚ̄_ℓ` and `ℚ̄ ↪ ℂ̄`. […] Let `K'_f` denote the `K`-algebra in `ℚ̄_ℓ` generated by the Fourier
coefficients of `f`. […] We define `ρ_f : G_ℚ → GL₂(K'_f)` as the pushforward of (3.1.1) […] We
also let `ψ'_f` denote the finite order `ℓ`-adic character `G_ℚ ↠ Gal(ℚ(ζ_{N_f})/ℚ) → (K'_f)^×`
obtained from `ψ_f`. […] In the statement we fix `f` as above and write simply `N`, `a_n`, `ρ`,
`ψ`, `ψ'` and `K'` for `N_f`, `a_n(f)`, `ρ_f`, `ψ_f`, `ψ'_f` and `K'_f` respectively.
**Theorem 3.1** *The `ℓ`-adic representation `ρ : G_ℚ → GL₂(K')` has the following
properties.*" p. 86: "*(a) If `p ∤ Nℓ` then `ρ` is unramified at `p` and `ρ(Frob_p)` has
characteristic polynomial `X² − a_pX + pψ(p)`.* […] *(e) Suppose that `p ≠ ℓ` and `p ∥ N`. Let
`χ` denote the unramified character `G_p → (K')^×` satisfying `χ(Frob_p) = a_p`. If `p` does not
divide the conductor of `ψ`, then `ρ|_{G_p}` is of the form `(χε ∗; 0 χ)`. If `p` divides the
conductor of `ψ`, then `ρ|_{G_p}` is of the form `χ^{−1}εψ'|_{G_p} ⊕ χ`.*"

Formalized, in the printed existence form (no "for every `ρ` satisfying (a)"): for a newform `f`
of weight 2, level `N` and nebentypus `ψ` (Tau Ceti `Newform N 2`, `ψ = f.χ`), a prime `ℓ`,
embeddings `ιC : ℚ̄ → ℂ`, `ιL : ℚ̄ → ℚ̄_ℓ`, the algebraic numbers `α_n` (`ιC(α_n) = a_n`) and
`β_n` (`ιC(β_n) = ψ(n)`), and a finite extension `K` of `ℚ_ℓ` in `ℚ̄_ℓ`, there is a continuous
`ρ : G_ℚ → GL₂(ℚ̄_ℓ)` with entries in `K' = ℚ_ℓ(K ∪ {ιL(α_n)})` satisfying (a) and (e); in (e),
for `p ≠ ℓ`, `p ∥ N`, an unramified continuous `χ` with `χ(Frob_p) = a_p` exists, and both form
sentences hold for every such `χ`. Clauses (b), (c), (d), (f), (g) are dropped as a stated
reading step (as for R1).
Reading steps: (i) **coefficients**: the print's `K` is any finite extension of `ℚ_ℓ` inside
`ℚ̄_ℓ` (p. 85, unconditioned) and `K' = K'_f` is the `K`-algebra generated by the coefficients,
i.e. the compositum of `K` with the closure of `ιL` of the coefficient field (a finite extension
of `ℚ_ℓ`, so the `K`-algebra is the field `ℚ_ℓ(K ∪ {ιL(α_n)})`); `ρ` is stated with values in
`GL₂(ℚ̄_ℓ)` and entries in `K'` (the printed setting, `ℚ̄_ℓ = PadicAlgCl ℓ` with the fixed
embeddings), rather than over a number-field completion `K_λ`: Mathlib has no `ℚ_ℓ`-algebra
structure on `adicCompletion`, which the cyclotomic character `ε` needs; (ii) the coefficients
`a_n` and the values `ψ(n)` enter through algebraic `α_n`, `β_n` (the print's `K_f` is a number
field; `ψ(n)` is a root of unity or `0`); `a_p` and `ψ(p)` in `ℚ̄_ℓ` are `ιL(α_p)`, `ιL(β_p)`;
(iii) "unramified at `p`" is `PkgI4.GaloisRep.UnramifiedAt`; `ρ(Frob_p)` is `ρ(σ)` for every
arithmetic Frobenius `σ` at every place above `p` (`PkgI4.IsArithFrob`); (iv) `ρ|_{G_p}` is
`ρ ∘ decomp p`; "of the form `M`" is conjugation by some `g ∈ GL₂` with entries in `K'`; "`∗`" is
an entry depending on `σ`; (v) "the unramified character `χ` satisfying `χ(Frob_p) = a_p`" is
read as: a continuous character of `G_{ℚ_p}` trivial on `I_p` with `χ(σ) = ιL(α_p)` at every
arithmetic Frobenius `σ` of `G_{ℚ_p}` (`IsLocalArithFrob`); such `χ` exist, and the form sentences
are stated for every one of them; `χ` is unique (`G_{ℚ_p}/I_p` is topologically generated by
Frobenius), and its values lie in `K'` because `K'` is complete; (v′) **existence of `χ`** is read
from the definite description on p. 86, "Let `χ` denote the unramified character
`G_p → (K')^×` satisfying `χ(Frob_p) = a_p`", which presupposes that such a `χ` exists.
Supporting prints: `a_p` is an algebraic integer (p. 32: "the sublattice `Λ` of `V` is stable
under the action of all the Hecke operators `T_n`"; p. 29, after Definition 1.16:
"`a_n(f) = a_1(f)λ(T_n)`"); Theorem 1.27, p. 34 (citing [Hi2], Lemma 3.2): "(b) If `p||N_f`
and `p` does not divide `N_χ` then `a_p² = χ₀(p)` where `χ₀` is the primitive character
associated to `χ`. (c) If `p` divides `N_f` and `p` does not divide `N_f/N_χ` then
`|a_p| = √p`."; and p. 50: "The group
`G_{𝔽_p}` is isomorphic to `Ẑ` […] A natural topological generator is provided by the Frobenius
element `Frob_p`". From these, for `p ∥ N`, `p ≠ ℓ`, `a_p` is an `ℓ`-adic unit (a root of unity
if `p ∤ cond ψ`; of absolute value `√p` at every complex place, an algebraic integer dividing a
power of `p`, otherwise), and `G_{ℚ_p}/I_p ≅ G_{𝔽_p} ≅ Ẑ`, so an unramified continuous character
with that value exists and is unique. The step from "`a_p` is an `ℓ`-adic unit" to "such a
character exists" is not printed in DDT and is not proved in Lean here; a reader who does not
accept existence read from the presupposition must supply it; (vi) `ε` is the `ℓ`-adic
cyclotomic character of `G_{ℚ_p}` (`epsLocal`), read in `ℚ̄_ℓ`; (vii) `ψ'` is `ψ` composed with
Mathlib's `modularCyclotomicCharacter` (`G_ℚ → (ℤ/N)^×`, `σ(ζ) = ζ^{a(σ)}`), read through `β`; its
`Nat.card (rootsOfUnity N ℚ̄) = N` argument is a binder (true for `ℚ̄`); (viii) "the conductor of
`ψ`" is Mathlib's `DirichletCharacter.conductor` of `f.dirichletLift`; `p ∥ N` is `p ∣ N`, `p² ∤ N`;
(ix) **character convention**: DDT, p. 84: "Let `ψ_f` denote the character of `f`, i.e., the
homomorphism `(ℤ/N_fℤ)^× → K_f^×` defined by mapping `d` to the eigenvalue of `⟨d⟩` on `f`". DDT pp.
26–27 define `⟨d⟩` on `S₂(Γ₁(N))` by "`⟨d⟩f(τ) = (cτ + d)^{−2} f((aτ + b)/(cτ + d))`" for `(a b; c
d) ∈ Γ₀(N)`, and the `χ`-eigenspace `S₂(N, χ)` by "`f((aτ + b)/(cτ + d)) = χ(d)(cτ + d)² f(τ)`, for
all `(a b; c d) ∈ Γ₀(N)`" (`χ`, not `χ⁻¹`). Tau Ceti's `f.χ` is the same eigenvalue: `f ∈
cuspFormCharSpace 2 f.χ`, and `mem_cuspFormCharSpace_iff` reads `⟨d⟩ f = χ(d) • f` for the diamond
operator `diamondOpCuspHom`, which by `mem_cuspFormCharSpace_iff_nebentypus` and
`Gamma0Map_toHomUnits_gamma0Twist` is the weight-2 slash by any `γ ∈ Γ₀(N)` whose lower-right entry
is `d` mod `N`, i.e. DDT's `⟨d⟩`; `f.dirichletLift` is `f.χ` extended by zero. So no `ψ ↦ ψ⁻¹` is
applied. -/
def DDTThm31ae : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α β : ℕ → Qbar),
    (∀ n : ℕ, ιC (α n) = (qExpansion 1 f.toCuspForm).coeff n) →
    (∀ n : ℕ, ιC (β n) = f.dirichletLift n) →
    ∀ K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] K →
    ∃ ρ : GaloisRep ℓ 2,
      (∀ (σ : GQ) (i j : Fin 2), ρ.mat σ i j ∈
        IntermediateField.adjoin ℚ_[ℓ] ((K : Set (PadicAlgCl ℓ)) ∪ Set.range (fun n ↦ ιL (α n)))) ∧
      -- (a)
      (∀ p : ℕ, p.Prime → ¬ p ∣ N * ℓ →
        ρ.UnramifiedAt p ∧
          ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
            (ρ.mat σ).charpoly =
              X ^ 2 - C (ιL (α p)) * X + C ((p : PadicAlgCl ℓ) * ιL (β p))) ∧
      -- (e)
      (∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
        (∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
          (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
          ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p)) ∧
        ∀ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ →
          (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) →
          (∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p)) →
          (¬ p ∣ f.dirichletLift.conductor →
            ∃ g : GL (Fin 2) (PadicAlgCl ℓ),
              (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j ∈
                IntermediateField.adjoin ℚ_[ℓ]
                  ((K : Set (PadicAlgCl ℓ)) ∪ Set.range (fun n ↦ ιL (α n)))) ∧
              ∀ σ : GQp p, ∃ c : PadicAlgCl ℓ,
                ((g * ρ.restrictLocal p σ * g⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
                    Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
                  !![(χ σ : PadicAlgCl ℓ) * algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (epsLocal p ℓ σ), c;
                    0, (χ σ : PadicAlgCl ℓ)]) ∧
          (p ∣ f.dirichletLift.conductor → ∀ hN : Nat.card (rootsOfUnity N Qbar) = N,
            ∃ g : GL (Fin 2) (PadicAlgCl ℓ),
              (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j ∈
                IntermediateField.adjoin ℚ_[ℓ]
                  ((K : Set (PadicAlgCl ℓ)) ∪ Set.range (fun n ↦ ιL (α n)))) ∧
              ∀ σ : GQp p,
                ((g * ρ.restrictLocal p σ * g⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
                    Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
                  !![((χ σ)⁻¹ : (PadicAlgCl ℓ)ˣ) *
                      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (epsLocal p ℓ σ) *
                      ιL (β ((modularCyclotomicCharacter Qbar hN
                        (decomp p σ).toRingEquiv : ZMod N)).val), 0;
                    0, (χ σ : PadicAlgCl ℓ)]))

/-- **PRINT (R5)**, Atkin–Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160,
Theorem 3, p. 147 (page image read; printed page = PDF page + 132). This is a proposition;
nothing here asserts it.

Verbatim printed text, p. 147: "**Theorem 3.** *Suppose that `F(τ)` is a newform on `Γ₀(m)`,
and that `p` is any prime with `(p, m) = 1`, and `q` is any prime dividing `m` such that
`q^α ∥ m`. Then if `F(τ) = x + ∑_{n=2}^∞ a(n)xⁿ` we have (i) `F | T_p = a(p)·F(τ)`, (ii)
`F | U_q = a(q)·F(τ)`, (iii) `F | W_q = λ(q)·F(τ)`, where `λ(q) = ±1`. Further⁵, if `α ≥ 2`, then
`a(q) = 0`, while if `α = 1` we have `a(q) = −q^{k−1}λ(q)`. In terms of the Fourier
coefficients, (i) and (ii) become (i)' `a(np) − a(n)a(p) + p^{2k−1}a(n/p) = 0` (`n ≥ 1`), (ii)'
`a(nq) − a(n)a(q) = 0` (`n ≥ 1`).*"

Formalized: every clause, for every Atkin–Lehner weight `k ≥ 1` (classical weight `2k`, p. 135;
weight 2 is `k = 1`) and trivial character, with the two quantifiers kept apart: (i) and (i)' for
every prime `p ∤ m`; (ii), (iii), the two "Further" clauses and (ii)' for every prime `q ∣ m`.
Reading steps: (i) **`Γ₀` ↔ `Γ₁`**: a newform on `Γ₀(m)` in A–L's sense (an element of an
eigenbasis of `C⁺(m)` ⊂ `S_{2k}(Γ₀(m))`, p. 145, normalised `a(1) = 1` by (4.1), p. 146) is read
as a Tau Ceti `Newform m (2 * k)` with trivial character `χ = 1`: a cusp form on `Γ₁(m)` that is
invariant under every diamond operator (hence a form on `Γ₀(m)`), lies in the Petersson
complement of the `Γ₁(m)` old space, is a Hecke eigenvector away from `m` and has `a(1) = 1`.
This reading needs no Atkin–Lehner–Li: with `χ = 1`, the Tau Ceti newform `F` is a `Γ₀(m)`
form; A–L's old space `C⁻(m)` (p. 145) lies in the span of the level raises from proper levels;
the library's new space is the Petersson complement of that span, so `F` lies in `C⁺(m)`, since
the two Petersson products differ only by a positive index factor; A–L's Lemma 21 (p. 146) and
the normalisation `a(1) = 1` of (4.1) then make `F` a newform in A–L's sense;
(ii) **operators**: under that
match `T_p` and `U_q` are `heckeTCuspNat` and `heckeUCuspNat`, whose actions on `q`-expansions are
A–L's (3.1), p. 141 (`f | T_p = ∑ {a(np) + p^{2k−1} a(n/p)} xⁿ`, `f | U_q = ∑ a(nq) xⁿ`), through
`heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul` (trivial character) and
`heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul`; (iii) `W_q` is the slash by any
printed matrix `W_{q^α}` (`IsALWMatrix m (q^α)`); A–L's slash is `det^k (cτ+d)^{−2k}` and Mathlib's
weight-`2k` slash is `det^{2k−1} (cτ+d)^{−2k}`, so the printed eigenvalue `λ(q)` is the Mathlib
eigenvalue divided by `(q^α)^{k−1}`; the same `λ` appears in the `α = 1` clause; (iv) `a(n/p) = 0`
when `p ∤ n` (A–L's convention, p. 141: "With `a(α) = 0` when `α` is non-integral"); (v) `α =
v_q(m)`. -/
def ALThm3 : Prop :=
  ∀ (k : ℤ), 1 ≤ k → ∀ (m : ℕ) [NeZero m] (F : Newform m (2 * k)), F.χ = 1 →
    (∀ (p : ℕ) (hp : p.Prime), p.Coprime m →
      heckeTCuspNat (2 * k) p (_hn := ⟨hp.ne_zero⟩) F.toCuspForm =
          (qExpansion 1 F.toCuspForm).coeff p • F.toCuspForm ∧
      ∀ n : ℕ, 1 ≤ n →
        (qExpansion 1 F.toCuspForm).coeff (n * p) -
            (qExpansion 1 F.toCuspForm).coeff n * (qExpansion 1 F.toCuspForm).coeff p +
            (p : ℂ) ^ (2 * k - 1) *
              (if p ∣ n then (qExpansion 1 F.toCuspForm).coeff (n / p) else 0) = 0) ∧
    (∀ (q : ℕ) (hq : q.Prime) (hqm : q ∣ m),
      heckeUCuspNat (2 * k) q hq hqm F.toCuspForm =
          (qExpansion 1 F.toCuspForm).coeff q • F.toCuspForm ∧
      (∃ lam : ℂ, (lam = 1 ∨ lam = -1) ∧
        (∀ γ : GL (Fin 2) ℝ, IsALWMatrix m (q ^ m.factorization q) γ →
          ⇑F.toCuspForm ∣[2 * k] γ =
            ((((q ^ m.factorization q : ℕ) : ℂ) ^ (k - 1)) * lam) • ⇑F.toCuspForm) ∧
        (m.factorization q = 1 →
          (qExpansion 1 F.toCuspForm).coeff q = -((q : ℂ) ^ (k - 1)) * lam)) ∧
      (2 ≤ m.factorization q → (qExpansion 1 F.toCuspForm).coeff q = 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        (qExpansion 1 F.toCuspForm).coeff (n * q) -
            (qExpansion 1 F.toCuspForm).coeff n * (qExpansion 1 F.toCuspForm).coeff q = 0)

open Classical in
/-- **PRINT (R6a)**, Tate, *The arithmetic of elliptic curves*, Invent. Math. 23 (1974),
179–206, §5, Theorem 2 and display (28), p. 187, with the definition of `Tr` on p. 186 (printed
page = PDF page + 177). This is a proposition; nothing here asserts it.

Verbatim printed text, p. 186: "An endomorphism `φ : E → E` induces an endomorphism `φ_l` of
`T_l(E)` which can be represented by a `2 × 2` `l`-adic matrix, once a base for `T_l` is chosen,
and which has a determinant, trace, and characteristic polynomial independent of that choice.
[…] where `f_l(X) = det(X − φ_l)` is the characteristic polynomial of `φ_l`. *Hence
`f_l(X) = X² − (Tr φ)X + (deg φ)` has coefficients in* **Z**, *independent of `l`.*" p. 187: "Let
`k` be a finite field of characteristic `p` with `q = p^a` elements. […] the map
`(x₁, …, x_n) ↦ (x₁^q, …, x_n^q)` induces a rational map `π_{V/k}` of `V` into itself, called the
*Frobenius endomorphism of `V` relative to `k`* […] Let `E` be an elliptic curve over `k`. Then
`π = π_{E/k}` is a purely inseparable isogeny of degree `q` of `E`. **Theorem 2.** *The order of
the group `E(k)` is `|E(k)| = 1 − Tr π + q`. (26) It differs from `1 + q` by at most `2√q`.* […]
where `f_{E/k}(X) = det(1 − πX) = 1 − (Tr π)X + qX² = (1 − πX)(1 − π̄X)`, (28)".

Formalized: both clauses of Theorem 2 and the identity `det(1 − πX) = 1 − (Tr π)X + qX²` of
(28) (a display in the text after the theorem, not part of it). Reading steps: (i) **`π` on
`T_l`**: the endomorphism `π_l` of `T_l(E)` is the action of the arithmetic Frobenius
`σ_q ∈ Gal(k̄/k)`, `σ_q(x) = x^q`, through Tau Ceti's `tateModuleGaloisRepresentation`. This is
definitional: p. 187 (quoted above) defines `π_{E/k}` by the coordinate map `x ↦ x^q`, so `π` and
`σ_q` agree on `E(k̄)`, hence on `T_l(E)`, and the hypothesis `σ x = x ^ Fintype.card k` fixes the
direction (`σ_q`, not its inverse); cf. Tate, Invent. Math. 2 (1966), p. 138;
(ii) `T_l(E) = lim E_{lⁿ}(k_s)` is taken
over `k̄ = AlgebraicClosure k` (`k` finite, so `k_s = k̄`), for `l ≠ char k` (`(l : k) ≠ 0`);
(iii) trace and `det(1 − πX)` are those of the matrix of `π_l` in any `ℤ_l`-basis (as printed,
independent of the basis), `det(1 − πX)` being Mathlib's `Matrix.charpolyRev`; (iv) (26) is read
in `ℤ_l`; the bound as `||E(k)| − (1 + q)| ≤ 2√q` in `ℝ`; (v) `E(k)` is Mathlib's
`E.toAffine.Point` (with the point at infinity). -/
def TateThm2 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (E : WeierstrassCurve k) [E.IsElliptic]
    (l : ℕ) [Fact l.Prime], (l : k) ≠ 0 →
    ∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
      (∀ x : AlgebraicClosure k, σ x = x ^ Fintype.card k) →
    ∀ b : Module.Basis (Fin 2) ℤ_[l]
        (TauCeti.TateModule l (E⁄(AlgebraicClosure k)).toAffine.Point),
      ((Nat.card E.toAffine.Point : ℤ_[l]) =
          1 - (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation l σ)).trace +
            (Fintype.card k : ℤ_[l])) ∧
      |(Nat.card E.toAffine.Point : ℝ) - (1 + Fintype.card k)| ≤
          2 * Real.sqrt (Fintype.card k) ∧
      (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation l σ)).charpolyRev =
        1 - C (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation l σ)).trace * X +
          C (Fintype.card k : ℤ_[l]) * X ^ 2

open Classical in
/-- **PRINT (R6b)**, Tate, Invent. Math. 23 (1974), §6, Theorem 4, p. 190, with the setting of
§6, pp. 188–189 (page images read). This is a proposition; nothing here asserts it.

Verbatim printed text. p. 188: "Suppose now that `K` is a field complete with respect to a
discrete valuation, `v`. Let `R` denote the ring of integers in `K`, `ρ` a prime element in `R`,
and `k = R/ρR` the residue field. […] Let `E` be an elliptic curve over `K`. There exist
Weierstrass Eqs. (1) for `E` with coefficients `a_i ∈ R`. Among all such, choose one for which
`v(Δ)` is minimal. We call such an equation a *minimal Weierstrass equation* for `E`." p. 189:
"We say `E` has *good*, or *stable*, *reduction at `v`*, if `Ẽ` is an elliptic curve, i.e., if
`Δ̃ ≠ 0`, i.e., if `v(Δ) = 0`. […] Let `K_unr` and `K_s` denote the maximal unramified extension
of `K` and the separable closure of `K`, respectively. […] where `G_v = Gal(K_s/K)` is the Galois
group of `K_s` over `K` and `I_v = Gal(K_s/K_unr)` its inertia subgroup. If `G_v` acts on a set
`T` we say `T` is *unramified at `v`* if `I_v` acts trivially on it." p. 190: "**Theorem 4.**
*The following conditions are equivalent (a) `E` has good reduction at `v`, (b) `E_m(K_s)`
unramified at `v` for all `m` not divisible by `char(k)`, (c) `T_l(E)` is unramified at `v` for
some prime `l ≠ char(k)`. When these conditions hold, the reduction homomorphism induces an
isomorphism `E_m(K_unr) ≃ Ẽ_m(k_s)` for all `m` not divisible by `char(k)`.* For the proof, see
[45] and [56]."

Formalized: every clause ((a) ⇔ (b), (a) ⇔ (c), and the reduction isomorphism under (a)).
Reading steps: (i) "complete with respect to a discrete valuation" is a complete discrete
valuation ring `R` (`IsAdicComplete` for its maximal ideal) with fraction field `K`; (ii) `E` is
given by a minimal equation (`IsMinimal R E`), and "good reduction" is Mathlib's
`HasGoodReduction R E` (`v(Δ) = 0`); (iii) `G_v` is read as `Aut(K̄/K)` with `K̄ =
AlgebraicClosure K` (restriction to `K_s` is an isomorphism), the extension of `v` to `K̄` as a
valuation subring `A` of `K̄` with `A ∩ K = R` (unique, `R` being complete), and `I_v` as
Mathlib's `A.inertiaSubgroup K`; (iv) `E_m(K_s)` is `E(K̄)[m]` (for `char(k) ∤ m` its points are
separable) with `torsionGaloisAction`, and `T_l(E)` is Tau Ceti's Tate module over `K̄` with
`tateModuleGaloisRepresentation`; "unramified" is "`I_v` acts trivially"; (v) `E_m(K_unr)` is the
set of `m`-torsion points of `E(K̄)` fixed by `I_v` (`K_unr = K_s^{I_v}`), `Ẽ_m(k_s)` the
`m`-torsion of the reduced curve over the residue field of `A` (an algebraic closure of `k`; its
`m`-torsion is separable), "the reduction homomorphism" is Tau Ceti's `reductionHom` for the
valuation of `A`, and "induces an isomorphism" is bijectivity between these sets (it is a group
homomorphism); the instance binders `IsIntegral`, `IsElliptic` of the integral model are
consequences of (ii) and good reduction; (vi) "`m` not divisible by `char(k)`" is
`¬ ringChar k ∣ m` (this excludes `m = 0`); "`l ≠ char(k)`" is `l ≠ ringChar k`. Galois
equivariance of the isomorphism is not printed and not stated. -/
def TateThm4 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
    IsAdicComplete (IsLocalRing.maximalIdeal R) R →
  ∀ (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (E : WeierstrassCurve K) [E.IsElliptic] [E.IsMinimal R]
    (A : ValuationSubring (AlgebraicClosure K)),
    (∀ x : K, algebraMap K (AlgebraicClosure K) x ∈ A ↔ x ∈ (algebraMap R K).range) →
    (E.HasGoodReduction R ↔
      ∀ m : ℕ, ¬ ringChar (IsLocalRing.ResidueField R) ∣ m → ∀ σ ∈ A.inertiaSubgroup K,
        E.torsionGaloisAction (K := AlgebraicClosure K) (m : ℤ)
          ((σ : A.decompositionSubgroup K) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = 1) ∧
    (E.HasGoodReduction R ↔
      ∃ (l : ℕ) (_ : Fact l.Prime), l ≠ ringChar (IsLocalRing.ResidueField R) ∧
        ∀ σ ∈ A.inertiaSubgroup K,
          E.tateModuleGaloisRepresentation (K := AlgebraicClosure K) l
            ((σ : A.decompositionSubgroup K) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) =
            1) ∧
    (E.HasGoodReduction R →
      ∀ [WeierstrassCurve.IsIntegral A.valuation.valuationSubring (E⁄(AlgebraicClosure K))]
        [(WeierstrassCurve.integralModel A.valuation.valuationSubring
          (E⁄(AlgebraicClosure K))).IsElliptic],
      ∀ m : ℕ, ¬ ringChar (IsLocalRing.ResidueField R) ∣ m →
        Set.BijOn (WeierstrassCurve.Affine.Point.reductionHom A.valuation)
          {P : (E⁄(AlgebraicClosure K)).toAffine.Point | m • P = 0 ∧
            ∀ σ ∈ A.inertiaSubgroup K,
              WeierstrassCurve.Affine.Point.map
                ((σ : A.decompositionSubgroup K) :
                  AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toAlgHom P = P}
          {Q | m • Q = 0})

open Classical in
/-- **PRINT (R6S′)**, Serre, *Propriétés galoisiennes des points d'ordre fini des courbes
elliptiques*, Invent. Math. 15 (1972), 259–331, §4.1, Remarques 2), p. 294, with the notation of
§4.1, p. 293, the definition of `P_{v,ρ_l}` in §3.6, pp. 290–291, and the restatement over `ℚ` in
§5.1, p. 303 (printed page = PDF page + 257; page images read). Together with R6a, R6S′ replaces
R6b (`TateThm4`) as the trace dictionary at good primes: R6S′ gives the characteristic
polynomial of Frobenius, R6a (`TateThm2`) the point count. This is a proposition; nothing here
asserts it.

Verbatim printed text. §4.1, p. 293: "Dans ce §, `K` est un corps de nombres algébriques, et `E`
une courbe elliptique sur `K`, munie d'un point rationnel, pris comme origine; […] Pour tout ce
qui est relatif à `K` (resp. à `E`), on conserve les notations du § 3 (resp. celles de
l'*Introduction*). En particulier, si `n` est un entier `≥ 1`, `E_n` désigne le noyau de la
multiplication par `n` dans `E(K̄)`, et on note `φ_n : G → Aut(E_n)` l'homomorphisme qui donne
l'action de `G = Gal(K̄/K)` sur `E_n`. […] `T_l = lim.← E_{l^n}` et
`V_l = T_l[1/l] = T_l ⊗_{Z_l} Q_l` […] Les `φ_{l^n}` définissent un homomorphisme continu
`ρ_l : G → GL(T_l) ⊂ GL(V_l)`." §4.1, Remarques 2), p. 294: "On sait (MG, p. I−11, IV−5) que les
représentations `l`-adiques `ρ_l` sont *rationnelles* et forment un système *strictement
compatible*; l'ensemble exceptionnel correspondant est l'ensemble `S_E` des places de `K` où `E`
a *mauvaise réduction* (cf. [30], ainsi que MG, p. IV−5). Plus précisément, si `v ∈ Σ − S_E`, et
si `l ≠ p_v`, la représentation `ρ_l` est non ramifiée en `v`, et le polynôme `P_{v,ρ_l}(T)`
correspondant est donné par `P_{v,ρ_l}(T) = 1 − Tr(F_v) T + Nv T²`; dans cette formule, `F_v`
désigne *l'endomorphisme de Frobenius* de la courbe elliptique `Ẽ_v` déduite de `E` par
réduction en `v`, et `Tr(F_v)` est la *trace* de `F_v`. Le nombre de points de `Ẽ_v` sur le corps
fini `k_v` est lié à `Tr(F_v)` par la formule: `Card Ẽ_v(k_v) = 1 + Nv − Tr(F_v)`." §3.6,
pp. 290–291: "On peut alors parler de *l'élément de Frobenius* `F_{w,ρ_l}` de `Im(ρ_l)` attaché
à un prolongement `w` de `v` à `K̄` (MG, p. I−7). Sa classe de conjugaison ne dépend que de `v`;
en particulier, si `t` est une indéterminée, le polynôme `P_{v,ρ_l}(t) = det(1 − t F_{w,ρ_l})` ne
dépend que de `v` et `l`." §5.1, p. 303 (over `ℚ`): "Si `p ∉ S_E`, on note `Ẽ(p)` la réduction de
`E (mod. p)`, et `t_p` la trace de son endomorphisme de Frobenius. On a `t_p = 1 + p − A_p`, où
`A_p` est le nombre de points de `Ẽ(p)` sur `𝔽_p`."

Formalized, at `K = ℚ`: for `E/ℚ` with integral coefficients `a₁, …, a₆` (`E.aᵢ = aᵢ`), a
minimal equation at every prime, a prime `p` of good reduction, `Ẽ_p = ⟨a₁, …, a₆⟩` over `ZMod p`
(elliptic, an instance binder) and a prime `ℓ ≠ p`: (i) `ρ_ℓ` is unramified at `p`: for every
place `v` of `ℚ̄` above `p`, Mathlib's inertia subgroup at `v` acts trivially on Tau Ceti's
`T_ℓ`; (ii) for every such `v`, every arithmetic Frobenius `σ` at `v`, every Frobenius
automorphism `σ_p` of `𝔽̄_p` (`σ_p x = x^p`) and all `ℤ_ℓ`-bases `b` of `T_ℓ(E)` and `b′` of
`T_ℓ(Ẽ_p)`: `det(1 − T·ρ_ℓ(σ))` in `b` (Mathlib's `charpolyRev`) equals
`1 − Tr(σ_p | T_ℓ(Ẽ_p))·T + p·T²` with the trace taken in `b′`, which is the printed
`P_{v,ρ_l}(T) = 1 − Tr(F_v) T + Nv T²`.

Not stated: the point count `Card Ẽ_v(k_v) = 1 + Nv − Tr(F_v)` (p. 294; `t_p = 1 + p − A_p`,
p. 303), stated in `TateThm2` instead; rationality; strict compatibility; `S_E` being exactly the
exceptional set.

Reading steps: (a) `K = ℚ`, `Σ` its finite places, `S_E` the primes of bad reduction, `p_v = p`,
`Nv = p`, `k_v = 𝔽_p`; the given equation is integral and minimal at every prime, as Serre's
standard model over `ℚ` (p. 303: "l'équation (∗) est choisie de manière à donner un *modèle
standard* de `E`, au sens de Néron [16]. En particulier, les coefficients `a₁, …, c₆` sont
*entiers*."); `v ∉ S_E` is good reduction of the given minimal equation at `p` (Mathlib's
`HasGoodReduction` over `ℤ_[p]` after base change to `ℚ_[p]`); (b) **Frobenius
convention**: `F_{w,ρ_l}` (§3.6) is read as the arithmetic Frobenius (`PkgI4.IsArithFrob`)
acting on the homological `T_l`. The sign is fixed by Serre's printed pages: p. 300 (§4.4,
heading on p. 299), "le composé
des applications `ρ_l : G → GL(T_l)` et `det : GL(T_l) → Z_l^*` est le caractère `l`-adique
`χ_l : G → Z_l^*` qui donne l'action de `G` sur les racines `l^n`-ièmes de l'unité (MG, p. I−3 et
I−4)"; p. 263 (§1.3), `μ_d` "s'identifie (par réduction modulo l'idéal maximal) au groupe des
racines `d`-ièmes de l'unité dans `k_s`"; p. 291, `P_{v,ρ_l}(t) = det(1 − t F_{w,ρ_l})`; p. 293,
`T_l = lim.← E_{l^n}` (homological); p. 294, the coefficient `Nv` of `T²`. Together they give
`det F_{w,ρ_l} = det ρ_l(σ_w) = χ_l(σ_w) = Nv` for `σ_w` a Frobenius element at `w` with
`F_{w,ρ_l} = ρ_l(σ_w)`, true for the arithmetic Frobenius (acting on roots of unity as
`ζ ↦ ζ^{Nv}`) and false for the geometric one (`Nv⁻¹`). The literal definition of
`F_{w,ρ_l}` is MG, p. I−7, not read here, and neither is the cited Serre–Tate material;
(c) **`Tr(F_v)`**, in three steps. D1: p. 294's `F_v`, the Frobenius endomorphism of `Ẽ_v`, is
Tate's `π_{Ẽ_v/k_v}`, the Frobenius endomorphism relative to `k_v`, `q = Nv = p` (Tate 1974, p.
187); Serre keeps it apart from the Frobenius element `π_w` of `φ_l(G)` (p. 296: "Rappelons que
`F_v` désigne l'endomorphisme de Frobenius de `Ẽ_v` sur le corps fini `k_v`"). D2: Serre's "trace de
`F_v`" is the trace of `φ_l` on `T_l(Ẽ_v)` for `φ = F_v` (Tate 1974, p. 186, the definition of `Tr`
via `φ_l`, as in `TateThm2`). D3: `π_l` acts on `T_l(Ẽ_v)` as the arithmetic Frobenius automorphism
`σ_q`, here `σ_p` (Tate 1966, p. 138), as in `TateThm2` reading step (i), through Tau Ceti's
`tateModuleGaloisRepresentation` over `AlgebraicClosure (ZMod p)`; (d) `Ẽ_v` is `⟨a₁, …, a₆⟩` over
`ZMod p`, the reduction of an integral equation with `Δ` a unit (p. 273: "Si `ã_i` désigne l'image
de `a_i` dans `k`, l'équation […] définit une courbe elliptique `Ẽ` sur `k`, appelée la *réduction
de `E`* mod. `𝔪`"); as the equation is minimal at `p`, its reduction is isomorphic to Serre's model
`Ẽ(p)` of §5.1 (the reduction of a minimal equation does not depend on the choice of minimal
equation, up to isomorphism: Tate 1974, p. 188); its ellipticity is an instance binder, which
follows from good reduction; (e) "non ramifiée en `v`" is triviality of every inertia subgroup at a
place above `p` on `T_ℓ` (as in `TateThm4` (c)); (f) `P_{v,ρ_l}(T) = det(1 − T·F_{w,ρ_l})` is
`charpolyRev` of the matrix in any `ℤ_ℓ`-basis (independent of the basis and of the place `w` above
`v`). -/
def Serre1972Sec41Rem2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (a₁ a₂ a₃ a₄ a₆ : ℤ),
    E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆ →
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    ∀ (p : ℕ) [Fact p.Prime], (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] →
    ∀ [(⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)).IsElliptic],
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
      (∀ v : ValuationSubring Qbar, LiesOver v p → ∀ σ ∈ v.inertiaSubgroup ℚ,
        E.tateModuleGaloisRepresentation (K := Qbar) ℓ
          ((σ : v.decompositionSubgroup ℚ) : Qbar ≃ₐ[ℚ] Qbar) = 1) ∧
      ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
        ∀ σp : AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p),
          (∀ x : AlgebraicClosure (ZMod p), σp x = x ^ p) →
        ∀ (b : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E⁄Qbar).toAffine.Point))
          (b' : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ
            ((⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p))⁄(AlgebraicClosure (ZMod p))
              ).toAffine.Point)),
          (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
            1 - C (LinearMap.toMatrix b' b'
              ((⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)).tateModuleGaloisRepresentation
                ℓ σp)).trace * X + C (p : ℤ_[ℓ]) * X ^ 2

end ZInQ.Manuscript.PoleS12.HRankTwist.Local

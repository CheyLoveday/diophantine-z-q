import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Fibre

/-!
# Printed leaves for the integral rows and the Hecke packets (Proposition F.2, p. 112)

Manuscript, Proposition F.2 (proof, p. 112): "Here the specialization is legitimate because
`ℓ₀ ∤ N`: the modular curve has good reduction and the map to the good-reduction elliptic curve
extends over the local base. The good Hecke correspondences also extend." and (pp. 112–113)
"Frobenius acts on the supersingular set as the right division-uniformizer operation." The
geometric and adelic descriptions are cited there to Jetchev–Kane, §§1.1–1.2 and 2.5.

The manuscript gives no proof or citation for the first three assertions. This file states, at a
detector `ℓ` and over the repository's integral model `Pinned.Y0Level` of `Y₀(N)` over `ℤ_(ℓ)`,
the facts used, each with its printed source. Status words: READ means the locator and the quoted
text were checked in the cited copy; UNREAD means the source was not read here (the locator is the
one given by the citing source, and the statement is recorded in the form the manuscript uses).

* Good reduction (`PrintedGoodReduction`): the integral model is smooth over `ℤ_(ℓ)`. Printed:
  Deligne–Rapoport, *Les schémas de modules de courbes elliptiques*, LNM 349 (1973), 143–316
  (UNREAD); Katz–Mazur, *Arithmetic moduli of elliptic curves*, Ann. of Math. Studies 108 (1985)
  (UNREAD). The citing text, Cornut–Jetchev, *Liftings of reduction maps for quaternion algebras*,
  arXiv:1012.0725v1, §4.7, item 1 (READ): "Let X/Spec Z[1/N] be the smooth and proper
  compactification of Y constructed by Deligne–Rapoport [DR73] when N is prime and by Katz–Mazur
  [KM85] in general." For the pinned model at `ℓ ∤ N φ(N)`, `ℓ ≥ 5` this is a theorem of the
  repository (`Pinned.Y0Level_smooth`), recorded below as `printedGoodReduction_holds`.
* Extension of the map (`PrintedNeronExtension`): the good Weierstrass cubic over `ℤ_(ℓ)` is the
  Néron model of its generic fibre, so every map from a smooth `ℤ_(ℓ)`-scheme to the generic fibre
  extends. Printed: Bosch–Lütkebohmert–Raynaud, *Néron Models*, Ergeb. Math. Grenzgeb. (3) 21, Springer
  (1990): the Néron mapping property, and that an abelian scheme over a discrete valuation ring is
  the Néron model of its generic fibre (UNREAD; section and proposition numbers not checked). For the cubic of
  an integral equation with discriminant prime to `ℓ ≥ 5` this is a theorem of the repository
  (`ModelTarget.weierstrassModel_isNeron`), recorded as `printedNeronExtension_holds`.
* The supersingular locus and the extended Hecke correspondences, the comparison with double cosets
  (Ribet), and Frobenius as the division uniformizer (Gross): the per-stage structure
  `StageRowLeaves` below, one field per printed statement.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open FreeAbelianGroup (of)

namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open ZInQ.Manuscript.RC.GoodReduction (generic)
open ZInQ.Manuscript.RC.PMWire
open ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.PMAdelic

variable {ell N : ℕ} [Fact ell.Prime] [NeZero N]

/-! ## Good reduction and the extension of the map -/

/-- **Good reduction of the modular curve at `ℓ`** (printed statement; Deligne–Rapoport 1973 and
Katz–Mazur 1985, UNREAD, as cited by Cornut–Jetchev arXiv:1012.0725v1 §4.7 item 1, READ), in the
form used: the repository's integral model of `Y₀(N)` over `ℤ_(ℓ)` is smooth. -/
def PrintedGoodReduction (h₅ : 5 ≤ ell) (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N) : Prop :=
  Smooth (Pinned.Y0Level h₅ htame h₂).hom

/-- For the pinned model the printed statement is a theorem of the repository (PROVED). -/
theorem printedGoodReduction_holds (h₅ : 5 ≤ ell) (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N) :
    PrintedGoodReduction h₅ htame h₂ :=
  Pinned.Y0Level_smooth h₅ htame h₂

/-- **The map extends over the local base** (printed statement; Bosch–Lütkebohmert–Raynaud 1990,
UNREAD, locator not checked), in the form used: the good cubic of an integral equation `W₀` over `ℤ_(ℓ)`
is the Néron model of its generic fibre (Néron mapping property for smooth `ℤ_(ℓ)`-schemes). -/
def PrintedNeronExtension (W₀ : WeierstrassCurve ℤ) : Prop :=
  CToPrinted.IsNeronModelOver (LocalIntegers ell) ℚ (ModelTarget.detE ell W₀)

/-- For a discriminant prime to `ℓ ≥ 5` the printed statement is a theorem of the repository
(PROVED). -/
theorem printedNeronExtension_holds (h₅ : 5 ≤ ell) (W₀ : WeierstrassCurve ℤ)
    (hΔ : ¬ (ell : ℤ) ∣ W₀.Δ) :
    letI := ModelTarget.weierstrassModelGrp ell h₅ W₀ hΔ
    PrintedNeronExtension (ell := ell) W₀ :=
  ModelTarget.weierstrassModel_isNeron ell h₅ W₀ hΔ

/-! ## The supersingular locus, the Hecke packets, Ribet and Gross -/

/-- **The printed leaves at one detector** (LEAVES). Each field is one printed statement, in the
form used by the manuscript on the special fibre of the pinned model:

* `ss`, the supersingular points of the special fibre, as quadratic `K`-points. Good reduction
  (Deligne–Rapoport 1973, Katz–Mazur 1985, UNREAD) places the supersingular coarse moduli points of
  `X₀(N)` over `𝔽̄_ℓ` on the special fibre of the smooth model; the manuscript (p. 112) shows they are
  defined over `𝔽_{ℓ²}` ("One may choose each underlying supersingular curve over `𝔽_{ℓ₀²}` with scalar
  Frobenius; its cyclic subgroups of order `N` are then stable. Thus all the corresponding coarse
  moduli points are defined over that field.").
* `hecke`, the extended good Hecke correspondences: at every good prime `q ∤ N ℓ` and every
  supersingular `x`, a packet on the model whose generic chart is the Hecke correspondence `T_q`
  and whose special fibre at `x` lists the `q + 1` neighbours. Printed: the moduli description of
  `T_q` by `X₀(Nq)` and its two degeneracy maps, smooth over `ℤ[1/Nq]` (Deligne–Rapoport 1973;
  Katz–Mazur 1985; Shimura, *Introduction to the arithmetic theory of automorphic functions*, 1971,
  Ch. 7; all UNREAD; section numbers not checked).
* `classes`, `heckeCompat`, `atkinCompat`: the comparison of the supersingular points with the double
  cosets of the Eichler order of level `N` in the quaternion algebra ramified at `ℓ` and `∞`,
  compatibly with the good Hecke and the Atkin–Lehner operators. Printed: Ribet, *On modular
  representations of Gal(Q̄/Q) arising from modular forms*, Invent. Math. 100 (1990), 431–476,
  Prop. 3.3 (UNREAD). Citing text, Jetchev–Kane, *Equidistribution of Heegner points and ternary
  quadratic forms*, arXiv:0908.3905v1, §2.5 (READ): "The set `X₀(N)^{SS}_{/𝔽_{ℓ²}}` is in bijection
  with the double quotient `G′(ℚ)\G′(𝔸_f)/R̂′^×` where `R′` is an Eichler order of level `N` for
  `B_{ℓ,∞}` … We briefly summarize the bijection and refer the reader to [Rib90, Prop. 3.3] for the
  details." The preprint gives only the bijection; the Hecke and Atkin–Lehner compatibilities are
  attributed here to Ribet 1990 §3 (UNREAD).
* `frobeniusCompat`: the arithmetic Frobenius acts on the supersingular points as the right
  division-algebra uniformizer (manuscript pp. 112–113, uncited there). Printed: Gross, *Heights and
  the special values of L-series*, CMS Conf. Proc. 7 (1987), 115–187 (UNREAD; proposition not
  checked); Ribet 1990 §3 (UNREAD). The local input is printed in Cornut–Jetchev arXiv:1012.0725v1
  §4.8 (READ): for supersingular `E_s`, `(T_ℓ(E_s), F, V) ≃ (W², π_ℓ σ, π_ℓ^{-1} σ)` with
  `π_ℓ = [[0, 1], [ℓ, 0]]`, and `B^× ≃ R^× × π_ℓ^ℤ`. -/
structure StageRowLeaves (h₅ : 5 ≤ ell) (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N)
    (K : Type) [Field K] [Algebra (ZMod ell) K]
    (h4 : ell % 4 = 3) (hN : 0 < N) (hcop : N.Coprime ell) where
  /-- The supersingular points of the special fibre (Deligne–Rapoport, Katz–Mazur; manuscript
  p. 112). -/
  ss : Set (QuadPoint h₅ htame h₂ K)
  /-- The extended good Hecke correspondences (Deligne–Rapoport, Katz–Mazur, Shimura Ch. 7). -/
  hecke : HeckeExtension h₅ htame h₂ K ss
  /-- Ribet 1990, Prop. 3.3: supersingular points and double cosets. -/
  classes : DoubleCosets (levelOrder ell h4 N hN) ≃ ss
  /-- Ribet 1990, §3: the good Hecke operators correspond. -/
  heckeCompat : ∀ p (hp : p.Prime) (hgood : ¬ p ∣ N * ell) z,
    (modelFibre hecke).T p (classes z).val =
      ((Adelic.hecke ⟨p, hp⟩ (levelOrder_isEichler ell h4 N hN hcop) hgood z).map
        (fun w => of (classes w).val)).sum
  /-- Ribet 1990, §3: the Atkin–Lehner operators correspond. -/
  atkinCompat : ∀ p (hp : p.Prime) (he : 0 < N.factorization p) z,
    modelW h₅ htame h₂ K p (classes z).val =
      (classes (atkinOnDoubleCosets ell h4 N hN hcop p hp he z)).val
  /-- Gross 1987; Cornut–Jetchev §4.8: Frobenius is the right division uniformizer. -/
  frobeniusCompat : ∀ z, modelFrob h₅ htame h₂ K (classes z).val =
    (classes (uniformizerOnDoubleCosets ell h4 N hN z)).val

namespace StageRowLeaves

variable {h₅ : 5 ≤ ell} {htame : ¬ ell ∣ N * N.totient} {h₂ : 2 ≤ N}
  {K : Type} [Field K] [Algebra (ZMod ell) K] {h4 : ell % 4 = 3} {hN : 0 < N} {hcop : N.Coprime ell}

/-- **The Jetchev–Kane class-set comparison on the coarse special fibre of the pinned model, from
Ribet** (definition). -/
def jetchevKane (Λ : StageRowLeaves h₅ htame h₂ K h4 hN hcop) :
    JetchevKane ell h4 N hN hcop (modelFibre Λ.hecke) where
  classes := Λ.classes

/-- **The operator comparison over `Λ.jetchevKane`, from Ribet and Gross** (PROVED: it is the
three compatibility fields `heckeCompat`, `atkinCompat`, `frobeniusCompat`). -/
theorem operatorComparison (Λ : StageRowLeaves h₅ htame h₂ K h4 hN hcop) :
    OperatorComparison ell h4 N hN hcop (modelFibre Λ.hecke) Λ.jetchevKane where
  hecke := Λ.heckeCompat
  atkin := Λ.atkinCompat
  frobenius := Λ.frobeniusCompat

end StageRowLeaves

end ZInQ.Manuscript.RC.Ms2ThetaRows

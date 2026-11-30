# HRankTwist: the printed rows behind the rank-one point, and unramified characters

This directory states, as Lean propositions, the printed theorems from which the chain obtains a
point of infinite order on each curve `E_ℓ` of analytic rank one, and proves a few results around
them. Nothing here asserts a row. At ef9db7fa5, seven of these rows are arguments of
`ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`), outside the H bundles:
`bcdtThmAPrinted`, `gzThm73NonTorsionAtLevel`, `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`,
`alThm3` and `tate1974Thm2`. An eighth, `Local.Serre1972Sec41Rem2`, is proved from
`Local.TateThm2` by `ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2`
(`ZInQKernel/Contrib/OneProof/SerreTate/TraceOfTate.lean`). `frozenTarget` passes the eight, with
its hypotheses `hRC` and `hCT` and with `r.carayolThmAFrob`, to
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV`
(`ZInQKernel/Contrib/OneProof/CasselsIV/RowsFold.lean`), which proves
`ZInQ.Manuscript.PoleCompleteness` from those eleven inputs. Here `r` is the research bundle
`HDec.HSyn.OpenResearchLeaves89` (`ZInQKernel/OneProof/H/TailZ118.lean`); its field
`carayolThmAFrob` was added by `ZInQKernel/OneProof/H/TailZ83.lean`, and no generation up to
`TailZ118`, the generation `Main.lean` imports at ef9db7fa5, removes it. The eight rows replaced
the root argument `hRank` (Silverman's rank-one forward implication) in 8fa746089, and ed275e0e6
proved `Serre1972Sec41Rem2` from `TateThm2`. None of the rows is a field of a
`ZInQKernel/OneProof/H/TailZ<N>.lean` bundle. `docs/one-proof/OPEN.md` lists the seven at
ef9db7fa5.

Namespaces: `ZInQ.Manuscript.PoleS12.HRankTwist` (file `Prints.lean`) with the sub-namespaces
`BCDT`, `Local`, `UnramSign`, `UnramChar`, `UnramCharLim`, `LocalChi`, `LocalChiFinite` and
`LocalChiGeneral`; `BCDTCuspBound.lean` is in `ZInQ.BCDTCuspBound`. The directory has no umbrella
module, its sources contain no `sorry`, and they declare no `axiom`.

## The rows (propositions, asserted by nothing here)

Each docstring quotes the print with its locator and lists the reading steps a reader has to
accept. The last column gives the name of the `frozenTarget` hypothesis at ef9db7fa5.

| Lean name | Print | Statement in words | Argument of `frozenTarget` |
|---|---|---|---|
| `BCDT.BCDTThmAPrinted` | Breuil–Conrad–Diamond–Taylor, J. Amer. Math. Soc. 14 (2001), Theorem A with condition (2) | every elliptic `E/ℚ` satisfies `Condition2At E N` (`L(E, s) = L(f, s)` on a right half-plane for an `IsBCDTEigenform` `f` of weight 2 on `Γ₁(N)`) at some positive level `N` | `bcdtThmAPrinted` |
| `GZThm73NonTorsionAtLevel` | Gross–Zagier, Invent. Math. 84 (1986), (7.3) clause 1), as proved in Ch. V §2 | for an elliptic `E/ℚ`, a newform `f` of weight 2, any level `N` and `χ = 1` with `a_n(f) = a_n(E)`, and an entire `F` equal to `L(E, s)` on `Re s > 3/2` with `F 1 = 0` and `F′(1) ≠ 0`, `E` has a point of infinite order | `gzThm73NonTorsionAtLevel` |
| `GZThm73NonTorsionAtConductor cond` | the same clause, level equal to the conductor | as above with `N = cond E`, for a function `cond` supplied by the caller | none |
| `ALThm6Converse` | Atkin–Lehner, Math. Ann. 185 (1970), Thm 6, converse sentence | for an odd prime `q` with `q² ∥ m` and a newform `g` of weight `2k` (`k ≥ 1`), `χ = 1` and level `m/q²` or `m/q`: `g ∣ R_q` (coefficients `(n/q) a_n(g)`) is a newform of level `m` with `χ = 1`, with the eigenvalue clauses C2–C6 | none |
| `ALThm4` | Atkin–Lehner, Thm 4 | two newforms of trivial character and equal weight `2k` (`k ≥ 1`) have distinct `T_p`-eigenvalues at infinitely many primes `p ∤ m₁m₂`, or have equal level and are equal | none |
| `Local.DDTProp212a` | Darmon–Diamond–Taylor (2007 revision), Prop. 2.12 (a) | at multiplicative reduction, `ρ_{E,ℓ}∣G_p ∼ (ε_ℓ ∗; 0 1) ⊗ δ`, and `m_p(ρ_{E,ℓ}) = 1` for `ℓ ≠ p` | `ddtProp212a` |
| `Local.Serre1972Sec56a` | Serre, Invent. Math. 15 (1972), §5.6 a) | for an equation with integral coefficients, minimal at every prime, not semi-stable at `p`, `j` integral at `p`: a proper normal subgroup `N` of finite index in `I_p` acts trivially on every `E_n` with `p ∤ n`, and `I_p/N` acts faithfully on `E_n` for `n ≥ 3`, `p ∤ n` | `serre1972Sec56a` |
| `Local.Serre1972Sec56a3` | Serre (1972), §5.6 a₃) | at `p = 2`, moreover `I_2/N` embeds in `SL₂(𝔽₃)` and has order 2, 3, 4, 6, 8 or 24 | none |
| `Local.DDTThm31ae` | Darmon–Diamond–Taylor, Thm 3.1 (a), (e) | for a weight-2 newform there is a continuous `ρ : G_ℚ → GL₂(ℚ̄_ℓ)` with entries in `K′`, satisfying (a) at `p ∤ Nℓ` and (e) at `p ∥ N`, `p ≠ ℓ` (existence of the unramified `χ` with `χ(Frob_p) = a_p`, and both local forms) | `ddtThm31ae` |
| `Local.ALThm3` | Atkin–Lehner, Thm 3 | the `T_p`, `U_q` and `W_q` eigenvalues of a newform of trivial character, `a(q)` for `q² ∣ m` and for `q ∥ m`, and the coefficient recursions | `alThm3` |
| `Local.TateThm2` | Tate, Invent. Math. 23 (1974), Thm 2 and (28) | over a finite field, for `l` prime to the characteristic, `∣E(k)∣ = 1 − Tr π + q` in `ℤ_l`, the bound `∣∣E(k)∣ − (1 + q)∣ ≤ 2√q`, and `det(1 − πX) = 1 − (Tr π)X + qX²` | `tate1974Thm2` |
| `Local.TateThm4` | Tate (1974), Thm 4 | over a complete discrete valuation ring, for a minimal equation: good reduction iff `E_m` unramified for all `m` prime to the residue characteristic iff some `T_l` unramified, and the reduction isomorphism on torsion | none |
| `Local.Serre1972Sec41Rem2` | Serre (1972), §4.1, Remarques 2) | for an equation with integral coefficients, minimal at every prime, at a good prime `p` and `ℓ ≠ p`, `ρ_ℓ` is unramified at `p` and `det(1 − T ρ_ℓ(σ))` at an arithmetic Frobenius `σ` is `1 − Tr(σ_p ∣ T_ℓ(Ẽ_p)) T + p T²` | proved from `TateThm2` |

Added definitions: `IsALWMatrix` (the Atkin–Lehner matrices `W_Q`, which the library lacks),
`Local.IsLocalArithFrob`, `Local.epsLocal` (the `ℓ`-adic cyclotomic character of `G_{ℚ_p}`) and
`Local.IsTateMatrixRep` (a matrix form of `ρ_{E,ℓ}∣G_p`). `BCDTPrint.lean` copies the four
declarations of the original statement `ZInQKernel/Contrib/RC53Assist/BCDTPrint/Statement.lean`
with byte-identical bodies, in a module that imports only Mathlib and Tau Ceti.

## Main results

* `gzThm73NonTorsionAtConductor_of_atLevel`: `GZThm73NonTorsionAtLevel` implies
  `GZThm73NonTorsionAtConductor cond` for every `cond`.
* `ZInQ.BCDTCuspBound.isZeroAt_of_bounded`: for `0 < k`, if `‖f z‖² (Im z)^k ≤ C` on `ℍ`, then `f`
  is zero at every `c : OnePoint ℝ` in weight `k`. `ZInQ.BCDTCuspBound.cuspForm_of_printed`: a
  holomorphic `f`, invariant in weight `k > 0` under a subgroup `Γ` of `GL(2, ℝ)` and satisfying
  that bound, is the underlying function of some `F : CuspForm Γ k`. So a cusp form of weight
  `k > 0` in the sense printed in BCDT (p. 1) is one in Mathlib's sense.
* Unramified characters of `G = Gal(ℚ̄_p/ℚ_p)` (`PadicAlgCl p`, Krull topology). Call `σ`
  residually trivial if `‖σ x − x‖ < 1` for `‖x‖ ≤ 1`, and a residual Frobenius if
  `‖σ x − x^p‖ < 1` for `‖x‖ ≤ 1`. Each result gives a continuous homomorphism `χ`, `1` at every
  residually trivial `σ` and `u` at every residual Frobenius:
  * `UnramSign.exists_unramifiedChar_of_eq_one_or_eq_neg_one`: `u = ±1` in a ring with a
    topology for which multiplication is continuous (`χ` fixes or moves a root of a quadratic
    irreducible mod `p`);
  * `UnramChar.exists_unramifiedChar_of_pow_eq_one`: `u ∈ Mˣ` with `u^m = 1`, `m > 0`, for a
    monoid `M` with a topology for which multiplication is continuous (`χ(σ) = u^{expo σ}`,
    with `UnramChar.expo` read off the residue action `UnramChar.resAction`);
  * `UnramCharLim.exists_unramifiedChar_of_norm_eq_one`: `u ∈ ℚ̄_ℓ` with `‖u‖ = 1`, any prime `ℓ`
    (`χ` a limit of finite-order characters).
* `UnramCharLim.norm_algebraMap_eq_one_of_forall_norm_eq_sqrt`: for `ℓ ≠ p`, an algebraic integer
  `a` with `|ι a| = √p` at every complex embedding `ι` has `‖ιL a‖ = 1` for every `ιL : ℚ̄ → ℚ̄_ℓ`.
* The existence clause of `DDTThm31ae` (e) (a continuous `χ : G_{ℚ_p} → ℚ̄_ℓ^×`, trivial on
  `LadicCond.inertiaSet`, with `χ(σ) = ιL(α_p)` at every `IsLocalArithFrob` element), for the
  row's data `f`, `ιL`, `α` (and, where stated, `ιC` with `ιC(α_n) = a_n(f)`):
  * `LocalChi.DDTThm31ae_existsChi_of_trivial_nebentypus`: given `ιC` and `hα`, for `p ∥ N` and
    `f.χ = 1`, assuming `LocalChi.DDTThm127bAt f p` (DDT Thm 1.27 (b), p. 34);
  * `LocalChiFinite.DDTThm31ae_existsChi_of_not_dvd_conductor`: given `ιC` and `hα`, for `p ∥ N`
    with `p` prime to the conductor of the nebentypus, assuming `LocalChi.DDTThm127bAt f p`;
  * `LocalChiGeneral.DDTThm31ae_existsChi_of_dvd_conductor`: for `p ≠ ℓ`, `p ∥ N` and `p` dividing
    that conductor, assuming `LocalChiGeneral.DDTThm127cAt f α p` (DDT Thm 1.27 (c), read at every
    complex embedding by Prop. 1.32) and `LocalChiGeneral.DDTCoeffIntegralAt α p`;
  * `LocalChiGeneral.DDTThm31ae_existsChi_forall`: given `ιC` and `hα`, the clause for every prime
    `p ≠ ℓ` with `p ∥ N`, assuming those three Props at every prime.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Prints.lean` | Tau Ceti `Newforms.Newform`, `HeckeSlash.BadPrime.Basic` | `IsALWMatrix`; rows `GZThm73NonTorsionAtConductor`, `GZThm73NonTorsionAtLevel`, `ALThm6Converse`, `ALThm4`; `gzThm73NonTorsionAtConductor_of_atLevel` |
| `LocalPrints.lean` | `HDecomp.Conductor.LadicCond`, Tau Ceti `TateModule.Galois`, `Affine.Point.Galois`, `Affine.Point.Inertia`, `Newforms.Newform`, `Prints` | `IsLocalArithFrob`, `epsLocal`, `IsTateMatrixRep`; rows `DDTProp212a`, `Serre1972Sec56a`, `Serre1972Sec56a3`, `DDTThm31ae`, `ALThm3`, `TateThm2`, `TateThm4`, `Serre1972Sec41Rem2` |
| `BCDTPrint.lean` | Tau Ceti `HeckeSlash.Operators` | `IsBCDTEigenform`, `cuspLSeries`, `Condition2At`, row `BCDTThmAPrinted` |
| `BCDTCuspBound.lean` | none (Mathlib only) | the printed growth bound gives the cusp condition; `cuspFormOfPrinted`, `cuspForm_of_printed` |
| `UnramifiedSign.lean` | none (Mathlib only) | `exists_quadratic_generator`, `signChar`, `continuous_of_forall_fix`, characters with values `±1` |
| `UnramifiedChar.lean` | `UnramifiedSign` | `unitBall`, `ResField`, `resAction`, `expo`, characters of finite order |
| `UnramifiedCharLim.lean` | `UnramifiedChar` | characters with a unit value; `norm_algebraMap_eq_one_of_forall_norm_eq_sqrt` |
| `LocalChi.lean` | `LocalPrints`, `UnramifiedSign` | `DDTThm127bAt`; the clause of `DDTThm31ae` (e) for `a_p = ±1` (trivial nebentypus) |
| `LocalChiFinite.lean` | `LocalChi`, `UnramifiedChar` | the clause when `p` is prime to the conductor of `ψ` |
| `LocalChiGeneral.lean` | `LocalChiFinite`, `UnramifiedCharLim` | `DDTThm127cAt`, `DDTCoeffIntegralAt`; the clause in both cases |

## How the chain reads it

At ef9db7fa5, `ZInQKernel/OneProof/Main.lean` imports, among other modules, `HRankV1.Assembly`,
`SerreTate.TraceOfTate` and `CasselsIV.RowsFold`. `HRankV1.Assembly` imports, among other
modules, `HRankV1.Skeleton` and `ZInQKernel/Contrib/OneProof/HRankV1/NewformOfBCDT.lean`.
`Skeleton` imports `ZInQKernel/Contrib/OneProof/HRankV1/Interfaces.lean`, which imports
`LocalPrints` (hence `Prints`). `NewformOfBCDT.lean` imports `Interfaces` and `BCDTPrint`, and
proves `ZInQ.Manuscript.PoleS12.HRankV1.newformOfBCDT_holds` from `BCDT.BCDTThmAPrinted`, with
`HRankV1.bcdtThmAPrinted_original` identifying the copy with the original statement by unfolding.
`ZInQKernel/Contrib/OneProof/SerreTate/TraceOfTate.lean` imports `LocalPrints` and proves
`Serre1972Sec41Rem2` from `TateThm2`.

The complete list of modules outside this directory that import one of its files, at ef9db7fa5:
`HRankV1/Interfaces.lean` and `SerreTate/TraceOfTate.lean` (import `LocalPrints`),
`HRankV1/NewformOfBCDT.lean` (imports `BCDTPrint`) and `ZInQKernel/Contrib/AllContrib.lean`
(imports all ten). So the other seven files (`BCDTCuspBound`, `UnramifiedSign`, `UnramifiedChar`,
`UnramifiedCharLim`, `LocalChi`, `LocalChiFinite`, `LocalChiGeneral`) are imported outside this
directory only by `AllContrib.lean`. `frozenTarget` takes `ddtThm31ae` whole, so the chain does
not use `LocalChiGeneral.DDTThm31ae_existsChi_forall`.

`HRankV1.poleCompleteness_of_rows_casselsIV` (`CasselsIV/RowsFold.lean`) is
`HRankV1.poleCompleteness_of_rows` with `hCT` replaced by `SelmerTwoPower.CasselsIVThm11Elliptic`;
it takes the same eight rows, and at ef9db7fa5 it is the form `frozenTarget` uses.

## What is assumed or left open

* The seven rows that are arguments of `frozenTarget` at ef9db7fa5 are hypotheses; nothing in
  the tree proves them. `Serre1972Sec41Rem2` is proved from `TateThm2` (see above). At ef9db7fa5
  no module outside this directory names the five rows marked "none" above; `AllContrib.lean`
  imports their modules without naming them.
* Readings named in the docstrings: `BCDTThmAPrinted` does not tie the level to the conductor
  `N(E)`, which the library lacks (a weakening); `GZThm73NonTorsionAtConductor` is the printed
  statement only when `cond E` is the conductor; in the Atkin–Lehner rows a Tau Ceti
  `Newform m (2 * k)` with `χ = 1` is read as an Atkin–Lehner newform on `Γ₀(m)` (`C⁺(m)` taken
  as the trivial-character part of the `Γ₁(m)` space of newforms), and in the Gross–Zagier rows
  a `Newform N 2` with `χ = 1` is read as a newform of weight 2 on `Γ₀(N)`; the level transfer in
  clause C4 of `ALThm6Converse` is not proved; `Serre1972Sec56a` and `Serre1972Sec56a3` transport
  Serre's standard model to any integral equation minimal at every prime; `TateThm2` and
  `Serre1972Sec41Rem2` read Frobenius on `T_ℓ` as the arithmetic Frobenius automorphism.
* `DDTThm31ae`, reading step (v′): the docstring reads the existence of the unramified `χ` from
  the print's definite description. `LocalChiGeneral.DDTThm31ae_existsChi_forall` proves that
  existence clause, for the row's data with `hα`, from three Props defined here and asserted
  nowhere: `LocalChi.DDTThm127bAt`, `LocalChiGeneral.DDTThm127cAt` and
  `LocalChiGeneral.DDTCoeffIntegralAt`. Clause (a) and the two forms of `ρ∣G_p` in (e) are not
  proved here.
* `BCDTCuspBound` proves one direction of the cusp-form reading of `BCDTThmAPrinted`: a function
  satisfying the printed definition (with `k > 0`) is a Mathlib cusp form.
* `docs/research/hrank-twist-readings-1129.md` records readings of the eight rows against page
  images of the prints, row by row; its §11 also reads `TateThm4` and `Serre1972Sec56a3`, and its
  §13 lists the changes it asks of a later edition. `docs/research/bcdt-theorem-a-citations-1129.md`
  and `docs/research/ddt-prop212-citations-1129.md` record refereed citations, by number, of
  BCDT's Theorem A and of Darmon–Diamond–Taylor's Proposition 2.12.

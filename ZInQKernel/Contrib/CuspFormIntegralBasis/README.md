# Integral bases of cusp forms: Shimura's Theorem 3.52 (rational-basis half) proved

## Status

This directory proves `ZInQ.Manuscript.RC.AppE.IW.Shimura71Thm352`, the rational-basis half of
Shimura's Theorem 3.52 (*Introduction to the Arithmetic Theory of Automorphic Functions*, 1971): for
`N > 0`, a subgroup `Γ` of `SL(2, ℤ)` with `Γ₁(N) ≤ Γ ≤ Γ₀(N)` and a weight `k ≥ 2`, the cusp forms
of weight `k` on `Γ` whose width-one `q`-expansion has integer coefficients span all cusp forms of
weight `k` on `Γ` over `ℂ`. The theorem is
`ZInQ.Contrib.CuspFormIntegralBasis.shimura71Thm352_proved` (`Shimura71Thm352.lean`). It takes no
hypotheses and uses only the standard axioms.

Since fork PR #495 (main b006a42a8) it fills an input inside the restricted converse,
`ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine` (the manuscript's Theorem 5.3), which
`ZInQ.OneProof.frozenTarget` takes as the hypothesis `hRC`. Successive editions of one headline
theorem derive the restricted converse from printed inputs and from manuscript, interface and data
inputs; edition FR (`ZInQKernel/Contrib/OneProof/Ms78Final/FitN6EREFR.lean`) is edition F with this
theorem filled in twice: `ramseyAlgebraicModel_proved` fills the binder `hR` of edition F's
headline, and `GenusLeaves77NBFR.toNBF` fills the genus-leaf field `shimuraEmbeddings`. Its headline
`restrictedConverseGenuine_of_leavesMS78N6QEREFR` has 23 binders where edition F's has 24, and its
genus leaves have 8 fields where edition F's have 9. So the restricted converse loses its `hR`
input, but `frozenTarget` still takes `hRC` as a single hypothesis, and its count of open hypotheses
is unchanged.

At dee29f9ae the restricted converse's record (`docs/research/hrc-one-level-ratings.md`) says that
this reduction is not yet valid at the manuscript's instance. Up to edition FRU the manuscript leaf
`clrIn` could not be met at a base datum with a final family of the kind the record describes, so
the headline proved nothing there; this is proved in Lean
(`ZInQ.Contrib.OneProof.GuardUnused.not_clearingInputsE3`), and the manuscript's own families with
b ≥ 3 are of that kind. Edition FRUG, which the later editions S8 and PA keep, widens the leaf's
source guard and so removes that obstruction, but that the widened leaf can be met is not yet
established. A design review in the record indicates that, as typed, a clearing source alone cannot
establish it: the headline chooses its corrected coordinate separately at each address, where the
manuscript defines it once as a family element. A later edition that defines the coordinate as the
manuscript does is planned; that the widened leaf can then be met, its budget and transport
condition included, is not yet established. Shimura's theorem is proved outright and depends on none
of this.

## The proof

The vendored theorem `CuspForm.exists_basis_gamma1_qCoeff_slash_mem_range_intCast` gives the cusp
forms of weight `k` on `Γ₁(N)` a basis `b` such that `b i ∣[k] γ` has integer `q`-coefficients for
every `γ ∈ Γ₀(N)`. `Shimura71Thm352.lean` passes from `Γ₁(N)` to `Γ` by Mathlib's trace
`CuspForm.trace`:

| Step | Declaration | Content |
| --- | --- | --- |
| Linearity | `traceₗ` | The trace from `Γ₁(N)` to `Γ` is `ℂ`-linear. |
| Restriction | `traceₗ_restrict` | The trace of the restriction of `f` is `[Γ : Γ₁(N)] • f`. |
| Integrality | `traceₗ_qCoeff_int` | The trace of `b i` has integer `q`-coefficients. |
| Spanning | `shimura71Thm352_proved` | Every `f` is a combination of the traces of the `b i`. |

The integrality step needs each coset term of the trace to be a cusp form on `Γ₁(N)`, which holds
because `Γ₁(N)` is normal in `Γ₀(N)`. Mathlib has no lemma that `γ⁻¹ * δ * γ ∈ Gamma1 N` for
`γ ∈ Gamma0 N` and `δ ∈ Gamma1 N` (it has only `Gamma1'`, a kernel inside `Gamma0 N`), so
`conj_mem_Gamma1` proves it from the matrix entries mod `N`.

## Vendored code

Only `Shimura71Thm352.lean` imports `Vendor/`. `Vendor/AnthropicFLT/` holds the import closure of
`Theorems.Thm_CuspForm_exists_basis_gamma1_qCoeff_slash_mem_range_intCast` in
anthropics/fermats-last-theorem, under Apache-2.0, at the same commit as the copies under
`CloudB2X0Transitive` and `CloudW02Connectedness`. The closure has 116 modules: 107 are vendored
here, and those copies already hold the other 9 (8 and 1). Each of the 9 has an import shim here;
5 of the shims are imported, and the other 4 modules are reached only through the
`CloudB2X0Transitive` copies' own imports.
Port patches change 8 of the vendored files, for the repository's Lean and Mathlib versions; each
change is marked by a `-- [port]` comment (the two added imports by a comment at the line that uses
them). `SOURCE_MANIFEST.json` gives the upstream revision and per-file provenance, hashes and
patches. `LICENSE`, `NOTICE.upstream` and `ATTRIBUTION.upstream.md` are byte copies of the upstream
files; the last lists, for the whole upstream repository, the files that contain material from other
projects, and two of the vendored files appear in it (§4, Mathlib text).

## What remains

Nothing in this directory is assumed. Before edition FR, `Shimura71Thm352` reached the restricted
converse's headline as a textbook input, behind `hR` and `shimuraEmbeddings`. Its statement has not
been read in a lawful copy of the book (`ZInQKernel/Contrib/OneProof/RC/AppE/IW/Row.lean`). Now that
it is proved, nothing rests on that reading; it matters only for the attribution to Shimura's
numbering.

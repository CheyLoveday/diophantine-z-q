# Integral bases of cusp forms: Shimura's Theorem 3.52 proved

## Status

This directory proves `ZInQ.Manuscript.RC.AppE.IW.Shimura71Thm352`, the rational-basis half of
Shimura's Theorem 3.52 (*Introduction to the Arithmetic Theory of Automorphic Functions*, 1971): for
`N > 0`, a subgroup `Γ` of `SL(2, ℤ)` with `Γ₁(N) ≤ Γ ≤ Γ₀(N)` and a weight `k ≥ 2`, the cusp forms
of weight `k` on `Γ` whose width-one `q`-expansion has integer coefficients span all cusp forms of
weight `k` on `Γ` over `ℂ`. The theorem is
`ZInQ.Contrib.CuspFormIntegralBasis.shimura71Thm352_proved` (`Shimura71Thm352.lean`). It takes no
hypotheses and uses only the standard axioms.

At b006a42a8 it fills an input inside the restricted converse, which `ZInQ.OneProof.frozenTarget`
takes as the hypothesis `hRC`. Edition FR (`ZInQKernel/Contrib/OneProof/Ms78Final/FitN6EREFR.lean`)
uses it twice: `ramseyAlgebraicModel_proved` fills the binder `hR` of edition F's headline, and
`GenusLeaves77NBFR.toNBF` fills the genus-leaf field `shimuraEmbeddings`. Its headline
`restrictedConverseGenuine_of_leavesMS78N6QEREFR` has 23 binders where edition F's has 24, and its
genus leaves have 8 fields where edition F's have 9. `frozenTarget` still takes `hRC` as a single
hypothesis, so its count of open hypotheses is unchanged.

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
because `Γ₁(N)` is normal in `Γ₀(N)`. Mathlib has no matrix-level form of that normality, so
`conj_mem_Gamma1` proves it from the matrix entries mod `N`.

## Vendored code

Only `Shimura71Thm352.lean` imports `Vendor/`. `Vendor/AnthropicFLT/` holds the import closure of
the theorem above in anthropics/fermats-last-theorem, under Apache-2.0, at the same commit as the
copies under `CloudB2X0Transitive` and `CloudW02Connectedness`. The closure has 116 modules: 107 are
vendored here, and the other 9, which those copies already hold (8 and 1), are reached through
import shims. Port patches change 8 of the vendored files, for the repository's Lean and Mathlib
versions, and each change carries a `-- [port]` comment. `SOURCE_MANIFEST.json` gives the upstream
revision and per-file provenance, hashes and patches; `LICENSE`, `NOTICE.upstream` and
`ATTRIBUTION.upstream.md` are byte copies of the upstream files, and the last names the upstream
authors of the material taken from other projects.

## What remains

Nothing in this directory is assumed. Before edition FR, `Shimura71Thm352` reached the restricted
converse's headline as the textbook input behind `hR` and `shimuraEmbeddings`; its statement had not
been read in a lawful copy of the book. The Lean proof does not use Shimura's argument, so that
reading is no longer needed.

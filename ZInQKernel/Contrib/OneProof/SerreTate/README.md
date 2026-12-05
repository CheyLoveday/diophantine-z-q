# SerreTate: good reduction, Weierstrass discriminants and Frobenius on Tate modules

Four files on elliptic curves at a prime of good reduction; no file of the directory imports
another. `TraceOfTate.lean` proves Serre's good-prime statement `Serre1972Sec41Rem2` from Tate's
`TateThm2`, two propositions stated in `ZInQKernel/Contrib/OneProof/HRankTwist/LocalPrints.lean` in
the namespace `ZInQ.Manuscript.PoleS12.HRankTwist.Local`. At b9d94c034 it served the proof chain:
`ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`, which imports `TraceOfTate`) applies
`ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2` to its hypothesis `tate1974Thm2` and
passes the result as the argument `serre1972Sec41Rem2Trace` of
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV`
(`ZInQKernel/Contrib/OneProof/CasselsIV/RowsFold.lean`), which supplies pole completeness to
`frozenTarget`. So at b9d94c034 Serre's trace formula is not a hypothesis of `frozenTarget`;
Tate's theorem is. Neither proposition is a field of the H bundles. At that commit `TateThm2`
enters `frozenTarget` as a root argument, outside the `ZInQKernel/OneProof/H/TailZ<N>.lean`
generations (at b9d94c034 `Main.lean` imports `TailZ118`); `Serre1972Sec41Rem2` enters only as the
term proved from it.

At 9b5a86056 the directory is not on the route of `frozenTarget`. The route C re-root (0674ca289)
replaced the root argument `bcdtThmAPrinted` by `es24`, and the route C+ re-root (0d68861f8)
removed `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and `tate1974Thm2` and added
`atkinLiTwistNewform`. At 9b5a86056 `frozenTarget` takes `r : HDec.HSyn.OpenResearchLeaves90`,
`t : HDec.HSyn.OpenTextbookLeaves18`, `l : HDec.HSyn.OpenAddedLeaves31`,
`hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`,
`hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`,
`es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24`,
`gzThm73NonTorsionAtLevel : ZInQ.Manuscript.PoleS12.HRankTwist.GZThm73NonTorsionAtLevel` and
`atkinLiTwistNewform : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform`. It gets
`ZInQ.SixContactMin` from `HDec.HSyn.sixContactMin_of_open112 r t l` (`TailZ119`, which `Main.lean`
imports, through `HDec.HSyn.sixContactMin_of_open110_vk_h_ab` of the copy chain
`ZInQKernel/OneProof/H/AbProjChain.lean`) and pole completeness from
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`
(`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`) applied to `es24`,
`gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`, `hRC` and `hCT`. That theorem feeds Gross and
Zagier's Theorem (7.3) a newform with the coefficients of `E_ℓ` at every `n > 0`
(`ZInQ.Manuscript.PoleS12.HRankV1.allNNewformOfCurves_of_atkinLi`), without the local rows or the
trace dictionary, so neither `TateThm2` nor `Serre1972Sec41Rem2` is a hypothesis of
`frozenTarget`. `Main.lean` imports `TraceOfTate`, but nothing on the route of `frozenTarget` uses
it: the proof of `frozenTarget` does not name `traceB_serre1972Sec41Rem2_of_tateThm2`, and no other
module that `Main.lean` imports, directly or transitively, imports `TraceOfTate`. At 9b5a86056
`poleCompleteness_of_rows_casselsIV` takes `serre1972Sec41Rem2Trace` and `tate1974Thm2`, and
`frozenTarget` does not call it; off the route,
`ZInQ.Manuscript.RC.Even.AssembledV2.serre1972Sec41Rem2_v218`
(`ZInQKernel/Contrib/OneProof/RC/Even/AppEAssembledEllV218.lean`, an edition of Appendix E) applies
the theorem to its binder `tateThm2`.

The other three files prove elementary facts behind readings of the printed sources: a lemma that
Serre and Tate (*Good reduction of abelian varieties*, Ann. of Math. 88 (1968), p. 497) use without
proof, and the match between good reduction in the classical sense (some integral Weierstrass
equation with unit discriminant, as in Serre's 1972 paper, §1.11) and Mathlib's
`WeierstrassCurve.HasGoodReduction`. At 9b5a86056 three modules outside the directory import them:
the aggregator `ZInQKernel/Contrib/AllContrib.lean` (which imports all four files),
`ZInQKernel/Contrib/OneProof/Ms7E20/Dictionary/GoodReduction.lean` (imports `WeierstrassSingular`
and rewrites with `weierstrass_isUnit_Δ_iff_reduction_nonsingular`) and
`ZInQKernel/Contrib/OneProof/Ms7Mx/R3/Faltings/PointCount.lean` (imports `WeierstrassMinimal` and
applies `weierstrass_hasGoodReduction_of_isUnit_Δ`). Outside `scratch/` no module imports
`AllContrib`, and `Main.lean` imports neither of the other two, directly or transitively, so no
theorem of the chain depends on these three files.

## Main results

- `ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2 : TateThm2 → Serre1972Sec41Rem2`
  (`TraceOfTate.lean`). `Serre1972Sec41Rem2` says: let `E/ℚ` be elliptic with integral
  coefficients `a₁, …, a₆`, minimal at every prime `q`
  (`(E.baseChange ℚ_[q]).IsMinimal ℤ_[q]`), with good reduction at a prime `p`
  (`(E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p]`), whose reduction `Ẽ_p = ⟨a₁, …, a₆⟩` over
  `ZMod p` is elliptic, and let `ℓ ≠ p` be prime. Then for every valuation subring `v` of `Qbar`
  over `p`, inertia at `v` acts trivially on `T_ℓ(E)`; and for an arithmetic Frobenius `σ` at `v`
  and `σ_p : x ↦ x^p` on `AlgebraicClosure (ZMod p)`, the reversed characteristic polynomial of
  `ρ_ℓ(σ)` in any `ℤ_ℓ`-basis is `1 − Tr(σ_p | T_ℓ(Ẽ_p))·X + p·X²`. The proof reduces
  `ℓⁿ`-torsion at `v` (injective because `ψ_n²` has unit leading coefficient, bijective by
  counting `ℓ^(2n)` points on both sides), identifies the residue field of `v` with
  `AlgebraicClosure (ZMod p)`, and checks that reduction intertwines `ρ_ℓ(σ)` with `σ_p`. The
  inertia clause does not use `TateThm2`; the polynomial clause uses its third clause at
  `k = ZMod p`. The minimality and good-reduction hypotheses of `Serre1972Sec41Rem2` are not
  used: ellipticity of `Ẽ_p`, an instance binder, suffices.
- `ZInQ.SerreTate.ker_reduceAut_eq_one_of_isOfFinOrder` (`TorsionFreeKernel.lean`): for a prime
  `l` and a free `ℤ_[l]`-module `M` of finite rank, an element of finite order in the kernel of
  `reduceAut l M : Aut(M) → Aut(M ⧸ l′M)` is `1`, where `l′ = modulus l` is `4` for `l = 2`
  and `l` otherwise (Serre–Tate 1968, p. 497, proof of Corollary 2). Variants:
  `eq_one_of_mem_ker_reduceAut` (for `g : M ≃ₗ[ℤ_[l]] M` in the kernel),
  `eq_one_of_isOfFinOrder` (for `g` with `g x ≡ x mod l′M` for all `x`),
  `gl_eq_one_of_isOfFinOrder` (matrices in `GL n ℤ_[l]`), `eq_one_of_isOfFinOrder_of_free`
  (automorphisms of any free module, finite rank not needed) and `end_eq_one_of_isOfFinOrder`
  (endomorphisms of any free module, not necessarily invertible). `sharp_two` shows the modulus
  `4` cannot be lowered to `2` (`-1` on `ℤ_[2]`); `shear_nonvacuous` exhibits an element `≠ 1` of
  infinite order meeting the congruence.
- `ZInQ.SerreTate.weierstrass_exists_singular_of_Δ_eq_zero` (`WeierstrassSingular.lean`): over an
  algebraically closed field of any characteristic, a Weierstrass curve with `Δ = 0` has a
  singular affine point. With Mathlib's converse this gives
  `weierstrass_Δ_ne_zero_iff_forall_nonsingular`, `weierstrass_Δ_ne_zero_iff_projective` (point at
  infinity included), `weierstrass_isElliptic_iff_forall_nonsingular` and, over any field `k` with
  an algebraically closed extension `K`, `weierstrass_Δ_ne_zero_iff_baseChange_nonsingular`.
- `ZInQ.SerreTate.weierstrass_isUnit_Δ_iff_reduction_nonsingular` (`WeierstrassSingular.lean`):
  for a Weierstrass curve `W` over a local ring `R`, `W.Δ` is a unit if and only if the reduction
  of `W` to the residue field, base-changed to an algebraically closed extension `K`, is
  nonsingular at every affine point.
- `ZInQ.SerreTate.weierstrass_hasGoodReduction_minimal_iff` (`WeierstrassMinimal.lean`): for a
  discrete valuation ring `R` with fraction field `K` and `W` over `K`,
  `HasGoodReduction R (minimal R W)` holds if and only if some change of variables `C` gives
  `C • W = W_int.baseChange K` with `W_int` over `R` and `IsUnit W_int.Δ`. Along the way:
  `weierstrass_isMinimal_of_valuation_Δ_eq_one` (an integral model whose `Δ` has valuation `1`
  is `IsMinimal`), `weierstrass_isMinimal_of_isUnit_Δ`, `weierstrass_hasGoodReduction_of_isUnit_Δ`
  and, for `W` with `[IsIntegral R W]`, `weierstrass_hasGoodReduction_iff_isUnit_Δ`
  (`HasGoodReduction R W ↔ IsUnit (integralModel R W).Δ`).

## Files

There is no umbrella module, and no file of the directory imports another. At 9b5a86056
`ZInQKernel/Contrib/AllContrib.lean` imports all four files; `ZInQKernel/OneProof/Main.lean` and
`ZInQKernel/Contrib/OneProof/RC/Even/AppEAssembledEllV218.lean` import `TraceOfTate`;
`ZInQKernel/Contrib/OneProof/Ms7E20/Dictionary/GoodReduction.lean` imports `WeierstrassSingular`;
and `ZInQKernel/Contrib/OneProof/Ms7Mx/R3/Faltings/PointCount.lean` imports `WeierstrassMinimal`.
No other module outside the directory imports any of them.

| File | Imports inside the tree | Content |
| --- | --- | --- |
| `TraceOfTate.lean` | `ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints`, `ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality`, `ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong` | `traceB_serre1972Sec41Rem2_of_tateThm2`; private helpers `traceB_*` for the residue field at `v`, reduction of torsion, Frobenius compatibility and the Tate-module bijection |
| `TorsionFreeKernel.lean` | none (Mathlib) | `modulus`, `MapsIntoPow`, `reduceAut`, `ker_reduceAut_eq_one_of_isOfFinOrder` and its element, matrix and endomorphism forms; `sharp_two`, `shear_nonvacuous` |
| `WeierstrassSingular.lean` | none (Mathlib) | nonsingular iff `Δ ≠ 0` in every characteristic (affine, projective, `IsElliptic`, base change forms); `weierstrass_isUnit_Δ_iff_reduction_nonsingular` |
| `WeierstrassMinimal.lean` | none (Mathlib) | unit `Δ` over a DVR forces minimality; Mathlib's `HasGoodReduction` against the unit-discriminant criterion |

## Assumptions and what stays open

- `traceB_serre1972Sec41Rem2_of_tateThm2` takes one hypothesis, `TateThm2` (Tate, Invent. Math. 23
  (1974), Theorem 2 and display (28), p. 187). At b9d94c034 it is the argument `tate1974Thm2` of
  `frozenTarget`, which passes it both to this theorem and directly to
  `poleCompleteness_of_rows_casselsIV`, and it is listed in `docs/one-proof/OPEN.md`. At 9b5a86056
  it is not a hypothesis of `frozenTarget`: the route C+ re-root removed `tate1974Thm2`,
  `docs/one-proof/OPEN.md` lists it among the rows replaced by `atkinLiTwistNewform` with `es24`,
  and its entry for the argument `hRC` lists `tate1974Thm2` as an input of the restricted converse
  (also an input of Appendix E). The readings under which `TateThm2` and `Serre1972Sec41Rem2` match
  their prints (the Frobenius endomorphism on `T_l` read as the arithmetic Frobenius `x ↦ x^q`;
  trace and `det(1 − πX)` taken in any basis, the latter as Mathlib's `Matrix.charpolyRev`; `Ẽ_v`
  read as the reduction of the integral equation) are written in the docstrings of the two
  definitions in `LocalPrints.lean`.
- The three other files rest on no open statement: their theorems take only typeclass binders and
  the conditions in the statements above, and they leave nothing open. Their link to the chain was a
  prose reading, not a Lean theorem: section 6 of `docs/research/hrank-twist-readings-1129.md` (the
  row `serre1972Sec56a`) cites `ker_reduceAut_eq_one_of_isOfFinOrder` for the finite-order lemma
  that Serre–Tate state without proof on p. 497, and
  `weierstrass_isUnit_Δ_iff_reduction_nonsingular` with `weierstrass_hasGoodReduction_minimal_iff`
  to pass from Néron's model to the given minimal Weierstrass equation; section 9 of the same note
  uses the discriminant criterion again and records the proof in `TraceOfTate.lean`. At b9d94c034
  the `serre1972Sec56a` entry of `docs/one-proof/OPEN.md` cites the same three theorems, with their
  landings 82fc3e00, b95e5907 and 6e160052. At 9b5a86056 `serre1972Sec56a` is not a hypothesis of
  `frozenTarget` (the route C+ re-root removed it), and `docs/one-proof/OPEN.md` lists it among the
  rows replaced by `atkinLiTwistNewform` with `es24`.
- `docs/research/cm-serre-tate-fold.md`, despite its name, is about the CM branch's
  `cmPotentialGood`, not this directory.
- For how the trace theorem entered the rank argument at b9d94c034, see
  `ZInQKernel/Contrib/OneProof/HRankV1/README.md`; for the route C+ re-root that dropped the local
  rows and the trace dictionary, see the module docstring of
  `ZInQKernel/Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`; for the definitions of `TateThm2` and
  `Serre1972Sec41Rem2`, see `ZInQKernel/Contrib/OneProof/HRankTwist/README.md`.

# CasselsTatePS: the Cassels–Tate pairing in the form printed by Poonen–Stoll

This directory states the Cassels–Tate pairing on `Ш(E/ℚ)` in the form printed by B. Poonen and
M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
1109–1149: Theorem 8, (1) ⇒ (2), pp. 1122–1123, with Corollary 12 at `g = 1`, p. 1126, and the
element-wise definition of `M_div` on p. 1112. It proves that the row
`PoleS12.CasselsTatePairingCurves` (`Contrib/OneProof/CasselsTatePairing.lean`) implies this form,
and that the form suffices for the Cassels–Tate square property and for Lemma 5.4 at the curves
`E_ℓ : y² = x(x − ℓ)(x + 3ℓ)`, `ℓ` positive, squarefree, `ℓ ≡ 11 (mod 12)`. It serves the root
hypothesis `hCT` of `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`): at 9b5a86056,
`hCT` has type `SelmerTwoPower.CasselsIVThm11Elliptic`, and the route of `frozenTarget` to pole
completeness reads it only through the form stated here (see "Use in the chain").

`SelmerTwoPower` and `PoleS12` below stand for `ZInQ.Manuscript.SelmerTwoPower` and
`ZInQ.Manuscript.PoleS12`.

## Main results

* `SelmerTwoPower.CasselsTatePairingPS E` (`Basic.lean`, a definition): there is a biadditive
  `b : sha E →+ sha E →+ QZ` that is alternating (`b x x = 0` for all `x`), vanishes at every
  `x ∈ divisiblePart (sha E)` in its first slot, and whose left kernel consists of infinitely
  divisible elements: if `b x y = 0` for all `y`, then for every `n : ℕ` with `n ≠ 0` some `g`
  has `n • g = x`. The docstring matches each clause to a quotation from Poonen–Stoll. The pairing
  is not named.
* `SelmerTwoPower.casselsTatePairingPS_of_casselsTatePairing`: `SelmerTwoPower.CasselsTatePairing E`
  (`CasselsTatePairing.lean`: alternating, left kernel equal to `divisiblePart (sha E)`) implies
  `CasselsTatePairingPS E`, with the same pairing.
* `SelmerTwoPower.casselsTateSquare_of_pairingPS`: `CasselsTatePairingPS E` implies
  `SelmerTwoPower.CasselsTateSquare E` (`Lemma54FromCasselsTate.lean`): for every decomposition
  `Ш(E/ℚ)[2^∞] ≃+ (ℚ₂/ℤ₂)^t × F` with `F` finite, `#F[2]` is a square. The proof is that of
  `SelmerTwoPower.casselsTateSquare_of_pairing` (`CasselsTatePairing.lean`), with the row's kernel
  clause replaced by the second and third clauses; its private helpers are copies of private
  lemmas of that file.
* `PoleS12.CasselsTatePairingCurvesPS` (a definition): `CasselsTatePairingPS (Manuscript.curve ℓ)`
  for every `ℓ : ℕ` with `0 < ℓ`, `Squarefree ℓ` and `ℓ % 12 = 11`.
* `PoleS12.casselsTatePairingCurvesPS_of_current`: `PoleS12.CasselsTatePairingCurves` implies
  `PoleS12.CasselsTatePairingCurvesPS`.
* `PoleS12.casselsTateSquareCurves_of_pairingPS`: `PoleS12.CasselsTatePairingCurvesPS` implies
  `PoleS12.CasselsTateSquareCurves` (`Lemma54FromCasselsTate.lean`).
* `PoleS12.lemma54At_of_casselsTatePairingPS`: `PoleS12.CasselsTatePairingCurvesPS` implies
  `PoleRC.Lemma54At SelmerTwoPower.SelmerCorankOne` (Lemma 5.4 at the curves `E_ℓ`: for those `ℓ`,
  `#SelM ℓ = 8` gives `SelmerCorankOne (curve ℓ)`), through `PoleS12.lemma54At_of_casselsTate`
  (`Lemma54FromCasselsTate.lean`). `PoleRC` is `ZInQ.Manuscript.PoleRC`.
* `PoleS12.SilvermanRank.poleCompleteness_of_rankOne_PS`: `PoleCompleteness` from
  `hRC : SelmerTwoPower.RestrictedConverseGenuine` (Theorem 5.3),
  `hCT : CasselsTatePairingCurvesPS` and `hRank : PoleRC.KolyvaginRankOne`. Its body is that of
  `PoleS12.SilvermanRank.poleCompleteness_of_rankOne` (`SilvermanRankOne.lean`) with
  `lemma54At_of_casselsTatePairingPS` in place of `PoleS12.lemma54At_of_casselsTatePairing`.
* `ZInQ.OneProof.CasselsTatePS.frozenTarget_with_hCTps` (`FoldCheck.lean`): `ZInQ.FrozenTarget`
  from `r : HDec.HSyn.OpenResearchLeaves78`, `t : HDec.HSyn.OpenTextbookLeaves18`,
  `l : HDec.HSyn.OpenAddedLeaves29`, `hRC`, `hCT : PoleS12.CasselsTatePairingCurvesPS` and
  `hRank : PoleS12.SilvermanRank.SilvermanAEC_C_16_5_5_RankOne`. The file imports `TailZ105`; at
  the commit that added it, 9970b9f45, `frozenTarget` had exactly these hypotheses except that its
  `hCT` was `PoleS12.CasselsTatePairingCurves`, and the body here is that of `frozenTarget` there
  with `poleCompleteness_of_rankOne_PS` as the consumer.
* `ZInQ.OneProof.CasselsTatePS.frozenTarget_of_current_via_PS`: the same conclusion from the same
  hypotheses with `hCT : PoleS12.CasselsTatePairingCurves`, through
  `casselsTatePairingCurvesPS_of_current`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Basic.lean` | `Contrib.OneProof.SilvermanRankOne` | `CasselsTatePairingPS`, `casselsTatePairingPS_of_casselsTatePairing`, `casselsTateSquare_of_pairingPS` (with private copies of helpers from `CasselsTatePairing.lean`); at the curves `E_ℓ`: `CasselsTatePairingCurvesPS`, `casselsTatePairingCurvesPS_of_current`, `casselsTateSquareCurves_of_pairingPS`, `lemma54At_of_casselsTatePairingPS`, `poleCompleteness_of_rankOne_PS`; `#print axioms` for all eight |
| `FoldCheck.lean` | `OneProof.H.TailZ105`, `MainGreenTao`, `Contrib.OneProof.DeRhamRange`, `Contrib.OneProof.PoleCompletenessFromRCGenuineFinal`, `Contrib.OneProof.CasselsTatePairing`, `Contrib.RC53Assist.BCDTPrint.Descent`, `Contrib.OneProof.SilvermanRankOne` (the imports of `Main.lean` at 9970b9f45), and `Contrib.OneProof.CasselsTatePS.Basic`; not `Main` | `frozenTarget_with_hCTps`, `frozenTarget_of_current_via_PS`; `#print axioms` |

Neither file contains `sorry` or declares an `axiom`.

## Use in the chain

Outside this directory, `Basic.lean` is imported by
`ZInQKernel/Contrib/OneProof/CasselsIV/Glue.lean` and `ZInQKernel/Contrib/AllContrib.lean`, and
`FoldCheck.lean` only by `AllContrib.lean`.

At 9b5a86056, the imports of `ZInQKernel/OneProof/Main.lean` include `OneProof.H.TailZ119`,
`Contrib/OneProof/CasselsIV/RowsFold.lean` and `Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`
(which imports `RowsFold.lean`); `RowsFold.lean` imports `CasselsIV/Glue.lean`, which imports
`CasselsTatePS/Basic.lean`. `Glue.lean` proves
`PoleS12.casselsTatePairingCurvesPS_of_casselsIV : CasselsIVThm11Elliptic →
CasselsTatePairingCurvesPS`. At 9b5a86056, `frozenTarget` obtains pole completeness from
`PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus` (`FoldCplus.lean`), which calls
`PoleS12.HRankV1.poleCompleteness_of_allN_casselsIV` (same file), which calls
`PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_casselsIV` (`RowsFold.lean`); that theorem gets
Lemma 5.4 at `E_ℓ` as `lemma54At_of_casselsTatePairingPS (casselsTatePairingCurvesPS_of_casselsIV
hCT)`. So at 9b5a86056 the route of `frozenTarget` uses `lemma54At_of_casselsTatePairingPS`, called
in `RowsFold.lean` (which reaches `Basic.lean` through its import of `Glue.lean`), and through it
`casselsTateSquareCurves_of_pairingPS` and `casselsTateSquare_of_pairingPS`.
`PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV` (`RowsFold.lean`), through which
`frozenTarget` reached `poleCompleteness_of_pointHyp_casselsIV` at b9d94c034, is not on the route
at 9b5a86056. Neither `CasselsTatePairingCurves` nor `CasselsTatePairingCurvesPS` is a hypothesis
of `frozenTarget` at 9b5a86056: the re-root f8f806da7 changed the type of `hCT` from
`PoleS12.CasselsTatePairingCurves` to `SelmerTwoPower.CasselsIVThm11Elliptic`.
`ZInQKernel/Contrib/OneProof/CasselsIV/README.md` describes the row `CasselsIVThm11Elliptic` and
the glue.

`poleCompleteness_of_rankOne_PS` is not on that route. `CasselsIV/Glue.lean`
(`poleCompleteness_of_rankOne_casselsIV`), `CasselsIV/FoldCheck.lean` and this directory's
`FoldCheck.lean` use it. `FoldCheck.lean` is off the route as well: its docstring calls it
additive evidence that does not fold the swap into `Main.lean`, and its `hCT` is the printed form
in place of `CasselsTatePairingCurves`, the type `hCT` had before f8f806da7. Its hypothesis list is
not that of `frozenTarget` at 9b5a86056, which takes the bundles `OpenResearchLeaves90`
(`TailZ119.lean`), `OpenTextbookLeaves18` (`TailZ73.lean`) and `OpenAddedLeaves31`
(`TailZ113.lean`), `hRC`, `hCT : SelmerTwoPower.CasselsIVThm11Elliptic` and three printed inputs
(`es24`, `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`) in place of
`SilvermanAEC_C_16_5_5_RankOne`.

## Assumptions and readings

* Nothing here proves that a Cassels–Tate pairing exists. Every theorem takes the printed form or
  the row as a hypothesis; `poleCompleteness_of_rankOne_PS` also takes `hRC` and `hRank`, and
  the two `FoldCheck.lean` theorems also take `OpenResearchLeaves78`, `OpenTextbookLeaves18`,
  `OpenAddedLeaves29`, `hRC` and `hRank : SilvermanAEC_C_16_5_5_RankOne`.
* `CasselsTatePairingPS` is a reading of Poonen–Stoll: the pairing on `Ш_nd = Ш/Ш_div` is pulled
  back to `Ш`; at `g = 1` the class `c` of Corollary 12 is `Pic⁰ = 0`, so the modified pairing
  `⟨ , ⟩^c` of Theorem 8 is `⟨ , ⟩`; and `M_div` is defined element-wise on p. 1112, as the
  infinitely divisible elements of `M`.
* The row implies the printed form (`casselsTatePairingPS_of_casselsTatePairing`); the converse is
  not proved here. The row puts the kernel inside `divisiblePart`; the printed form makes kernel
  elements infinitely divisible only. By the docstring of `Basic.lean`, the two agree when
  `Ш(E_ℓ)[p]` is finite for every prime `p`, which the tree does not have.
* `docs/research/cassels-tate-pairing.md` reads the row `CasselsTatePairing` (the stronger form)
  against Poonen–Stoll's Introduction and Milne's *Arithmetic Duality Theorems*; it does not treat
  `CasselsTatePairingPS`. `docs/research/hct-cassels-iv-readings-1129.md` reads
  `CasselsIVThm11Elliptic`; its §1 describes the route through `CasselsTatePairingPS`, and its §9
  explains why `CasselsTatePairingCurves` and `CasselsIVThm11Elliptic` are incomparable and
  names the theorems by which both give `CasselsTatePairingPS`, the form the route to pole
  completeness reads.

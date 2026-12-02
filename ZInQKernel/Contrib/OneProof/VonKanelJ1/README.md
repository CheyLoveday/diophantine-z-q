# VonKanelJ1: von Känel's Lemma 4.1 and the `J₁(N)` height bound of the chain

R. von Känel, *The effective Shafarevich conjecture for abelian varieties of `GL₂`-type*, Forum
Math. Sigma 9 (2021), e39, Lemma 4.1 (p. 8), bounds the stable Faltings heights of the Jacobians
`J₀(N)`, `J₁(N)` and `J(N)`. This directory states the second of these bounds, the one for
`J₁(N)`, as the row `VonKanelJ1.vonKanelLemma41Print`, and proves that it, together with Néron-model
existence, `FaltingsSemistableHeightBC` and the semistable reduction theorem, gives the interface
`HDec.HSyn.G0Split.JavanpeykarJ1` (`ZInQKernel/OneProof/H/LPrefix.lean`): for `N ≥ 1`, every
`J₁(N)` over `ℚ` of positive dimension has stable Faltings height at most `13·10⁶ N¹²`. That
interface is the bound the non-CM branch reads (the field `j1` of the bundles copied in
`Contrib/OneProof/VonKanelReroute/`). The generation `ZInQKernel/OneProof/H/TailZ118.lean`
replaces the bundle field `javanpeykarThm111An` by the field `vonKanelLemma41Print` of
`HDec.HSyn.OpenResearchLeaves89`, whose type is this row. Separately, `Arith.lean` proves the
arithmetic of the lemma's `J₀(N)` bound, which the paper's proof (p. 9) leaves implicit, from
(4.1), (4.2) and the small cases taken as hypotheses on real variables, and `ArithJ1.lean` does the
same for the lemma's `J₁(N)` and `J(N)` bounds, citing von Känel's earlier text, *Modularity and
integral points on moduli schemes* (arXiv:1310.7263v2), whose Lemma 5.2 (p. 30) is Lemma 4.1, with
(5.10) = (4.1) and (5.11) = (4.2).

## Main results

All declarations are in the namespace `VonKanelJ1`.

* `vonKanelLemma41Print` (`Print.lean`, a `Prop`): for every `N ≥ 1` and every `J` over `ℚ`
  with `LeafModCurves.IsJ1 N J`, `x ≤ 17·10³ N¹²` for every real `x` with
  `IsStableFaltingsHeight J x`. The lemma's other two bounds, for `J₀(N)` and `J(N)`, are not
  part of the row.
* `IsStableFaltingsHeight A x`: `x` is the model height of a Néron model of `A` over some number
  field `L` over which `A` has semistable reduction at every maximal ideal (`IsSemistable`: the
  identity component of each geometric special fibre is semi-abelian,
  `HasSemiAbelianIdentityComponent`). Its docstring calls it a word-for-word copy of the
  height-split rows' predicate; `SemistableReductionThm` (SS1) and `SemistableNeronBaseChange`
  (SS2) restate those rows' leaves the same way.
* `stableFaltingsHeight_eq_of_semistable`: given `ZInQ.H5Neron.NeronModelExists` and
  `SemistableNeronBaseChange`, the kernel's `stableFaltingsHeight A` is the height of any
  semistable Néron model of `A`. `isStableFaltingsHeight_of_eq` (which also takes
  `SemistableReductionThm`) and `eq_of_isStableFaltingsHeight` turn
  `stableFaltingsHeight A = x` into `IsStableFaltingsHeight A x` and back.
* `javanpeykarJ1_of_vonKanelLemma41`: `vonKanelLemma41Print`, `NeronModelExists`,
  `SemistableReductionThm` and `SemistableNeronBaseChange` give `JavanpeykarJ1Restated`, the
  body of `G0Split.JavanpeykarJ1` over the same kernel definitions (it applies
  `stableFaltingsHeight` to `J` where the interface applies it to
  `(LeafAdopt.abVarEquiv ℚ).symm J`), through `constant_le : 17·10³ N¹² ≤ 13·10⁶ N¹²`.
* `javanpeykarJ1_of_vonKanelLemma41F` (`LiveBridge.lean`): `vonKanelLemma41Print`,
  `ZInQ.H5Neron.NeronModelExists`, `ZInQ.SSFaltings.FaltingsSemistableHeightBC` and
  `ZInQ.HeightSplit.SemistableReductionThm` give `HDec.HSyn.G0Split.JavanpeykarJ1`. It passes
  between the two heights with `ZInQ.SSFaltings.isStableFaltingsHeight_iffF`.
* `deligne_shift_absorbed`: for `N ≥ 1` and `g ≤ N²`,
  `17·10³ N¹² + (g/2) log π ≤ 13·10⁶ N¹²`, so the `J₁(N)` bound would also absorb the shift
  of Deligne's normalization `(i/2π)^g`. The tree's height uses the paper's `(i/2)^g`, so no
  shift enters the glue.
* `prod_primeFactors_one_add_inv_le` (`Arith.lean`): `∏_{p ∣ N} (1 + 1/p) ≤ 1 + log N` for
  `N ≥ 1`.
* `vonKanelJ0Arith`: for a natural number `N` and reals `d`, `ε`, `g`, `h` with `0 ≤ d`,
  `d ≤ N (1 + log N)`, `3 ≤ N → 2 ≤ ε`, `g ≤ 1 + d/12 − ε/2` (the shape of (4.1)),
  `N ≤ 2 → g ≤ 0` and `h ≤ 13·10⁶ d⁵ g` (the shape of (4.2)), `h ≤ 7·10⁷ (N log N)⁶`.
  `vonKanelJ0Arith_of_index` takes `N ≥ 1` and the index formula `d = N ∏_{p ∣ N} (1 + 1/p)`
  in place of the two hypotheses on `d`.
* `vonKanelJArith` (`ArithJ1.lean`): for natural numbers `a`, `N` and reals `I`, `d`, `ε`, `g`,
  `h` with `0 ≤ I ≤ N^a`, `d = I/2` for `N ≥ 3` and `d = I` for `N ≤ 2`, `3 ≤ N → 2 ≤ ε`,
  `g ≤ 1 + d/12 − ε/2` (the shape of (5.10)), `N ≤ 2 → g ≤ 0` and `h ≤ 13·10⁶ d⁵ g` (the shape
  of (5.11)), `h ≤ 17·10³ N^{6a}`. `vonKanelJ1Arith_of_index` (`a = 2`, with
  `I = N² ∏_{p ∣ N} (1 − p⁻²)`) and `vonKanelJFullArith_of_index` (`a = 3`, with
  `I = N³ ∏_{p ∣ N} (1 − p⁻²)`) give the printed bounds `17·10³ N¹²` and `17·10³ N¹⁸`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Print.lean` | `HDecomp.Faltings.H5Neron`, `Contrib.HeightBC.Main`, `HDecomp.ModCurves.Leaves` | §1 `IsStableFaltingsHeight`, `IsSemistable`, SS1, SS2; §2 `X₁(N)` and its Jacobian (`LeafModCurves.IsJ1`); §3 the row `vonKanelLemma41Print`; §4 `JavanpeykarJ1Restated`, the height identification, `constant_le`, `deligne_shift_absorbed`, `javanpeykarJ1_of_vonKanelLemma41` |
| `LiveBridge.lean` | `Print`, `Contrib.OneProof.SSFaltings`, `OneProof.H.LPrefix` | `javanpeykarJ1_of_vonKanelLemma41F`, the form the chain uses |
| `Arith.lean` | none (Mathlib only) | `prod_primeFactors_one_add_inv_le`, `vonKanelJ0Arith`, `vonKanelJ0Arith_of_index` |
| `ArithJ1.lean` | none (Mathlib only) | `prod_primeFactors_one_sub_inv_sq_mem`, `vonKanelJArith`, `vonKanelJ1Arith_of_index`, `vonKanelJFullArith_of_index` |
| `Check.lean` | `Print` | `#print axioms` for the row, `IsStableFaltingsHeight`, SS1, SS2, `JavanpeykarJ1Restated` and the six theorems of `Print.lean` |

The sources contain no `sorry` and declare no `axiom`. `Check.lean` does not cover
`LiveBridge.lean`, `Arith.lean`, `ArithJ1.lean`, or the helper definitions of `Print.lean`
(`IsSemistable` and the like).

## How the chain uses it

`ZInQKernel/OneProof/H/TailZ118.lean` imports `Print.lean` for the type of its field
`vonKanelLemma41Print`. Its module docstring says the chains
`Contrib/OneProof/VonKanelReroute/Chain1` to `Chain9` carry the field down to its readers.
`VonKanelReroute/Chain1.lean` and `VonKanelReroute/Chain3.lean` import `LiveBridge.lean`; in
`Chain3.lean`, `HDec.HSyn.GR9.researchLeaves7_of_open8_hf_eb_sf_u_y3c_nos_ds_vk` fills the field
`j1` with `javanpeykarJ1_of_vonKanelLemma41F r.vonKanelLemma41Print`, applied to
`ZInQ.Contrib.NeronC.neronModelExists_of_extension t.neronSchemeExtensionExists`,
`r.faltingsSemistableHeightBC` and
`ZInQ.SSFaltings.semistableReductionThm_of_IF r.semistableReductionThmIF`. This is the only
place a chain module uses the row's content.
`javanpeykarJ1_of_vonKanelLemma41` (the SS2 form), `Arith.lean` and `ArithJ1.lean` are imported by
no chain module. The complete list of modules under `ZInQKernel/` that import the directory is
`TailZ118.lean` (`Print`), `VonKanelReroute/Chain1.lean` and `VonKanelReroute/Chain3.lean`
(`LiveBridge`), and `ZInQKernel/Contrib/AllContrib.lean`, which imports `Print`, `LiveBridge`,
`Arith` and `Check`; nothing imports `ArithJ1.lean`.

At 791a02181, `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) takes
`r : HDec.HSyn.OpenResearchLeaves90` and goes through `HDec.HSyn.sixContactMin_of_open112`
(`TailZ119.lean`) and the copy chain `ZInQKernel/OneProof/H/AbProjChain.lean` (which imports
`ModuliHolReroute/Chain1`, which imports `VonKanelReroute/Chain9`) down to
`VonKanelReroute/Chain7.lean`. The row is the field `vonKanelLemma41Print` of the hypothesis `r` of
`frozenTarget` there, and `docs/one-proof/OPEN.md` lists it.

## What is assumed or left open

* **The row.** Nothing here proves `vonKanelLemma41Print`; it is a printed leaf. It reads
  `J₁(N)` as the Jacobian over `ℚ` of a model of `X₁(N)` characterized by its function field, in
  place of `Pic⁰` of the curve over `ℚ̄`, and asserts the bound for every height witnessed by a
  semistable Néron model. These readings, and the
  comparison of the paper's `h_F` with the normalization of the bound it cites (Javanpeykar,
  Algebra Number Theory 8 (2014), Thm 1.1.1), are recorded in
  `docs/research/vonkanel-lemma41-readings-1128.md`.
* **The bridge inputs.** `javanpeykarJ1_of_vonKanelLemma41F` takes Néron-model existence,
  `FaltingsSemistableHeightBC` and the semistable reduction theorem as hypotheses.
  `VonKanelReroute/Chain3.lean` supplies them from the fields `t.neronSchemeExtensionExists`,
  `r.faltingsSemistableHeightBC` and `r.semistableReductionThmIF` of the bundles it copies. At
  791a02181 none of these three is a field of the bundles of `frozenTarget`; the chain fills them
  as follows.
  * `semistableReductionThmIF`: `Chain3.lean` fills it by
    `HDec.HSyn.GR9.ss1_ss3_of14NF_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk`, from Raynaud's criterion
    through `ZInQ.SSFaltings.semistableReductionThmIF_of_raynaud`, with further bundle fields as
    inputs.
  * `neronSchemeExtensionExists`: `TailZ50.lean` replaces this textbook field by the leaf
    `neronSchemeExtensionDedekind`, from which
    `ZInQ.Contrib.GroupLawNeron.neronSchemeExtensionExists_of_dedekind` supplies it (in the
    reroute, through `VonKanelReroute/Chain5.lean`). `TailZ99.lean` removes
    `neronSchemeExtensionDedekind`, filling it by `NeronDVR.neronSchemeExtensionDedekind_proof`.
  * `faltingsSemistableHeightBC`: `TailZ93.lean` removes it, filling it by
    `ZInQ.FaltingsRestate.faltingsSemistableHeightBC_of_faltingsLemma1Print` (copied in
    `VonKanelReroute/Chain6.lean`) from `faltingsLemma1DVRPrint`, `silverbergZarhinThm35` and
    `neronSchemeExtensionDedekind`. `TailZ99.lean` fills `faltingsLemma1DVRPrint` by
    `ZInQ.FaltingsRestate.faltingsLemma1DVRPrint_proof`. `TailZ102.lean` fills
    `silverbergZarhinThm35` by `SZRaynaud.silverbergZarhinThm35_of_sz34` from the leaf
    `silverbergZarhinThm34`, and `TailZ117.lean` fills that by
    `ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_of_printed` from the leaf
    `silverbergZarhinThm34Printed`. At 791a02181 `silverbergZarhinThm34Printed` is a field of
    `HDec.HSyn.OpenResearchLeaves90`, so this input of the bridge rests on an open leaf.
* **The arithmetic.** `vonKanelJ0Arith` takes (4.1), (4.2), the cusp count and the small genus as
  hypotheses on real variables, and the theorems of `ArithJ1.lean` take (5.10), (5.11), the index
  formulas and the small cases the same way; neither file uses the tree's modular curves or
  Jacobians. The row is not derived from them in Lean, and the `J₀(N)` bound is not part of it.

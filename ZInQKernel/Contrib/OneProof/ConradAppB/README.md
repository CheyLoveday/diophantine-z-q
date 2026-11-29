# ConradAppB: Conrad's Appendix B over `ℚ_p`, from the rank-one weight-zero case of Sen's theorem

This directory proves `HDec.G0Galois.C8Conrad.ConradAppB` (`C8ConradB.lean`), the conjunction of
`ConradAppBQp` (`C8Conrad.lean`) and `ConradPropB3Qp` (`C8ConradB.lean`): Conrad, *Lifting global
representations with local properties* (author preprint, Dec. 11, 2011), Appendix B, pp. 32-33,
for the base field `ℚ_p`, the source the manuscript cites at step C8 (diophantine_zq.tex
L760-764). The umbrella module `ConradAppB.lean` states
`ZInQ.Contrib.SenWeightZero.conradAppB_proof`, which takes no hypotheses; Conrad's preprint is
used only for the statement. The proof landed in commit `7131c5672`.

The field `conradAppB` entered the bundle `HDec.HSyn.OpenAddedLeaves28` in `TailZ87.lean`.
`ZInQKernel/OneProof/H/TailZ104.lean`, the only module that imports the umbrella, lists it under
"Fields removed" and adds no field: its `HDec.HSyn.openAddedLeaves28_of_OpenAddedLeaves29` fills
`conradAppB` with `conradAppB_proof`, and the tops of `TailZ104` and `TailZ105` call it. From
`TailZ106.lean` on, whose top `sixContactMin_of_open99` calls `sixContactMin_of_open98_vp`, the
chain reads the bundle through the copy chain `Contrib/OneProof/VpDualMerge/Chain.lean` (which
imports `TailZ105`): there `HDec.HSyn.openAddedLeaves28_of_OpenAddedLeaves29_vp` fills the field
`conradAppB` of `OpenAddedLeaves28VP` with `conradAppB_proof` in the same way, and the copies of
the top in `CMjReroute/Chain3.lean` and `VonKanelReroute/Chain7.lean` call that theorem. No later
generation adds the field back; at 3d7fd0759 no hypothesis of `ZInQ.OneProof.frozenTarget`
(`ZInQKernel/OneProof/Main.lean`) carries it.

The directory's declarations are in the namespace `ZInQ.Contrib.SenWeightZero`. `ConradAppBQp`,
`ConradPropB3Qp`, `IsLocallyAlgebraic`, `IsLocallyAlgebraicConrad`, `conradHTMult` and `charRep`
are in `HDec.G0Galois.C8Conrad`.

## Main results

- `conradAppB_proof : HDec.G0Galois.C8Conrad.ConradAppB` (`ConradAppB.lean`), assembled from the
  two theorems below and the proofs of their inputs.
- `conradAppBQp_of_sen (hSen : SenFiniteInertia) : ConradAppBQp` (`HodgeTateLocAlg.lean`): for a
  prime `p`, a finite `E/ℚ_p` inside `ℚ̄_p` and a continuous character `ψ : G_{ℚ_p} → E^×` with a
  single Hodge–Tate weight `w` (`HDec.PkgI4.HasHTWeights p (charRep ψ) {w}`; the cyclotomic
  character has weight `−1` in this convention), `ψ` is locally algebraic: some `n` and `k` give
  `ψ(σ) = u^n` for every unit `u ≡ 1 mod p^k` and every Artin lift `σ` of `u`
  (`IsLocallyAlgebraic`). The proof takes `n = w`: it twists `ψ` by `χ^w` to weight `0`, takes a
  period over the Galois closure of `E`, applies `SenFiniteInertia`, and finishes with Hensel's
  lemma and Artin lifts of units in the inertia subgroup.
- `conradPropB3Qp_of_inputs (hS : UnramifiedCyclotomicSplitting) (hU : UnramifiedPeriod) :
  ConradPropB3Qp` (`PropB3.lean`): in Conrad's sign conventions (arithmetic Artin map, `χ_cyc` of
  weight `+1`), a continuous `ψ : G_{ℚ_p} → E^×` with `ψ(Art u) = u^{-n}` for the units
  `u ≡ 1 mod p^k` (`IsLocallyAlgebraicConrad p ψ n`) satisfies
  `conradHTMult p (charRep ψ) n = [E : ℚ_p]`: the weight `n` has full multiplicity. On a finite
  Galois `K ⊇ E` containing a primitive `p^k`-th root of unity, `ψ = μ η` with `η = χ_cyc^n` on
  `G_K` (`eta_eq_cycPow`); a period of `μ` spans the identity line of weight `n`
  (`identityLine_of_period`), and
  `HDec.G0Galois.C8Conrad.Bridges.conradHTMult_of_identityLine` counts its dimension.
- `senFiniteInertia_proof : SenFiniteInertia` (`SenFiniteInertia.lean`): for `L/ℚ_p` finite
  Galois inside `ℚ̄_p`, a continuous `χ : G_{ℚ_p} → L^×` and a nonzero `c ∈ ℂ_p` with
  `σ c = χ(σ) c` for all `σ` fixing `L`, `χ` takes finitely many values on `G_L ∩ I` (Serre,
  Astérisque 65 (1979), §1.4, Th. 2 and Cor. 3, in rank one and weight zero).
- `finite_inertia_of_period` and `senFiniteInertia_of_inputs` (`Assembly.lean`):
  `SenFiniteInertia` from the hypotheses `UnramifiedCyclotomicSplitting`, `UnramifiedPeriod` and
  `PeriodInduction`. With `χ = μ η`, the period of `μ` is divided out, the period of `η` is induced
  to `ℂ_p ⊗ L`, and `ZInQ.Contrib.CloudB3W11TateTrace.TensorTwist.solution` with the normalized
  traces `ZInQ.Contrib.CloudB3W11TateTrace.CyclotomicTrace.solution` on the cyclotomic tower gives
  `η^n = 1` for some `n > 0`; on inertia `χ = η`.
- The three inputs, each proved: `unramifiedCyclotomicSplitting_proof` (`Splitting.lean`; local
  class field theory writes `χ = μ η` with `μ` continuous and trivial on inertia and `η` trivial on
  `ker χ_cyc`), `unramifiedPeriod_proof` (`UnramifiedPeriod.lean`; Hilbert 90 over the completed
  maximal unramified extension: an unramified continuous `μ` has a nonzero period in `ℂ_p` over
  `G_L`, built by successive approximation from a Frobenius lift) and `periodInduction_proof`
  (`PeriodInduction.lean`; a period over `G_L` gives a nonzero `x ∈ ℂ_p ⊗_{ℚ_p} L` with
  `(σ ⊗ 1) x = (1 ⊗ η(σ)) x` for all `σ ∈ G_{ℚ_p}`, by a trace-dual-basis sum over `Gal(L/ℚ_p)`).

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Defs.lean` | `CloudB3W11TateTrace.TwistWholeGroup`, Tau Ceti `Unramified.Inertia.Basic` | `IsInertia`, `cpVal`; the statements `UnramifiedCyclotomicSplitting`, `UnramifiedPeriod`, `PeriodInduction`, `SenFiniteInertia` |
| `Assembly.lean` | `Defs` | `cpVal_mul`, `cpVal_ne_zero`, `finite_inertia_of_period`, `senFiniteInertia_of_inputs` |
| `Splitting.lean` | `Defs`, `C8LocAlg` | `UnramCycSplitting.abChar`, `unitChar`, `cycPart`; `unramifiedCyclotomicSplitting_proof` |
| `UnramifiedPeriod.lean` | `Defs`, `UnramRoots.Main` | discreteness of the spans `V_N`, the approximation `UnramifiedPeriodAux.exists_period`; `unramifiedPeriod_proof` |
| `PeriodInduction.lean` | `Defs` | `PeriodInductionAux.casimir`, `eC`, `Fg`, restriction and lifts to `Gal(L/ℚ_p)`; `periodInduction_proof` |
| `SenFiniteInertia.lean` | `Assembly`, `PeriodInduction`, `UnramifiedPeriod`, `Splitting` | `senFiniteInertia_proof` |
| `HodgeTateLocAlg.lean` | `Defs`, `C8LocAlg`, `OneProof.H.TailT`, `AxSenTate`, `TateTwistInvariants`, `CloudB3W11AxCompletion.GaloisAction`, `CloudB3W11Cyclotomic.InfiniteImage`, Tau Ceti cyclotomic `Character` | the twist `AppB.cycTwist` and its weights, `AppB.exists_galois_zeroPeriod`, Artin lifts of units; `conradAppBQp_of_sen` |
| `PropB3.lean` | `Defs`, `ConradBridges`, `CloudB3W11AxCompletion.GaloisAction`, Tau Ceti `Unramified.Inertia.Basic` | `eta_eq_cycPow`, `identityLine_of_period`, `extendCharTo`; `conradPropB3Qp_of_inputs` |
| `../ConradAppB.lean` (umbrella) | `SenFiniteInertia`, `HodgeTateLocAlg`, `PropB3` | `conradAppB_proof` |

## What the results assume

The directory's sources and the umbrella contain no `sorry` and declare no `axiom`.
`conradAppB_proof`, `senFiniteInertia_proof` and the three `_proof` theorems of the inputs take no
hypotheses. `conradAppBQp_of_sen`, `conradPropB3Qp_of_inputs`, `finite_inertia_of_period` and
`senFiniteInertia_of_inputs` take named Props of `Defs.lean` (`SenFiniteInertia`,
`UnramifiedCyclotomicSplitting`, `UnramifiedPeriod`, `PeriodInduction`) as hypotheses, and each of
those Props is proved here. Outside the directory the proofs use the vendored Tau Ceti local Artin
map (`TauCeti.ClassFieldTheory.artinMap`, `TauCeti.ClassFieldTheory.continuous_artinMap`), the
Artin-lift lemmas of `C8LocAlg.lean` (`exists_unit_isArtinLift`, `cyc_of_isArtinLift`), the
Frobenius data of `UnramRoots` (`UnramRootsTask.frobData_exists`, `UnramRootsTask.f1_of_frobData`),
the normalized traces of `CloudB3W11TateTrace`, Tate's two theorems over `ℚ_p`
(`ZInQ.Contrib.CloudB3W11.tateTwistInvariants_proof`, `ZInQ.Contrib.CloudB3W11.axSenTate_proof`)
and `Bridges.conradHTMult_of_identityLine` (`ConradBridges.lean`).

The readings that remain are on the statement side. Both Lean forms are for the base field `ℚ_p`,
not for Conrad's finite `L/ℚ_p`, and read "near `1`" on the subgroups `1 + p^k ℤ_p`. The docstring
of `ConradAppBQp` records its Hodge–Tate hypothesis (`HasHTWeights` with a single weight) as a
consequence of the printed statement through the Serre–Tate inequality, not verbatim, and the
docstring of `ConradPropB3Qp` records its dimension count as a consequence of Conrad's
`ℂ_p ⊗ V ≅ ℂ_p(n)^{[E:ℚ_p]}`. The two definitions use opposite sign conventions;
`HDec.G0Galois.C8Conrad.isLocallyAlgebraic_iff_conrad` (`C8ConradB.lean`) translates the exponent.

`docs/research/conrad-b3.md` records how the leaf `ConradAppB := ConradAppBQp ∧ ConradPropB3Qp`
was set up and how `locAlgExponentEqWeight_of_conradPropB3` consumes Prop. B.3; it concerns the
statement, not this proof, and does not discuss this directory. A separate derivation,
`HDec.G0Galois.C8Conrad.SerreAppB.conradAppB_of_serreIntegerUnits`
(`ConradSerre/ConcreteLocal.lean`), obtains `ConradAppB` from the hypothesis
`HDec.G0Galois.C8Conrad.SerreAppB.LocalArtin.serreA6OnIntegerUnits`; no module under
`ZInQKernel/OneProof/` uses it.

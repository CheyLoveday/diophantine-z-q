# HomFreeFiniteAlgClosedReroute: the T6 branch over fields that embed into `ℂ`

The textbook bundles `OpenTextbookLeaves6` (`ZInQKernel/OneProof/H/TailO.lean`) to
`OpenTextbookLeaves14` (`ZInQKernel/OneProof/H/TailZ46.lean`) carry the field
`homFreeFiniteAlgClosed : ZInQ.Contrib.AVB1.HomFreeFiniteAlgClosed`, Mumford §19 Thm 3 over every
algebraically closed field; the field enters the chain at `OpenTextbookLeaves5`
(`ZInQKernel/OneProof/H/TailN.lean`). It reaches the proof of `ZInQ.SixContactMin` only as
`TextbookLeaves.t6 : PkgI3.HomFreeFinite`, through `t6 := t6_of_algClosed5 t.homFreeFiniteAlgClosed`
in `textbookLeaves4_of_open6` (`TailO.lean`), and every use of T6 on that route is at a field that
embeds into `ℂ`: `ℚ̄`, a number field, or `AlgebraicClosure L'` for `L' ⊆ ℚ̄`. This directory and
its umbrella module `ZInQKernel/Contrib/OneProof/HomFreeFiniteAlgClosedReroute.lean` copy every
declaration of that route that reads T6 or takes a bundle carrying it, with T6 replaced by
`ZInQ.Contrib.OneProof.HomFreeC.HomFreeFiniteC`: for every field `k` with a ring homomorphism
`k →+* ℂ` and abelian varieties `A B : PkgI3.AbVar k`, `Hom(A, B)` is a free, finite `ℤ`-module of
rank at most `4 dim A dim B`, and `tateHomZl ℓ A B` is injective for every prime `ℓ` with
`(ℓ : k) ≠ 0`. `ZInQKernel/Contrib/OneProof/HomFreeFiniteAlgClosed.lean` proves it
(`HomFreeC.homFreeFiniteC`) from the hypotheses `BPAnalytic.Uniformization.UniformizationLeafAll`
and `AvSplit.MumfordTorsionAlgClosed`. The copies end in `HDec.HSyn.sixContactMin_of_open40_hf`,
which serves the generation `ZInQKernel/OneProof/H/TailZ48.lean`: its "Field removed" line names
`homFreeFiniteAlgClosed`, its textbook bundle `OpenTextbookLeaves15` is `OpenTextbookLeaves14`
without that field, and its `sixContactMin_of_open41` is `sixContactMin_of_open40_hf` applied to
`openTextbookLeaves14HF_of_OpenTextbookLeaves15 t`. No leaf is added.

## Main results

In the umbrella module (namespace `HDec.HSyn`, except eight copies that keep their originals'
namespaces: `HDec.G0FibreSimple`, `HDec.G0Galois`, `HDec.HSyn.G0AssembleMod`, `HDec.HSyn.G0Split`
and `HDec.HSyn.SGRFold`):

- `sixContactMin_of_open40_hf (r : OpenResearchLeaves29) (t : OpenTextbookLeaves14HF)
  (l : OpenAddedLeaves20) : ZInQ.SixContactMin` proves `SixContactMin` from the bundles of
  `sixContactMin_of_open40` (`TailZ47.lean`), with `OpenTextbookLeaves14` replaced by
  `OpenTextbookLeaves14HF`.
- `OpenTextbookLeaves14HF` is `OpenTextbookLeaves14` without `homFreeFiniteAlgClosed`. Its fields
  are `mumfordTorsionAlgClosed`, `charPolyIndepOfEllAlgClosed`, `gagaMorphism` and
  `neronSchemeExtensionExists`.
- `openTextbookLeaves13_of_OpenTextbookLeaves14_hf (n : OpenTextbookLeaves14HF)
  (l : OpenAddedLeaves19) : OpenTextbookLeaves13HF` is where T6 is supplied:
  `homFreeFiniteAlgClosed := homFreeFiniteC uniformizationLeafAll_proof n.mumfordTorsionAlgClosed`.
  `poincareComplement` is filled as in `openTextbookLeaves13_of_OpenTextbookLeaves14`
  (`TailZ46.lean`).
- The copied bundles `TextbookLeavesHF` and `OpenTextbookLeaves2HF` to `OpenTextbookLeaves4HF` have
  the field `t6 : HomFreeFiniteC`. `OpenTextbookLeaves6HF` to `OpenTextbookLeaves13HF` keep the
  field name `homFreeFiniteAlgClosed` with type `HomFreeFiniteC`, and `textbookLeaves4_of_open6_hf`
  sets `t6 := t.homFreeFiniteAlgClosed`. There is no `OpenTextbookLeaves5HF`.
- The generation tops `sixContactMin_of_open4_hf`, `sixContactMin_of_open6_hf` to
  `sixContactMin_of_open11_hf` and `sixContactMin_of_open17_hf` to `sixContactMin_of_open39_hf`,
  and the conversions between the HF bundles, are the originals with the HF bundles in place.

In `Consumers.lean`:

- `HFReroute.sigmaQbar : AlgebraicClosure ℚ →+* ℂ`, `HFReroute.sigmaNF K : K →+* ℂ` for a number
  field `K`, and `HFReroute.sigmaAlgClosure σ : AlgebraicClosure K →+* ℂ` extending
  `σ : K →+* ℂ`, all from `IsAlgClosed.lift`. They supply `σ` at the concrete fields.
- The Props with a `σ` binder: `HDec.G0FibreSimple.EndDivisionOfEnd0DivisionHF` and
  `HDec.G0FibreSimple.CentralizerOfMatrixEnd0HF` quantify over fields `k` of characteristic `0`
  with `k →+* ℂ`; `HDec.LTGoodRed.QM.QMSplitCaseRankHF` asks for `Ω →+* ℂ` on the algebraically
  closed `Ω ⊇ k`. `end0Division_of_homFree_hf` (from `HomFreeFiniteC` and
  `G0FibreSimple.MulIsogeny`), `centralizerOfMatrixEnd0_of_homFree_hf` and `qmSplitCaseRank_hf`
  (from `HomFreeFiniteC`) prove them.
- `HDec.G4WeilRes.tateHom_injective_hf`: from `HomFreeFiniteC`, for `σ : k →+* ℂ`, abelian
  varieties `A B` over `k` and a prime `ℓ` with `(ℓ : k) ≠ 0`, `tateHom ℓ A B` is injective.
- `PkgI3.finrank_equivEnd_hf`: from `FaltingsTate`, `TateModuleFree` and `HomFreeFiniteC`, for an
  abelian variety `A` over a number field `K`, `finrank ℚ_[ℓ] (equivEnd A ℓ) = finrank ℤ (End A)`
  (the proof takes `σ = HFReroute.sigmaNF K`).
- The top consumers of T6 (the declarations with no caller in `Consumers.lean`),
  `HDec.FS5NoCM.fibreComTrivialFull_of_leaves_hf''`,
  `HDec.G0FibreSimple.fibreSimple_of_pieces_hf''`, `HDec.G0Galois.g8_g12_hf`,
  `HDec.G0ModField.KernelField.kernelFieldExists_of_split_hf''` and
  `HDec.HSyn.linkedTateLocal_of_leaves3_hf`, take `HomFreeFiniteC` where their originals take
  `PkgI3.HomFreeFinite`, and otherwise the originals' hypotheses. The umbrella calls these five
  and `HDec.G0Galois.g8_g11_hf` (in `afterG7_of3_hf`), which has the same property.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Consumers.lean` | `OneProof.H.TailZ47`, `Contrib.OneProof.HomFreeFiniteAlgClosed` | `HFReroute.sigmaQbar`, `sigmaNF`, `sigmaAlgClosure`; 39 copied declarations (36 theorems, 3 Props), each under a `-- copied from` line naming its original in `HDecomp/` or `OneProof/H/` |
| `../HomFreeFiniteAlgClosedReroute.lean` (umbrella) | `HomFreeFiniteAlgClosedReroute.Consumers` | 96 copied declarations (13 bundle structures, 83 theorems): `TextbookLeavesHF`, `OpenTextbookLeaves2HF` to `OpenTextbookLeaves14HF` (no `5HF`), their conversions, the generation tops up to `sixContactMin_of_open40_hf` |

Both files are generated by a script that their module docstrings name. Neither contains `sorry`
or declares an `axiom`.

Outside the directory (`scratch/` excluded), `Consumers` is imported by the umbrella,
`ZInQKernel/Contrib/OneProof/R5fpCountLeHF.lean` and
`ZInQKernel/Contrib/OneProof/CMBranch/NonCM.lean`; the umbrella is imported by
`ZInQKernel/OneProof/H/TailZ48.lean` only.

## What the results assume and leave open

- **Hypotheses.** The `Consumers` lemmas that read T6 take `HomFreeFiniteC` as a hypothesis,
  together with their originals' other hypotheses. Five of them (`com_int_of_end0_quat_hf`,
  `tateHom_injective_hf`, `four_le_finrank_hf`, `finrank_le_baseChange_hf` and `finrank_end0_hf`)
  also take a ring homomorphism `σ` to `ℂ`, which their originals in `TailC.lean` and
  `TailF.lean` lack. The umbrella's bundles carry it until
  `openTextbookLeaves13_of_OpenTextbookLeaves14_hf`, which takes it from
  `uniformizationLeafAll_proof` and the field `mumfordTorsionAlgClosed` of `OpenTextbookLeaves14HF`.
  `sixContactMin_of_open40_hf` takes the bundles `OpenResearchLeaves29`, `OpenTextbookLeaves14HF`
  and `OpenAddedLeaves20`.
- **Fields without an embedding into `ℂ`.** Mumford §19 Thm 3 over algebraically closed fields
  with no ring homomorphism to `ℂ` (characteristic `p`, or characteristic `0` and transcendence
  degree over `ℚ` above the continuum) is `HomFreeC.HomFreeFiniteAlgClosedNoEmb` in
  `HomFreeFiniteAlgClosed.lean`. Nothing here uses or proves it, and at ef9db7fa5 no module under
  `ZInQKernel/` other than that file names it. The generic Props above are weaker than their
  originals by the `σ` binder and say nothing at fields that do not embed into `ℂ`.
- **Docstrings.** The umbrella's module docstring gives `sixContactMin_of_open38_hf` with
  `OpenTextbookLeaves13HF` as the result and calls that bundle `OpenTextbookLeaves13` without the
  field. In the code, `OpenTextbookLeaves13HF` keeps the field (typed `HomFreeFiniteC`); the field
  is dropped at `OpenTextbookLeaves14HF`, and the module continues to `sixContactMin_of_open40_hf`.
  The `Consumers` docstring counts 37 lemmas; the file has 39 copied declarations.
- **The chain at ef9db7fa5.** `TailZ44.lean` filled `uniformizationLeafAll` by
  `uniformizationLeafAll_proof`, and `TailZ64.lean` removed `mumfordTorsionAlgClosed`
  (`ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof`), so both inputs of
  `homFreeFiniteC` are theorems. At ef9db7fa5, `ZInQ.OneProof.frozenTarget` (`Main.lean`) takes
  the textbook bundle `HDec.HSyn.OpenTextbookLeaves18` (`TailZ73.lean`), which has no fields, and
  `Main.lean` imports `TailZ118.lean`, whose imports pass through `TailZ48.lean` and this
  directory. Later generations go through copies of these declarations: `TailZ49.lean` calls
  `sixContactMin_of_open40_hf_ns` (`OneProof/H/NoSGA3Copy.lean`), and `TailZ50.lean` calls
  `sixContactMin_of_open40_hf_gm` (`OneProof/H/GoodModelIsoCopy.lean`), whose chain calls the
  umbrella's `sixContactMin_of_open11_hf`. `TailZ52.lean` builds the umbrella's
  `OpenTextbookLeaves13HF` directly (`openTextbookLeaves13HF_of_open16_22`, with
  `homFreeFiniteAlgClosed := homFreeFiniteC uniformizationLeafAll_proof t.mumfordTorsionAlgClosed`)
  and enters through `sixContactMin_of_open37_hf_gm` (`GoodModelIsoCopy.lean`). Six modules carry
  `-- copied from` lines naming this directory's files: `NoSGA3Copy.lean`, `GoodModelIsoCopy.lean`,
  `PicZeroCharZeroCopy.lean`, `EichlerBoundCopy.lean` and `D2A6Chain.lean` in `OneProof/H/`, and
  `Contrib/OneProof/NOSNarrow.lean`. `Contrib/OneProof/R5fpCountLeHF.lean` imports `Consumers` and
  builds `FS5NoCM.fibreComTrivialFull_of_leaves_hf'_le` and `fibreComTrivialFull_of_leaves_hf''_le`
  on `comIntOrQuadOrder_of_leaves_hf`; `OneProof/H/C8Chain.lean`, `D2A6Chain.lean` and
  `EichlerBoundCopy.lean` call the second. `Contrib/OneProof/CMBranch/NonCM.lean` imports
  `Consumers` for `EndDivisionOfEnd0DivisionHF`, `CentralizerOfMatrixEnd0HF` and
  `HFReroute.sigmaQbar`.

The research note `docs/research/homfree-proof.md` describes the proof of `HomFreeFiniteC`; its §5
lists the T6 consumers on the route (§5.1) and plans the reroute that this directory carries out
(§5.3).

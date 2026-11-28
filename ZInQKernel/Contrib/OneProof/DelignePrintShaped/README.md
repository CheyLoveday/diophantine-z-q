# DelignePrintShaped: the row `deligneCanonicalModelY3EveryPrint` from print-shaped statements

The row `Y3Hodge.DeligneCanonicalModelY3EveryPrint`
(`ZInQKernel/Contrib/OneProof/Y3HodgePrint.lean`) is Shimura's Main Theorem I for `Y₃` (the
quaternion algebra `B = (2, −3 | ℚ)` of discriminant 6, its maximal order `𝒪`, full level `K₃`),
stated for every witness `(Y, Φ)` of the polarization-free fine moduli problem
`Y3Fix.R1fpPropsAbP`. This directory states, in namespace `DelignePS`, the printed statements the
row is reduced to, plus one labelled GLUE, and proves the row from T2a, T2b and the GLUE W-a. Each
statement is the printed one or weaker, except that T2a's third clause drops "as such" from its
hypothesis, which strengthens it; `Prints.lean` argues that it still follows from the printed proof.

The chain uses the directory in two places.

* `ZInQKernel/OneProof/H/TailZ112.lean` imports `Bridges.lean`. Its structure
  `HDec.HSyn.OpenResearchLeaves84` has the fields `voightQMComplexModuliPrint`,
  `cornutVatsalCMReciprocityPrint` and `fineModuliCanonicalModelGlue`, and
  `HDec.HSyn.openResearchLeaves83_of_OpenResearchLeaves84` fills the field
  `deligneCanonicalModelY3EveryPrint` of `OpenResearchLeaves83` with
  `DelignePS.deligneCanonicalModelY3EveryPrint_of_prints`.
* `ZInQKernel/OneProof/H/TailZ116.lean` imports `DelignePrintShapedMilne/Bridges.lean`, which
  reaches `Assembly.lean` through `DelignePrintShapedMilne/Prints.lean`. Its structure
  `HDec.HSyn.OpenResearchLeaves87` has the fields `voightQMComplexModuliPrint` (type
  `DelignePS.VoightQMComplexModuliPrint`) and `boutotCarayolPolarizationPrint` (type
  `DelignePS.BoutotCarayolPolarizationPrint`) and no W-a field.
  `HDec.HSyn.openResearchLeaves83CMJ_of_OpenResearchLeaves87` fills
  `deligneCanonicalModelY3EveryPrint` with
  `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne` (see the end of the Files section).

## The statements (`Prints.lean`)

| Name | Tag | Source | Content |
|---|---|---|---|
| `VoightQMComplexModuliPrint` | T2a | Voight, *Quaternion Algebras*, GTM 288, §43.6 | every `τ ∈ ℍ` is the period of a complex QM surface; every QM surface with a principal Riemann form of type `μ` has a period; two periods of one surface differ by `γ ∈ 𝒪`, `nrd γ = 1` |
| `CornutVatsalCMReciprocityPrint` | T2b | Cornut–Vatsal, Doc. Math. 10 (2005), §3.1.1, Lemmas 3.7, 3.11 | some smooth curve `M` over `ℚ` with `ψ` satisfying `UnifK3` and `CVReciprocityAt` for some `ε`, `δ` |
| `FineModuliCanonicalModelGlue` | W-a, GLUE | none | every such `(M, ψ)` is isomorphic to every fine-moduli witness `(Y, Φ)`, carrying the moduli point of `[z, g]` to `ψ(z, g)` |
| `BoutotCarayolModuliPrint` | T2c | Boutot–Carayol, Astérisque 196–197, Ch. III §§0–1 | some witness of `Y3Fix.R1fpPropsAbP` whose complex points satisfy `UnifK3` |
| `BoutotCarayolPolarizationPrint` | T2c′ | Boutot–Carayol, Prop. (1.5) | every `P : QML3 ℂ` has a principal Riemann form of type `μ` (`HasPrincipalRiemannMu`) |

The same file defines `HasPrincipalRiemannMu`, `IsQMTorusAt`, `InvModThree`, `UnifK3` and
`CVReciprocityAt`, and the lattice-form moduli description `(ℂ²/Λ_τ, ι_τ, η_w)` of the point
`[z, g]` of `B^× \ (ℍ^± × (B ⊗ 𝔸_f)^× / K₃)`: `IsLevelTorusAt` and `IsLevelPoint`. The docstrings
of T2a, T2b, T2c and T2c′ quote the print with page numbers and list the identifications and the
dropped or changed clauses.

## Main results

All in namespace `DelignePS`; no file of the directory contains `sorry`.

* `deligneCanonicalModelY3EveryPrint_of_prints` (`Bridges.lean`): from T2a, T2b and W-a, proves
  `Y3Hodge.DeligneCanonicalModelY3EveryPrint`. On a witness `(Y, Φ)`, W-a gives `f : Y ≅ M` and the
  map is `Ψ := f⁻¹ ∘ ψ`; onto, fibres and holomorphy come from T2b, the moduli clause at every
  `u ∈ 𝒪̂^×` from T2a, the reciprocity law from Lemma 3.11 through `recip_kernel_of_cv`.
* `moduli_clauses_of_prints` (`Assembly.lean`): from T2a, T2c′ and `ZInQ.HomLattice.GAGAMorphism`,
  for every `Y` over `Spec ℚ` with moduli bijections `Φ : PtEquiv Y`, there is
  `Ψ : HPM → BAQˣ → (fieldPt ℂ ⟶ Y)` that is onto, has fibres exactly the `DCRelPM` classes (both
  directions), sends `[z, g]` to the class of each of its moduli objects, satisfies the moduli
  clause in the print's `H₁` form (`Y3Hodge.IsHodgeH1Print`) at `g = 1`, and satisfies
  `Y3Hodge.ModuliAtUnitsHP`. No GLUE is used.
* `moduli_clauses_of_print` (`Bridges.lean`): the same conclusion from T2a, `LevelOnto` and
  `LevelClassification`.
* `levelOnto_of` (`LevelOnto.lean`): T2a and T2c′ give `LevelOnto`, i.e. every `P : QML3 ℂ`
  satisfies `IsLevelPoint P z g` for some `[z, g]`.
* `levelClassification_of` (`LevelClass.lean`): `ZInQ.HomLattice.GAGAMorphism` gives
  `LevelClassification`: for moduli objects `P`, `P'` of `[z, g]`, `[z', g']`,
  `M3.mk P = M3.mk P' ↔ DCRelPM z g z' g'`. It goes through `levelClassification_of_corr`,
  which takes `ZInQ.HomUnify.HomLatticeCorr`, and `AvSplit.Final.h69` with the proved
  `uniformizationLeafAll_proof`.
* `moduli_map_eq_of_glue` (`Assembly.lean`): from T2a, if `ψ` and `f : Y ≅ M` satisfy W-a's
  conclusion and `Ψ` sends every point to the class of its moduli object, then
  `ψ z g = Ψ z g ≫ f.hom`.
* `recip_kernel_of_cv` (`Bridges.lean`): `CVReciprocityAt M ψ ε δ` (geometric normalization) gives
  the reciprocity law for the kernel's `ArtinCondC` (arithmetic normalization) with exponent `−ε`.
* `exists_levelPoint` (`Bridges.lean`): from T2a, every `[z, g]` has a moduli object.
  `exists_levelPoint_unit`: from T2a, for `τ ∈ ℍ` and `u ∈ 𝒪̂^×` the point `[τ, u]` has a moduli
  object `P` with `Y3Hodge.IsHodgeH1Print P τ`.
* Without print-shaped hypotheses: `levelObj` with `isLevelTorusAt_levelObj` and `etaW_eq_zero_iff`
  (on a presentation `(A, ι) ≅ (ℂ²/Λ_τ, ι_τ)`, the points `η_w(a) = Φu(ℓ_τ(a w)/3)` form a full
  level-3 structure when `w u ∈ 1 + 3𝒪̂` with `u ∈ 𝒪̂^×`), `exists_invModThree`, `exists_unit_rep`,
  and `dcRelPM_refl`, `dcRelPM_symm`, `dcRelPM_trans`.
* `y3FineModuliAbP_of_boutotCarayol` (`Bridges.lean`): T2c gives `Y3Fix.Y3FineModuliAbP`.

## Files

| File | Imports | Content |
|---|---|---|
| `Prints.lean` | `Y3HodgePrint` | T2a, T2b, W-a, T2c, T2c′; `HasPrincipalRiemannMu`, `IsQMTorusAt`, `InvModThree`, `IsLevelTorusAt`, `IsLevelPoint`, `UnifK3`, `CVReciprocityAt` |
| `Bridges.lean` | `Prints` | `DCRelPM` facts, `w ≡ u⁻¹ (mod 3)` (`exists_invModThree`), the level marking, `LevelOnto`, `LevelClassification`, `moduli_clauses_of_print`, `recip_kernel_of_cv`, the discharge, T2c to `Y3FineModuliAbP` |
| `LevelOnto.lean` | `Bridges` | the idempotent of `ℤ̂` at 3, the adelic unit `u` with `w u ∈ 1 + 3𝒪̂` (in `DelignePS.LevelOntoAux`), `exists_invModThree_of_injective`, `exists_isLevelTorusAt`, `levelOnto_of` |
| `LevelClass.lean` | `Bridges` | isomorphisms of moduli objects as scalars (`LevelClass.lift_scalar_of_iso`), both directions of the fibre statement, `levelClassification_of` |
| `Assembly.lean` | `LevelOnto`, `LevelClass` | `moduli_clauses_of_prints`, `moduli_map_eq_of_glue` |

`ZInQKernel/Contrib/OneProof/DelignePrintShapedMilne/Prints.lean` imports `Assembly`, and
`DelignePrintShapedMilne/Bridges.lean` applies `moduli_clauses_of_prints` in a second reduction of
the row, `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne`, without W-a. Its hypotheses
are T2a, T2c′, `DelignePSMilne.BoutotCarayolRepresentabilityPrint` (T2c″, Boutot–Carayol 1.4),
`DelignePSMilne.MilneShimuraFamilyPrint` (M1, labelled a consequence of printed statements of Milne,
not a print) and `DelignePSMilne.MilneCanonicalModelPrint` (M2, Milne §14).

## What is assumed and what is open

* **The discharge assumes T2a, T2b and W-a.** These are the three hypotheses of
  `deligneCanonicalModelY3EveryPrint_of_prints`, and the three fields that
  `HDec.HSyn.OpenResearchLeaves84` has in place of `deligneCanonicalModelY3EveryPrint`.
* **W-a is a GLUE.** No printed statement read for the row makes this comparison: it combines the
  identification of the fine moduli `ℚ`-scheme at `K₃` with Shimura's canonical model and a
  uniqueness of canonical models applied at level `K₃` alone. Boutot–Carayol describe both
  `ℚ`-structures on `S_U` without comparing them.
* **Holomorphy and reciprocity without W-a** are not proved in this directory.
  `moduli_clauses_of_prints` gives the other clauses of the row without GLUE, but T2c's holomorphic
  uniformization is not identified with the moduli map. The Milne companion obtains them from M1
  and M2 instead.
* **`GAGAMorphism` is a hypothesis** of `moduli_clauses_of_prints` and `levelClassification_of`. The
  Milne companion supplies it with `ZInQ.Contrib.OneProof.GAGAMorphism.gagaMorphism_proof`.
* **Readings in the print-shaped statements.** A principal polarization over `ℂ` is read as a
  Riemann form on a uniformization (`HasPrincipalRiemannMu`): for T2a this is Voight's own notion,
  for T2c′ the passage from an algebraic polarization goes through Appell–Humbert (background). A
  complex abelian surface is read as a `PkgI3.AbVar ℂ` of dimension 2, with Riemann's criterion and
  GAGA as background. T2a drops the polarization `E_τ` in clause 1 and "as such" in the conclusion
  of clause 2 (weaker); clause 3 drops "as such" in its hypothesis (stronger), and `Prints.lean`
  derives it from the printed injectivity proof, which uses no polarization. T2b leaves `ε` and `δ`
  existential and drops CM points in `ℍ⁻`, "compact", the bijectivity in Lemma 3.7, the field of
  definition `K^ab` and all levels other than `K₃`; the identification of `X` with `ℍ^±` for
  `ε = −1` is not printed. T2c reads representability only through `R1fpPropsAbP`, and the level
  structure `ν` as the kernel's `LevelPrint` (background). The Boutot–Carayol article appears in a
  seminar volume; T2c′'s principality is proved there in sketch.

Research notes: `docs/research/deligne-print-shaped.md` (the statements, which statement supplies
which clause of the row, the GLUE W-a, and the module table) and
`docs/research/y3-adversarial-readings.md` §12 (the readings of T2a, T2b, T2c and T2c′, and the
copies of the sources read for them).

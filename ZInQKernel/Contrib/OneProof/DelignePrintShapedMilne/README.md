# DelignePrintShapedMilne: the Deligne row from Milne's existence argument

This directory proves `Y3Hodge.DeligneCanonicalModelY3EveryPrint`
(`ZInQKernel/Contrib/OneProof/Y3HodgePrint.lean`, §7) from five Props, by Milne's existence
argument for canonical models (J. S. Milne, *Introduction to Shimura varieties*, Clay Math. Proc. 4
(2005), §14). Four of them are print-shaped statements; the fifth, M1, is a consequence of printed
statements (see below). `Y3Hodge.DeligneCanonicalModelY3EveryPrint` asks, for every witness
`(Y, Φ)` of the fine-moduli clause list `Y3Fix.R1fpPropsAbP`, for a map
`Ψ : ℍ^± × (B ⊗ 𝔸_f)^× → Y(ℂ)` that is onto, has the double cosets `Y3Hodge.DCRelPM` as
fibres, is holomorphic in `τ ∈ ℍ` for every `g`, satisfies the moduli clause in the print's `H₁`
form at `g = 1` and at every `u ∈ 𝒪̂^×`, and satisfies the reciprocity law at CM points of `ℍ`
for some conventions `ε`, `δ`. No comparison statement is used: holomorphy comes from a family of
abelian surfaces over the complex Shimura curve together with representability over `ℚ`, and
reciprocity from Milne's criterion for a model to be canonical. The sibling route
`DelignePrintShaped/` (`DelignePS.deligneCanonicalModelY3EveryPrint_of_prints`) gets these two
clauses from Cornut–Vatsal (T2b, `DelignePS.CornutVatsalCMReciprocityPrint`) and the statement W-a
(`DelignePS.FineModuliCanonicalModelGlue`) instead.

The chain uses it. In `ZInQKernel/OneProof/H/TailZ116.lean`,
`HDec.HSyn.openResearchLeaves83CMJ_of_OpenResearchLeaves87` fills the field
`deligneCanonicalModelY3EveryPrint` of `HDec.HSyn.OpenResearchLeaves83CMJ` with
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne`, applied to the fields
`voightQMComplexModuliPrint`, `boutotCarayolPolarizationPrint`,
`boutotCarayolRepresentabilityPrint`, `milneShimuraFamilyPrint` and `milneCanonicalModelPrint` of
`HDec.HSyn.OpenResearchLeaves87`. `TailZ118.lean` replaces the third and fourth of these by their
consequence `moduliMapHolomorphic`; on its route,
`HDec.HSyn.openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk_h` (`ModuliHolReroute/Chain1.lean`)
fills the field with `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol` (`ModuliHol.lean`).

## Main results

The declarations of `Bridges.lean`, `Prints.lean` and `ModuliHol.lean` are in namespace
`DelignePSMilne`; those of
`Datum.lean` and `Freeness.lean` are in `DelignePSMilne.Datum` and `DelignePSMilne.Freeness`. No
file of the directory contains `sorry` or an `axiom` declaration.

* `deligneCanonicalModelY3EveryPrint_of_milne` (`Bridges.lean`): from
  `DelignePS.VoightQMComplexModuliPrint` (T2a), `DelignePS.BoutotCarayolPolarizationPrint` (T2c′),
  `BoutotCarayolRepresentabilityPrint` (T2c″), `MilneShimuraFamilyPrint` (M1) and
  `MilneCanonicalModelPrint` (M2), `Y3Hodge.DeligneCanonicalModelY3EveryPrint`. On a witness,
  `Ψ` is the moduli map given by `DelignePS.moduli_clauses_of_prints`, applied to T2a, T2c′ and
  the proved `ZInQ.Contrib.OneProof.GAGAMorphism.gagaMorphism_proof`; it is holomorphic by
  `holFamily_of_prints`, and `agree_of_witness` gives M2's hypothesis on `Aut(ℂ)`. M2 gives the
  reciprocity law with some `ε, δ`, and `DelignePS.recip_kernel_of_cv` turns it into the row's
  clause with `-ε`.
* `compare_iso_P`: two witnesses `(Y, Φ)`, `(Y', Φ')` of `Y3Fix.R1fpPropsAbP` are isomorphic over
  `ℚ` by some `g : Y' ≅ Y` with `Φ' K y = Φ K (y ≫ g.hom)` for every field `K` over `ℚ` and every
  `y : fieldPt K ⟶ Y'`. `phi_part_P` is the one-sided step: if `Y3Fix.R1univAbPropsP Y Φ` and
  `Y3Fix.R1fpPropsAbP Y' Φ'`, some morphism `g : Y' ⟶ Y` (not asserted to be an isomorphism)
  satisfies `Φ' K y = Φ K (y ≫ g)`.
* `mk_eq_of_isBaseChangeOf`: two base changes `Q`, `Q'` of one `P : QML3 K` along one
  `f : K →+* L` (`IsBaseChangeOf f P Q`, `IsBaseChangeOf f P Q'`) have `M3.mk Q = M3.mk Q'`.
* `holFamily_of_prints`: assuming T2c″ and M1, for every witness `(Y, Φ)` and every
  `Ψ` with `Φ ℂ (Ψ z g) = M3.mk P` whenever `DelignePS.IsLevelPoint P z g`, the map
  `τ ↦ Ψ(τ, g)` on `ℍ` is holomorphic (`ShimuraSplit.IsHolFamily`) for every `g`.
* `agree_of_witness`: for a witness and such a `Ψ`, if `P` is a moduli object of `[z, g]`, `Q` one
  of `[z', g']`, and `Q` is a base change of `P` along `σ : ℂ ≃+* ℂ`, then
  `galPt σ (Ψ z g) = Ψ z' g'`. This is the hypothesis of M2 on the action of `Aut(ℂ)`.
* `ModuliHol.lean`: the Prop `ModuliMapHolomorphic` says that for every witness `(Y, Φ)` and every
  `Ψ` as in `holFamily_of_prints`, the map `τ ↦ Ψ(τ, g)` is holomorphic for every `g`. T2c″ and M1
  together imply it (`moduliMapHolomorphic_of_prints`, by `holFamily_of_prints`).
  `deligneCanonicalModelY3EveryPrint_of_hol` derives `Y3Hodge.DeligneCanonicalModelY3EveryPrint`
  from T2a, T2c′, `ModuliMapHolomorphic` and M2, and
  `deligneCanonicalModelY3EveryPrint_of_milne_hol` recovers the discharge from the five Props
  through it.
* `Datum.lean` (namespace `DelignePSMilne.Datum`), for `B = (2, -3)_ℚ` (`LeafQM.B`), its embedding
  `ι = BPAnalytic.QM.iota : B → M₂(ℝ)`, the involution `x* = RvQMPolar.dag x = μ⁻¹ x̄ μ` with
  `μ = 2j + ij`, and `S = Sd = diag(2 - √2, 6 + 3√2)`:
  * `iota_eq` gives the entries of `ι(x)`; `trace_iota`: `tr ι(x) = 2 re(x)`;
    `exists_rat_trace_iota`: this trace is rational.
  * `Sd_transpose`, `Sd_posDef`: `S` is symmetric positive definite; `Sd_eq_J_mul_iota_mu`:
    `S = J ι(μ)` with `J = !![0, 1; -1, 0]`.
  * `Sd_mul_iota_dag`: `S ι(x*) = ι(x)ᵀ S` for every `x ∈ B` (type C);
    `Sd_mul_iota_dagO` is the same on `𝒪` with `Y3Hodge.dagO`, `Sd_mul_iota_conj` with `μ⁻¹ x̄ μ`
    written out.
  * `dag_mul_self_re`: for `x = a + b i + c j + d k`, `re(x* x) = a² + 2b² + (3c - 4d)² + 2d²`;
    for `x ≠ 0`, `dag_mul_self_re_pos`, `trd_dag_mul_self_pos` and `trace_iota_dag_mul_self_pos`
    give `re(x* x) > 0`, `trd(x* x) > 0` and `tr ι(x* x) > 0`.
* `Freeness.lean` (namespace `DelignePSMilne.Freeness`):
  * `stabilizer_trivial`: for `z : Y3Hodge.HPM`, `g` a unit of `ShimuraCFT.BAQ` and
    `γ : LeafQM.B` with `nrd γ ≠ 0`, if `ι(γ)` fixes `z`
    (`Y3Hodge.mobPM (RayClassCFT.iotaGL γ hγ) z = z`) and
    `g = γ g k` for some `k ∈ ShimuraCFT.K3Q`, then `γ = 1`. So `B^×` acts freely on
    `ℍ^± × (B ⊗ 𝔸_f)^× / K₃`.
  * `integrality`: under `nrd γ ≠ 0`, `k ∈ K3Q` and `g = γ g k`, `nrd γ = ±1` and
    `nrd(γ - 1) = 9m` for some integer `m`.
  * `fixed_point_eqs`: if `M = (a b; c d)` in `GL₂(ℝ)` fixes `z = x + iy`, `y ≠ 0`, then
    `a - d = 2cx` and `b = -c(x² + y²)`. `exists_int_of_mem`: a rational in `ℤ̂` is an integer.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Datum.lean` | `Y3HodgePrint` | the PEL datum `(B, *, V = B, ψ)`: traces, type C, positivity of `*` |
| `Freeness.lean` | `Datum` | freeness of the action of `B^×` at level `K₃` |
| `Prints.lean` | `DelignePrintShaped.Assembly` | the Props M1, T2c″, M2 with prints, identifications, dropped clauses |
| `Bridges.lean` | `Prints`, `GAGAMorphism` | `compare_iso_P`, base change, holomorphy, `Aut(ℂ)`, the discharge |
| `ModuliHol.lean` | `Bridges` | `ModuliMapHolomorphic`, `moduliMapHolomorphic_of_prints`, `deligneCanonicalModelY3EveryPrint_of_hol`, `deligneCanonicalModelY3EveryPrint_of_milne_hol` |
| `HolInversion.lean` | none (Mathlib only) | inversion of injective holomorphic maps: open mapping (`isOpen_image`), holomorphic inverse (`differentiableAt_invFunOn`, `deriv_ne_zero`), the one-variable statements `biholomorphic_onto_image` and `exists_inverse`, and on one-dimensional complex manifolds `range_mem_nhds_and_mdifferentiableAt` and `exists_homeomorph_of_bijective` |

`Datum.lean` and `Freeness.lean` are not imported by `Prints.lean`, `Bridges.lean` or any module
outside the directory. `HolInversion.lean` (namespace `DelignePSMilne.HolInversion`) proves that a
bijective holomorphic map of one-dimensional complex manifolds is biholomorphic; only
`ZInQKernel/Contrib/AllContrib.lean` imports it.
`ModuliHol.lean` is imported by `ZInQKernel/Contrib/AllContrib.lean`, by
`ModuliHolReroute/Chain1.lean`, a copy of the top of the chain in which the one field
`moduliMapHolomorphic` replaces `boutotCarayolRepresentabilityPrint` and `milneShimuraFamilyPrint`,
and by `ZInQKernel/OneProof/H/TailZ118.lean`, which puts that copy on the route. The docstring of
`MilneCanonicalModelPrint` cites `DelignePSMilne.Datum.exists_rat_trace_iota` for `E(G, X) = ℚ`, and
`Freeness.lean` proves the freeness behind step 2 of the derivation listed in the docstring of
`MilneShimuraFamilyPrint`.

## What is assumed

The discharge takes five hypotheses, all Props: T2a and T2c′ (`DelignePrintShaped/Prints.lean`)
and the three defined in `Prints.lean`:

* `MilneShimuraFamilyPrint` (M1): a proper smooth curve `T` over `ℂ`, a family `𝒜` over `T`
  (`Y3Fix.QMAbSchemeP`) and `ψ : ℍ^± × (B ⊗ 𝔸_f)^× → T(ℂ)`, onto and holomorphic in `τ` for every
  `g`, whose fibre at `ψ(z, g)` is a moduli object of `[z, g]`. Its docstring calls it a consequence
  of printed statements (Milne, Thm 3.12, Prop. 3.8, Thm 6.8, Thm 14.8 as applied on p. 354;
  Deligne, *Théorie de Hodge II*, 4.4.3), not a direct instance of one, and lists six derived
  steps: properness, smoothness at `K₃`, the PEL case from the Siegel outline, the `𝒪`-action, the
  level-3 sections, and the fibre clause. Of these, only the reduction in step 6 is used as a Lean
  theorem (`DelignePS.exists_unit_rep`); steps 1 to 5 are argued in the docstring.
  `DelignePSMilne.Freeness.stabilizer_trivial` proves the freeness of step 2 separately; nothing
  imports it, and M1 stays a hypothesis.
* `BoutotCarayolRepresentabilityPrint` (T2c″): some `(S, Φ_S)` satisfies `Y3Fix.R1fpPropsAbP`, and
  every family `𝒜` over a proper smooth curve `T` over `ℂ` whose fibres at the `ℂ`-points are
  objects has a map `F : T → S` over `ℚ` such that `Φ_S(F ∘ s)` is the class of the fibre of `𝒜`
  at every `ℂ`-point `s` (Boutot–Carayol, Astérisque 196–197 (1991), III 1.4, p. 129).
* `MilneCanonicalModelPrint` (M2): a proper smooth curve `M` over `ℚ` with `ψ` satisfying
  `DelignePS.UnifK3`, on which `Aut(ℂ)` acts as on the moduli objects, satisfies
  `DelignePS.CVReciprocityAt M ψ ε δ` for some `ε, δ` (Milne, §14, PEL paragraph, pp. 354–355,
  with Def. 12.8). The PEL paragraph is itself an outline. The identifications from the print to
  the Lean form (the model through Chow and Cor. 3.16, `E(G, X) = ℚ`, the dictionary between
  Milne's quadruples and the kernel's moduli objects, the special pairs and the sign) are stated in
  the docstring, not proved, except three steps with a Lean name: the rationality of the traces
  behind `E(G, X) = ℚ` (`DelignePSMilne.Datum.exists_rat_trace_iota`), the rigidity step
  (`mk_eq_of_isBaseChangeOf`) and the non-vacuity of the moduli objects
  (`DelignePS.exists_unit_rep`, and `DelignePS.exists_levelPoint` from T2a).

Each of the three docstrings lists the clauses of the print it drops: for M1 the polarization of
the family, the fibres of `ψ` (only onto is kept), the compactification and the uniqueness of the
algebraic structure, and other levels; for T2c″ representability beyond field points and
`ℂ`-points of families over proper smooth curves over `ℚ` and `ℂ`, the uniqueness of the
classifying map, the integral model and other levels; for M2 the coordinates in `E(x)^ab`, special
points in `ℍ⁻`, the particular `(ε, δ)`, and models at other levels and of the whole system.

The readings of M1, M2 and T2c″ against the printed pages, with the list of M1's derived steps,
are in `docs/research/y3-adversarial-readings.md`, section 13.

# JavanpeykarDict: `JavanpeykarBound` from Javanpeykar's Theorem 1.1.1 and Stichtenoth's theorem

This directory serves the bundle field `javanpeykarBound : ZInQ.HeightSplit.JavanpeykarBound`.
The Prop is stated in `ZInQKernel/OneProof/H/TailY.lean`, and the generation
`ZInQKernel/OneProof/H/TailZ4.lean` puts the field in its bundle `HDec.HSyn.OpenResearchLeaves8`
in place of `r18`. The statement: for a curve `X` over a number field `K`
(`LeafModCurves.IsCurve`, integral, with a `K`-point `P₀`), a kernel Jacobian `J` of `X`
(`LeafModCurves.IsJacobian`, an Albanese predicate) with `J.dim = g ≥ 1`, a Belyi function
`t ∈ K(X)` over `K` (`LeafModCurves.IsBelyiFunction`) of degree `d = [K(X) : K(t)] > 0` and a
published stable height `x` of `J` (`ZInQ.HeightSplit.IsStableFaltingsHeight`), it gives
`x ≤ ZInQ.LeafPush2.javanpeykarBound g d = 13·10⁶ · g · d⁵`. Javanpeykar's Theorem 1.1.1 (Algebra
Number Theory 8 (2014), p. 90) states this bound for a curve over `ℚ̄`, in terms of `Jac(X)`, the
genus and the least degree of a Belyi map. The directory treats the three dictionary steps between
the two statements: the kernel's Jacobian against the degree-zero Picard scheme, `dim J` against
the genus of `X_ℚ̄`, and a `K`-rational Belyi function against a Belyi function over `ℚ̄`. It proves
the first two outright, and the third from the leaf `ConstantFieldExtensionUnramified`
(Stichtenoth's theorem that a constant field extension is unramified). The umbrella
`ZInQKernel/Contrib/OneProof/JavanpeykarDict.lean` derives the field from two leaves in printed
form, `JavanpeykarPrinted` and `ConstantFieldExtensionUnramified`.

## Main results

All declarations are in the namespace `JavanpeykarDict`. The sources contain no `sorry` and declare
no `axiom`.

- `javanpeykarBound_of_printed_stichtenoth` (`JavanpeykarDict.lean`): `JavanpeykarPrinted →
  ConstantFieldExtensionUnramified → ZInQ.HeightSplit.JavanpeykarBound`. It applies
  `javanpeykarBound_of_printed` to `belyiBaseChange_of_unramified`.
- `javanpeykarBound_of_printed` (`Basic.lean`): `JavanpeykarPrinted → BelyiBaseChange →
  ZInQ.HeightSplit.JavanpeykarBound`. From the field's data it takes the vendored `Pic⁰`
  representative `V` (`exists_abelianVariety_picardDegreeZero`), moves the height from `J` to
  `ofVendored V`, identifies `g` with `genusBar X`, passes `t` to `ℚ̄` with `BelyiBaseChange` and
  applies `JavanpeykarPrinted`.
- `isStableFaltingsHeight_of_iso` (`Basic.lean`): for kernel abelian varieties `J`, `J'` and an
  isomorphism `e : J.X ≅ J'.X` with `IsMonHom e.hom`, `IsStableFaltingsHeight J x` implies
  `IsStableFaltingsHeight J' x`. Group models and metrized models of `J_L` become those of `J'_L`
  through the base change `bcIso e` (`transport`, `transportM`), with the same height
  (`height_transport`), Néron property (`isNeronModel_transport`) and semistability
  (`isSemistable_transport`).
- `abVarIso_picZero_of_isJacobian` (`Basic.lean`, copied from
  `ZInQKernel/Contrib/OneProof/R16IsJ1Dict.lean`): for `IsCurve X`, `IsJacobian X P₀ J aj` and a
  vendored abelian variety `V` representing `picardFunctorDegree X.hom 0` with
  `PicardTensorCompatible`, there is an isomorphism `e : J.X ≅ (ofVendored V).X` with
  `IsMonHom e.hom`. It rests on `isJacobian_picZero`: under the same hypotheses on `X` and `V`, the
  Abel–Jacobi map makes `ofVendored V` a kernel Jacobian of `X`, by the vendored Albanese property
  of the Abel–Jacobi map.
- `dim_eq_genusK` and `genusBar_eq` (`Basic.lean`): for `IsCurve X` and `IsJacobian X P₀ J aj`,
  `J.dim = genusK X`, the arithmetic genus `dim_K H¹(X, 𝒪_X)`; for `IsCurve X`,
  `genusBar X = genusK X`, where `genusBar X` is the arithmetic genus of
  `baseChangeCurve X (AlgebraicClosure K)` (vendored `Scheme.arithmeticGenus_pullback`).
- `functionField_baseChange` (`FunctionField.lean`): for `X` integral over `K`, `X_L` integral and
  `L/K` algebraic, some `K`-algebra map `ι : K(X) → L(X_L)` makes
  `Algebra.TensorProduct.productMap ι (L → L(X_L))` bijective, so `L(X_L) ≅ K(X) ⊗_K L`.
- `belyiBaseChange_of_unramified` (`FunctionField.lean`): `ConstantFieldExtensionUnramified →
  BelyiBaseChange`.
- `isBelyiFunction_baseChange` (`BelyiAlgebra.lean`): given `ConstantFieldExtensionUnramified`, for
  `char K = 0`, `L` algebraically closed and algebraic over `K`, and `ι : F →ₐ[K] FL` with
  `F ⊗_K L → FL` bijective, a Belyi function `t` of `F` over `K` (`LeafModCurves.IsBelyiFunction`)
  with `[F : K⟮t⟯] = d > 0` gives the Belyi function `ι t` of `FL` over `L` with
  `[FL : L⟮ι t⟯] = d`. Its parts: `transcendental_ι`; `belyi_unram`, the ramification clause, which
  takes the `e = 1` property of the places of `FL` over `F` as a hypothesis; and `finrank_adjoin_eq`
  (`[FL : L⟮ι t⟯] = [F : K⟮t⟯]` for `F ⊗_K L → FL` bijective, `L/K` algebraic and `F/K⟮t⟯`
  finite).
- `productMap_bijective_of_fraction` (`BelyiAlgebra.lean`): for a domain `A` and a bijective
  `K`-algebra map `β : A ⊗_K L → B`, with `L/K` algebraic, and `K`-algebra maps
  `ι : Frac(A) → Frac(B)` and `s : L → Frac(B)` that agree with `β` on `A` and on `L` (`hι`, `hs`),
  `Algebra.TensorProduct.productMap ι s : Frac(A) ⊗_K L → Frac(B)` is bijective.

`BelyiBaseChange` (`Basic.lean`) is the statement of step three: for a curve `X` over a number field
`K`, integral, and a Belyi function `t ∈ K(X)` over `K` of degree `d > 0`, `X_ℚ̄` is integral and
some `t' ∈ ℚ̄(X_ℚ̄)` is a Belyi function over `ℚ̄` of degree `d`.

## Files

Module names in the table drop the prefix `ZInQKernel.`; `Basic`, `BelyiAlgebra` and
`FunctionField` stand for the modules `ZInQKernel.Contrib.OneProof.JavanpeykarDict.…` of this
directory. Mathlib imports are not listed.

| File | Imports inside the tree | Content |
|---|---|---|
| `Basic.lean` | `OneProof.H.TailY`, `Contrib.CloudW07JacobiansCurves.JacobianExists`, `Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.FieldExtension`, `Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Curve.Dimension` | §1 `bcIso`, `transport`, `transportM`, `isStableFaltingsHeight_of_iso`; §2 `ofVendored`, `isJacobian_picZero`, `abVarIso_picZero_of_isJacobian`; §3 `baseChangeCurve`, `genusK`, `genusBar`, `genusBar_eq`, `dim_eq_genusK`; §4 the leaf `JavanpeykarPrinted`, `BelyiBaseChange`, `javanpeykarBound_of_printed` |
| `BelyiAlgebra.lean` | `HDecomp.ModCurves.Leaves` | `productMap_bijective_of_fraction`; `belyi_unram`; `Lr`, `finrank_adjoin_eq`, `transcendental_ι`; the leaf `ConstantFieldExtensionUnramified`; `isBelyiFunction_baseChange` |
| `FunctionField.lean` | `Basic`, `BelyiAlgebra` | `pr : X_L → X`, `isPullback_pr`, `pr_genericPoint`, `ffMap`, `ffStructMap_eq`, `functionField_baseChange`, `belyiBaseChange_of_unramified` |
| `../JavanpeykarDict.lean` (umbrella) | `Basic`, `BelyiAlgebra`, `FunctionField` | `javanpeykarBound_of_printed_stichtenoth` |

## Leaves and readings

- `JavanpeykarPrinted` (`Basic.lean`): Javanpeykar, *Polynomial bounds for Arakelov invariants of
  Belyi curves*, Thm 1.1.1, stated at `X = X₀ ×_K ℚ̄` with `ℚ̄ = AlgebraicClosure K` and `X₀` a
  curve over a number field `K`. For `V` representing `Pic⁰_{X₀/K}` with the tensor-product group
  law, `1 ≤ genusBar X₀`, `X_ℚ̄` integral, `t` a Belyi function of `ℚ̄(X_ℚ̄)` over `ℚ̄` with
  `d = [ℚ̄(X_ℚ̄) : ℚ̄(t)] > 0`, and `IsStableFaltingsHeight (ofVendored V) x`, it gives
  `x ≤ javanpeykarBound (genusBar X₀) d`. Its docstring records the readings: `V_ℚ̄` is `Jac(X)`
  because the Picard functor commutes with base change; the stable height of an abelian variety
  over `ℚ̄` is read on its model `V` over `K`; a Belyi map is taken in function-field form
  (Hartshorne I.6, number marked UNVERIFIED), so `deg_B(X) ≤ d`; the normalization is Faltings'.
  The height is the kernel's `IsStableFaltingsHeight`.
- `ConstantFieldExtensionUnramified` (`BelyiAlgebra.lean`): Stichtenoth, *Algebraic Function Fields
  and Codes*, 2nd ed., GTM 254 (2009), Thm 3.6.3(a); the docstring marks the theorem number
  UNVERIFIED and not read. For `char K = 0`, `L/K` algebraic, `F/K⟮t⟯` finite for some
  transcendental `t`, `ι : F →ₐ[K] FL` with `F ⊗_K L → FL` bijective, a valuation subring `w` of
  `FL` containing `L`, and `π` generating the maximal ideal of `w ∩ F`, every element of the
  maximal ideal of `w` is `ι π · y` for some `y ∈ w`. It does not assume that `K` is the full
  constant field of `F`. `JavanpeykarFix.ConstantFieldExtensionUnramifiedFull`
  (`JavanpeykarFix/Basic.lean`) restates the leaf with that hypothesis, and
  `JavanpeykarFix.fullConstantField_of_bijective` proves the hypothesis when `L` is algebraically
  closed and `F ⊗_K L → FL` is bijective.

The research note `docs/research/javanpeykar-dict.md` describes this directory: the statements, the
proof of each step, and the readings of both leaves. `docs/research/javanpeykar-fix.md` and
`docs/research/javanpeykar-rebase.md` describe the restatements built on its glue.

## How the chain uses it

No Lean declaration under `ZInQKernel/` outside this directory and its umbrella uses
`JavanpeykarDict.javanpeykarBound_of_printed`,
`JavanpeykarDict.javanpeykarBound_of_printed_stichtenoth`, `JavanpeykarDict.JavanpeykarPrinted` or
`JavanpeykarDict.ConstantFieldExtensionUnramified`
(`ZInQ.HeightDict` and `ZInQ.HeightFix` declare separate theorems with the short name
`javanpeykarBound_of_printed`, and `JavanpeykarFix.lean` mentions `JavanpeykarPrinted` only in its
docstring). Outside this directory, the three files are imported only by the umbrella, and the only
module under `ZInQKernel/` that imports the umbrella is
`ZInQKernel/Contrib/OneProof/JavanpeykarFix/Basic.lean`. It reuses the glue:
`JavanpeykarFix.isBelyiFunction_baseChange_full` calls `transcendental_ι`, `belyi_unram` and
`finrank_adjoin_eq`; `JavanpeykarFix.belyiBaseChange_of_full` proves this directory's
`BelyiBaseChange` with `functionField_baseChange`; and `JavanpeykarFix.javanpeykarBound_of_map`
calls `abVarIso_picZero_of_isJacobian`, `isStableFaltingsHeight_of_iso`, `dim_eq_genusK` and
`genusBar_eq`. `ZInQKernel/Contrib/OneProof/JavanpeykarRebase.lean` imports `JavanpeykarFix` and
calls the same four Jacobian and genus lemmas, with `JavanpeykarFix.belyiBaseChange_of_full`, in
`JavanpeykarRebase.javanpeykarBound_of_printed_rebase`.

The generation `ZInQKernel/OneProof/H/TailZ62.lean` imports `JavanpeykarRebase` and removes the
field `javanpeykarBound`, filled by `JavanpeykarRebase.javanpeykarBound_of_printed_rebase_final`.
It adds the leaves `javanpeykarPrintedMapHF` and `constantFieldExtensionUnramifiedFinite`; the
type of the first, `JavanpeykarRebase.JavanpeykarPrintedMap`, is stated with this directory's
`baseChangeCurve`, `genusBar` and `ofVendored`. Later generations treat the two leaves as follows:

- `TailZ65.lean` removes `constantFieldExtensionUnramifiedFinite`, filled by
  `CFExtProof.constantFieldExtensionUnramifiedFinite_proof`.
- `TailZ67.lean` removes `javanpeykarPrintedMapHF`, filled by
  `JavanpeykarDirect.javanpeykarPrintedMap_of_thm111` from the leaf `javanpeykarThm111` that it
  adds. The leaf's type `JavanpeykarDirect.JavanpeykarThm111` is stated with this directory's
  `genusK` and, through `JavanpeykarDirect.IsStableHeightBar`, `ofVendored`.
- `TailZ78.lean` removes `javanpeykarThm111`, filled by
  `JavanpeykarAnRetype.javanpeykarThm111_of_an` from the leaf `javanpeykarThm111An` that it adds.
  The leaf's type `JavanpeykarAnRetype.JavanpeykarThm111An` is stated with `genusK` and, through
  `JavanpeykarAnRetype.IsStableHeightBarAn`, `ofVendored`.
- `TailZ118.lean` replaces `javanpeykarThm111An` by `vonKanelLemma41Print` (von Känel, Forum Math.
  Sigma 9 (2021), e39, Lemma 4.1). Its docstring says the replacing row does not imply the one it
  replaces, so the generation re-roots the chain instead of filling the field.

At 583a46e94, `ZInQKernel/OneProof/Main.lean` imports `TailZ119`, and `frozenTarget` takes the
bundles `r : HDec.HSyn.OpenResearchLeaves90`, `t : HDec.HSyn.OpenTextbookLeaves18` and
`l : HDec.HSyn.OpenAddedLeaves31` and the hypotheses `hRC`, `hCT`, `es24`,
`gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`. It gets `ZInQ.SixContactMin` from
`HDec.HSyn.sixContactMin_of_open112 r t l`, and pole completeness from
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus` applied to the last
five. `sixContactMin_of_open112` (`TailZ119.lean`) applies
`HDec.HSyn.sixContactMin_of_open110_vk_h_ab` (`ZInQKernel/OneProof/H/AbProjChain.lean`). That file
copies the bundles `OpenResearchLeaves88_vk_h` and `OpenResearchLeaves87_vk_h` of
`ZInQKernel/Contrib/OneProof/ModuliHolReroute/Chain1.lean`, the bundle `OpenResearchLeaves83CMJ_vk`
of `ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain7.lean` and the six theorems between them,
with the fields `egaIV1757SmoothNormal` and `raynaudLNM119Normal` dropped from the three bundles,
and hands over to `HDec.HSyn.sixContactMin_of_open101_cmj_vk` (`VonKanelReroute/Chain7.lean`). The
route thus runs on the copies in `ZInQKernel/Contrib/OneProof/VonKanelReroute/`, where
`vonKanelLemma41Print` takes the place of `javanpeykarThm111An` and `javanpeykarBound` (see
`ZInQKernel/Contrib/OneProof/VonKanelReroute/README.md` and
`ZInQKernel/Contrib/OneProof/ModuliHolReroute/README.md`). None of `AbProjChain.lean` and the two
copy chains names `JavanpeykarDict`, `JavanpeykarFix` or `JavanpeykarRebase`, and no field of the
three bundles of `frozenTarget` is a Javanpeykar leaf, so at 583a46e94 the directory is not on the
route of `frozenTarget`: von Känel's Lemma 4.1 (`vonKanelLemma41Print`) took the place of the
Javanpeykar row, whose earlier form `javanpeykarBound` the directory serves. At 583a46e94
`vonKanelLemma41Print` is a field of `HDec.HSyn.OpenResearchLeaves90`, a hypothesis of
`frozenTarget`, and `docs/one-proof/OPEN.md` lists it. At 583a46e94 the directory is in the import
closure of `Main.lean` all the same: `ZInQKernel/OneProof/H/CMOpen.lean`, imported by `TailZ88`,
fills `javanpeykarBound` with `JavanpeykarRebase.javanpeykarBound_of_printed_rebase_final` in
`HDec.HSyn.GR9.openResearchLeaves36EBCFSFU_cm_of_54SFU_cm`.

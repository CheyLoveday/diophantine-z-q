# JavanpeykarFix: `JavanpeykarBound` from Javanpeykar's theorem in its printed terms

The field `javanpeykarBound : ZInQ.HeightSplit.JavanpeykarBound`, which the H bundles carried until
`ZInQKernel/OneProof/H/TailZ62.lean` removed it (the row is defined in
`ZInQKernel/OneProof/H/TailY.lean`), is Javanpeykar's bound (*Algebra Number Theory* 8 (2014),
Thm 1.1.1) for an `IsCurve` `X` over a number field `K` with `X` integral, a `K`-point `P₀`, a
Jacobian `J` of `X` (`LeafModCurves.IsJacobian X P₀ J aj`) with `dim J = g ≥ 1`, and a Belyi
function `t ∈ K(X)` over `K` with `[K(X) : K(t)] = d > 0`: every `x` with
`ZInQ.HeightSplit.IsStableFaltingsHeight J x` satisfies `x ≤ 13·10⁶ · g · d⁵`
(`ZInQ.LeafPush2.javanpeykarBound`). The sibling directory
`ZInQKernel/Contrib/OneProof/JavanpeykarDict/` derived the row
(`JavanpeykarDict.javanpeykarBound_of_printed_stichtenoth`) from the leaves
`JavanpeykarDict.JavanpeykarPrinted` and `JavanpeykarDict.ConstantFieldExtensionUnramified`
(Stichtenoth's theorem), with four dictionary steps between the first leaf and the print: (a) the
kernel's height against the printed stable height; (b) a Belyi function over `K` against a Belyi
map `X_ℚ̄ → ℙ¹`; (c) proper against projective; (d) the Jacobian of `X_ℚ̄`. This directory restates
the leaf in the print's terms (`JavanpeykarPrintedMap`), proves steps (b), (c) and (d) and the
full-constant-field hypothesis of Stichtenoth's theorem, and takes (a) from
`ZInQ.HeightDict.isPrintedStableHeight_of` (`ZInQKernel/Contrib/OneProof/HeightDictionary.lean`,
see `ZInQKernel/Contrib/OneProof/HeightDictionary/README.md`). The umbrella module
`ZInQKernel/Contrib/OneProof/JavanpeykarFix.lean` states the result. All declarations are in the
namespace `JavanpeykarFix`; the two files and the umbrella module contain no `sorry` and declare no
`axiom`.

## Main results

- `javanpeykarBound_of_printed_fix` (umbrella): `ZInQ.HeightSplit.JavanpeykarBound` from four
  hypotheses, the leaves `JavanpeykarPrintedMap` and `ConstantFieldExtensionUnramifiedFull` and
  the textbook fields `BPAnalytic.Uniformization.UniformizationLeafAll` and
  `AvSplit.MumfordTorsionAlgClosed` (which give T35 for `isPrintedStableHeight_of`). It is
  `javanpeykarBound_of_map` with `BelyiMapOfFunction` filled by `belyiMapOfFunction_proof`.
- `javanpeykarBound_of_map` (`Basic.lean`): the same conclusion from the same four hypotheses and
  `BelyiMapOfFunction`. The proof takes the kernel Jacobian to `Pic⁰` and the kernel height to the
  printed one (a), identifies `g` with `JavanpeykarDict.genusBar X`, transports the Belyi function
  to `X_ℚ̄` (`belyiBaseChange_of_full`), and applies `JavanpeykarPrintedMap` to the Belyi map (b),
  the closed immersion (c) and the Jacobian `W` with its model `V` (d).
- `belyiMapOfFunction_proof : BelyiMapOfFunction` (`BelyiMap.lean`): for a curve `C` over an
  algebraically closed field `k` of characteristic `0` that is integral, proper and smooth of
  relative dimension `1`, and a Belyi function `t ∈ k(C)` over `k`
  (`LeafModCurves.IsBelyiFunction`) with `[k(C) : k(t)] = d > 0`, there is `β : C → ℙ¹_k` with
  `IsBelyiMap C β d`. Its parts: `exists_extension` (the `k(C)`-point `ptT C t = [t : 1]` of `ℙ¹`
  extends to `β` over `k`), `isFinite_beta`, `unramified` (at closed points over
  `ℙ¹ ∖ {0, 1, ∞}`) and `degree_eq`.
- `exists_closedImmersion_projectiveSpace` (`Basic.lean`): a curve `X` over a field `k` that is
  integral, proper and smooth of relative dimension `1` has a closed immersion over `k` into
  `ℙ(n; Spec k)` for some finite index type `n` (Chow's lemma and the valuative extension of
  rational maps, both vendored).
- `exists_jacBar` (`Basic.lean`): for a curve `X/K` (`IsCurve`), an abelian variety `V/K`
  representing the degree-zero Picard functor of `X` with the tensor-product group law
  (`PicardTensorCompatible`) and a field extension `L/K`, there is such a representative `W/L` for
  `X_L` with `V_L ≅ W`.
- `fullConstantField_of_bijective` (`Basic.lean`): if `L` is algebraically closed and
  `F ⊗_K L → FL` is bijective, every element of `F` algebraic over `K` lies in `K`. With it,
  `belyiBaseChange_of_full` proves `ConstantFieldExtensionUnramifiedFull →
  JavanpeykarDict.BelyiBaseChange` (through `isBelyiFunction_baseChange_full`).

Definitions (`Basic.lean`): `P1 k = Proj k[X₀, X₁]`, its structure map `P1.toSpec`,
`P1.threePointsCompl = D₊(X₀ X₁ (X₀ − X₁))`; `IsBelyiMap C β d` for an integral `C` over `k`
(`β` lies over `k`, is finite, at every closed point `x` with `β x ∈ ℙ¹ ∖ {0, 1, ∞}` the maximal
ideal of `𝒪_{ℙ¹, β x}` generates that of `𝒪_{C, x}`, and `k(C)` has rank `d` over the stalk of
`ℙ¹` at the image of the generic point of `C`, through the stalk map there); the leaves
`JavanpeykarPrintedMap` and `ConstantFieldExtensionUnramifiedFull` and the glue statement
`BelyiMapOfFunction`.

## Files

Module names in the table are relative to `ZInQKernel.Contrib`.

| File | Imports inside the tree | Content |
|---|---|---|
| `Basic.lean` | `OneProof.JavanpeykarDict`, `OneProof.HeightDictionary`, and from `CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry`: `Picard.RepresentedBaseChange`, `AbelianVariety.BaseChange`, `ChowLemma`, `Birational.ValuativeExtension`, `ProjectiveSpace.Affine` | §1 `fullConstantField_of_bijective`, `ConstantFieldExtensionUnramifiedFull`, `isBelyiFunction_baseChange_full`, `belyiBaseChange_of_full`; §2 `exists_jacBar`; §3 `isDominant_fromSpecFunctionField`, `exists_closedImmersion_projectiveSpace`; §4 `P1`, `IsBelyiMap`, `JavanpeykarPrintedMap`, `BelyiMapOfFunction`, `javanpeykarBound_of_map` |
| `BelyiMap.lean` | `OneProof.JavanpeykarFix.Basic` | the chart `Spec k[s] ≅ D₊(X₁)`, `ptT`, `exists_extension`, `isFinite_beta`, `unramified`, `degree_eq`, `belyiMapOfFunction_proof` |
| `../JavanpeykarFix.lean` (umbrella) | `OneProof.JavanpeykarFix.Basic`, `OneProof.JavanpeykarFix.BelyiMap` | `javanpeykarBound_of_printed_fix` |

## How the chain uses it

At 583a46e94, `javanpeykarBound_of_printed_fix` is not called outside the directory, and the one
module in `ZInQKernel/` that imports the umbrella is
`ZInQKernel/Contrib/OneProof/JavanpeykarRebase.lean`. It restates `JavanpeykarPrintedMap` verbatim
over `ZInQ.HeightFix.IsPrintedStableHeight` (as `JavanpeykarRebase.JavanpeykarPrintedMap`, with
this directory's `P1` and `IsBelyiMap`) and replaces `ConstantFieldExtensionUnramifiedFull` by its
finite case `JavanpeykarRebase.ConstantFieldExtensionUnramifiedFinite` (`full_of_finite`,
`finite_of_full`); its `javanpeykarBound_of_printed_rebase` calls `belyiBaseChange_of_full`,
`belyiMapOfFunction_proof`, `exists_closedImmersion_projectiveSpace` and `exists_jacBar`.

The generations that carried the row:

- `ZInQKernel/OneProof/H/TailZ62.lean` removed the field `javanpeykarBound` with
  `JavanpeykarRebase.javanpeykarBound_of_printed_rebase_final` and added the leaves
  `javanpeykarPrintedMapHF : JavanpeykarRebase.JavanpeykarPrintedMap` and
  `constantFieldExtensionUnramifiedFinite`.
- `TailZ65.lean` removed `constantFieldExtensionUnramifiedFinite` with
  `CFExtProof.constantFieldExtensionUnramifiedFinite_proof`.
- `TailZ67.lean` removed `javanpeykarPrintedMapHF` with
  `JavanpeykarDirect.javanpeykarPrintedMap_of_thm111` and added the leaf `javanpeykarThm111`.
- `TailZ78.lean` removed `javanpeykarThm111` with `JavanpeykarAnRetype.javanpeykarThm111_of_an`
  (and `ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof`) and added the leaf
  `javanpeykarThm111An`.

At 583a46e94, the copy `HDec.HSyn.GR9.openResearchLeaves36EBCFSFU_cm_of_54SFU_cm` in
`ZInQKernel/OneProof/H/CMOpen.lean` composes these: it fills `javanpeykarBound` from
`javanpeykarThm111An` through `JavanpeykarAnRetype`, `JavanpeykarDirect` and the rebase. At that
commit the definitions `P1` and `IsBelyiMap` are reused by `JavanpeykarDirect.HasBelyiMapOfDegree`
and by `AnalyticStableHeight.lean`, and the glue theorems by `JavanpeykarJacK.lean` and
`JavanpeykarJacKReader.lean`; apart from each other and `JavanpeykarJacKEx.lean`, only
`ZInQKernel/Contrib/AllContrib.lean` imports these two in `ZInQKernel/`.

At 583a46e94, `ZInQKernel/OneProof/Main.lean` imports `TailZ119.lean`, and
`ZInQ.OneProof.frozenTarget` takes the bundles `HDec.HSyn.OpenResearchLeaves90`,
`HDec.HSyn.OpenTextbookLeaves18` and `HDec.HSyn.OpenAddedLeaves31` and the hypotheses
`hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`,
`hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`,
`es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24`,
`gzThm73NonTorsionAtLevel : ZInQ.Manuscript.PoleS12.HRankTwist.GZThm73NonTorsionAtLevel` and
`atkinLiTwistNewform : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform`. It reaches
`ZInQ.SixContactMin` through `HDec.HSyn.sixContactMin_of_open112 r t l`, and pole completeness
through `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`, applied to
`es24`, `gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`, `hRC` and `hCT`. `TailZ118` replaced
`javanpeykarThm111An` by the field `vonKanelLemma41Print : VonKanelJ1.vonKanelLemma41Print`
(von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1). This is a re-root, not a proof of the
old field: its top `sixContactMin_of_open111` calls `sixContactMin_of_open110_vk_h` in
`ZInQKernel/Contrib/OneProof/ModuliHolReroute/Chain1.lean`, which runs through the copies
`ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain1` to `Chain9`. `TailZ119` removed the fields
`egaIV1757SmoothNormal` and `raynaudLNM119Normal` through the copy chain
`ZInQKernel/OneProof/H/AbProjChain.lean`, which copies bundles and theorems of
`ModuliHolReroute/Chain1.lean` and `VonKanelReroute/Chain7.lean` without the two fields. At
583a46e94, `sixContactMin_of_open112` calls the copy `sixContactMin_of_open110_vk_h_ab`, and the
copy chain hands over to the original `sixContactMin_of_open101_cmj_vk`
(`VonKanelReroute/Chain7.lean`). None of `AbProjChain.lean`, `ModuliHolReroute/` and
`VonKanelReroute/` carries `javanpeykarThm111An` or `javanpeykarBound` or refers to
`JavanpeykarRebase` or `JavanpeykarFix` (see
`ZInQKernel/Contrib/OneProof/VonKanelReroute/README.md`). So at 583a46e94 none of the three
bundles that `frozenTarget` takes has a Javanpeykar field (`OpenResearchLeaves90` carries
`vonKanelLemma41Print`), none of its other hypotheses is a Javanpeykar statement, and the bound
on the height of `J₁(N)` that the chain reads comes from von Känel's lemma: this directory is not
on the route of `frozenTarget`, and `vonKanelLemma41Print` took its place. At that commit the
directory remains in the import closure of `Main.lean`: `TailZ62.lean` imports
`JavanpeykarRebase.lean`, and `TailZ119.lean` reaches `TailZ62.lean` through `TailZ118.lean` and
the generations in between (from `TailZ88.lean` by way of `CMOpen.lean`).

## What the theorems assume

- **`JavanpeykarPrintedMap`** (leaf). Javanpeykar's Thm 1.1.1 at `X = X₀ ×_K ℚ̄`
  (`ℚ̄ = AlgebraicClosure K`, `X₀` an `IsCurve` over a number field `K` with `X` integral): if `X`
  has a closed immersion over `ℚ̄` into some `ℙ(n; Spec ℚ̄)`, then for every tensor-compatible
  representative `W/ℚ̄` of `Pic⁰_{X/ℚ̄}`, every `V/K` with `V_ℚ̄ ≅ W`, `genusBar X₀ ≥ 1`, every
  `β` with `IsBelyiMap X β d` and `d > 0`, and every `x` with
  `ZInQ.HeightDict.IsPrintedStableHeight (JavanpeykarDict.ofVendored V) x`,
  `x ≤ 13·10⁶ · genusBar X₀ · d⁵`. At 583a46e94, no theorem in `ZInQKernel/` concludes it, and no
  generation carries it as a field. It reads `deg_B(X)` as the degree of a given Belyi map (the
  bound is increasing in `deg_B`) and the stable height over `ℚ̄` as that of a model over `K`.
  `JavanpeykarRebase.lean` moves it to `ZInQ.HeightFix.IsPrintedStableHeight`, citing a soundness
  defect in the metric definition of height-dict's height and its unproved step R3;
  `JavanpeykarRebase.javanpeykarPrintedMap_of_fix` shows that the moved leaf follows from this one
  given `ZInQ.LeafPush2.UniformizationExists` and `AVGlue.GeomConnOfRationalPoint`. The moved
  leaf's history in the chain is in the previous section.
- **`ConstantFieldExtensionUnramifiedFull`** (leaf). Stichtenoth, *Algebraic Function Fields and
  Codes*, 2nd ed., GTM 254, Thm 3.6.3(a), with his standing hypothesis that `K` is the full
  constant field of `F`: for `F/K` of characteristic `0` with `F/K(t)` finite for a transcendental
  `t`, `L/K` algebraic and `F ⊗_K L ≅ FL`, and for every valuation subring `w ⊇ L` of `FL`, a
  uniformizer `π` of `w ∩ F` is a uniformizer of `w`. The research note gives the theorem number
  as from memory, UNVERIFIED. Outside the directory, `JavanpeykarRebase.full_of_finite` derives it
  from `JavanpeykarRebase.ConstantFieldExtensionUnramifiedFinite`, which
  `CFExtProof.constantFieldExtensionUnramifiedFinite_proof`
  (`ZInQKernel/Contrib/OneProof/ConstantFieldExtensionUnramifiedFinite.lean`) proves;
  `TailZ65.lean` removed the field `constantFieldExtensionUnramifiedFinite` with it.
- **The textbook fields.** `UniformizationLeafAll` is given by `uniformizationLeafAll_proof`
  (`ZInQKernel/Contrib/OneProof/UniformizationLeafAll.lean`), with which `TailZ44.lean` removed
  the field `uniformizationLeafAll`, and `MumfordTorsionAlgClosed` by
  `ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof`
  (`ZInQKernel/Contrib/OneProof/MumfordTorsionAlgClosed.lean`), with which `TailZ64.lean` removed
  the field `mumfordTorsionAlgClosed`; this directory takes both as hypotheses.
- **Readings** (definitions, not theorem steps), as listed in `docs/research/javanpeykar-fix.md`
  §4: height-dict's R1 to R3, the stalk-level differentials and the invariant-measure form of
  `(i/2)^g ∫ η ∧ η̄`; the stable height over `ℚ̄` read on a model over `K`; "unramified" read at
  closed points through the ramification index (Hartshorne IV.2, `e_x = v_x(β^♯ u)`, number
  UNVERIFIED in the note); "projective" read as a closed immersion into `ℙ(n; Spec ℚ̄)`.

The research note `docs/research/javanpeykar-fix.md` gives the proof of step (b) in detail (§3)
and the two leaves with their print locators (§4).

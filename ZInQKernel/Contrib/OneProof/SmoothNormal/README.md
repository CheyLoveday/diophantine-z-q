# SmoothNormal: the level-three moduli target from EGA IV (17.5.7) and Raynaud

This directory proves the moduli statement `Y3RouteA.Y3FullThreeRepZ30` with the projectivity
input `ProjectiveFEC` of `y3FullThreeRepZ30_of_printed_xdv15` (`../BuzzardXDV15.lean`) replaced
by two printed statements, the other seven hypotheses of that theorem kept: EGA IV₄,
Prop. (17.5.7) (leaf `EGAIV17_5_7`), which makes the moduli scheme `X₁` of false elliptic
curves with `V₁(5)`-structure over `ℤ[1/30]` normal, and Raynaud, LNM 119, Ch. XI, p. 159 (leaf
`RaynaudLNM119Normal`), projectivity of abelian schemes over a normal base. `ProjectiveFEC`
enters the level-three argument only through `fsa_A1`: every finite set of points of the total
space of the universal false elliptic curve `A1` lies in one affine open. The directory proves
that property from the two leaves and `BuzzardThm21Cor23V15'` (whose moduli datum `leafD hB1`
defines `X₁` and `A1`), working over the affine opens of `X₁`.

The chain uses it in `ZInQKernel/OneProof/H/TailZ111.lean`, which imports `Raynaud.lean`: there
`y3FullThreeRepZ30_of_printed_raynaud` fills the field `y3FullThreeRepZ30` of
`HDec.HSyn.OpenResearchLeaves80` from nine fields of `HDec.HSyn.OpenResearchLeaves83`, among them
`egaIV1757SmoothNormal : EGAIV17_5_7` and `raynaudLNM119Normal : RaynaudLNM119Normal`.

Declarations are in the namespace `Y3Buzzard.SmoothNormal`, except those of `ProjectiveGlue.lean`
(`Y3Buzzard.ProjGlue`) and `ChainFSA.lean` (`Y3Buzzard`).

## Main results

* `y3FullThreeRepZ30_of_printed_raynaud` (`Raynaud.lean`): `Y3RouteA.Y3FullThreeRepZ30` from nine
  hypotheses: `XDV15.BuzzardXDV15Lit`, `MilneProp207 3`, `MilneRem84`, `BuzzardLemma22Full5`,
  `MilneThm125Pts`, `ZeroPreservingIsHomLN`, `EGAIV17_5_7`, `RaynaudLNM119Normal` and
  `MilneProp207 5`.
* `locProjNormal_of_raynaud` (`Raynaud.lean`): `RaynaudLNM119Normal` implies `LocProjNormal`, by
  restricting a false elliptic curve to an affine open `U ≅ Spec Γ(X, U)` of the base
  (`preimageIsoPullback`).
* `y3FullThreeRepZ30_of_printed_locProj` (`Projective.lean`): the same conclusion with
  `LocProjNormal` in place of `RaynaudLNM119Normal`. Its step `fsa_A1_of_locProjNormal`: under
  `EGAIV17_5_7`, `LocProjNormal` and `BuzzardThm21Cor23V15'`, every finite set of points of the
  total space of `A1` lies in an affine open.
* `isNormalNoeth_of_B1`, `stalk_of_B1` (`Normal.lean`): under `EGAIV17_5_7` and
  `BuzzardThm21Cor23V15'`, the ring of sections of `X₁` over every affine open is noetherian with
  localizations at primes integrally closed domains (`IsNormalNoeth`), and every local ring of
  `X₁` is an integrally closed domain. The general forms, for any `X` smooth over `Spec ℤ[1/30]`
  and under `EGAIV17_5_7`, are `stalk_of_smooth` and `isNormalNoeth_of_affine` (which also takes
  `LocallyOfFiniteType X.hom`). `stalk_Z30Base`, with no hypotheses: the local rings of
  `Spec ℤ[1/30]` are integrally closed domains.
* `exists_piEquiv_of_normal` (`Product.lean`): a noetherian ring whose localizations at primes are
  integrally closed domains is isomorphic to a finite product of integrally closed domains. The
  statement asserts only that such a product exists; the proof takes the quotients by the minimal
  primes. This is the last sentence of EGA IV₂ (5.13.5), with no leaf among its hypotheses.
  `affine_piEquiv_of_B1` (umbrella `SmoothNormal.lean`) applies it to the affine opens of `X₁`
  under `EGAIV17_5_7` and `BuzzardThm21Cor23V15'`.
* `ProjGlue.finiteSetsInAffines_of_locallyProjective` (`ProjectiveGlue.lean`): let `f : A ⟶ X`
  with every finite set of points of `X` in an affine open. If for every affine open `U` of `X`
  (whose ring satisfies a property `P` that every affine open's ring has) the preimage `f⁻¹ U`
  has a closed immersion into some `PNR Γ(X, U) N`, then every finite set of points of `A` lies
  in an affine open. No compatibility of the immersion with the map to `U` is asked.
  `ProjGlue.finiteSetsInAffines_PNR`: the same property for `PNR R N = Proj R[x_0, …, x_N]`.
* `y3FullThreeRepZ30_of_printed_xdv15_fsa` and the other `_fsa` declarations (`ChainFSA.lean`):
  each repeats the proof of its counterpart on the way to `Y3RouteA.Y3FullThreeRepZ30`, with
  `hA1 : Y3QuotientDescent.FiniteSetsInAffines (leafD hB1).A.F.left` in place of `ProjectiveFEC`.
  In `y3FullThreeRepZ30_of_printed_xdv15_fsa`, which takes no `hB1`, `hA1` is quantified over
  every `hB1 : BuzzardThm21Cor23V15'`.

## Files

Imports are given relative to `ZInQKernel.Contrib.OneProof`.

| File | Imports inside the tree | Content |
|---|---|---|
| `Normal.lean` | `Y3FullThreeRepZ30.Quotients`, `Y3FullThreeRepZ30.BuzzardLeaves2` | the leaf `EGAIV17_5_7`, `ℤ[1/30]` integrally closed, `IsNormalNoeth`, normality of `X₁` |
| `Product.lean` | Mathlib only | noetherian normal rings are finite products of normal domains |
| `ProjectiveGlue.lean` | `Y3FullThreeRepZ30.QuotientInputs`, `.ProjFiniteSets`, `.BuzzardLeaves2`, `.Quotients` | `PNR`, `PNR.toSpec`, finite sets in affines for `PNR`, closed and open subschemes, the glue lemma, `fsa_A1_of_locallyProjective` |
| `ChainFSA.lean` | `BuzzardXDV15`, `SerreRigidityZ30`, `Y3FullThreeRepZ30.Quotients` | the chain to `Y3RouteA.Y3FullThreeRepZ30` with `hA1` in place of `ProjectiveFEC` |
| `Projective.lean` | `SmoothNormal.Normal`, `.ProjectiveGlue`, `.ChainFSA` | `LocProjNormal`, `fsa_A1_of_locProjNormal`, `y3FullThreeRepZ30_of_printed_locProj` |
| `Raynaud.lean` | `SmoothNormal.Projective` | the leaf `RaynaudLNM119Normal`, `preimageIsoPullback`, `locProjNormal_of_raynaud`, `y3FullThreeRepZ30_of_printed_raynaud` |
| `../SmoothNormal.lean` (umbrella) | `SmoothNormal.Normal`, `.Product`, `.Projective` | `affine_piEquiv_of_B1` |

## What the results assume and leave open

The two leaves are hypotheses throughout; neither is proved here.

* `EGAIV17_5_7` (`Normal.lean`): for `f : X ⟶ Y` with `Smooth f` and every point `x`, if the local
  ring of `Y` at `f(x)` is an integrally closed domain, so is the local ring of `X` at `x`. It is
  the "intégralement clos" case of EGA IV₄ (17.5.7), in the direction from the base to the source,
  for a morphism smooth at every point. That Mathlib's `Smooth` gives EGA's hypotheses (locally of
  finite presentation; lisse through formal smoothness, (17.1.1), (17.1.2)(i), (17.1.6), (17.3.1),
  (17.3.7)), and that EGA's "intégralement clos" for a local ring includes "intègre", are readings
  argued in the docstring, not Lean theorems.
* `RaynaudLNM119Normal` (`Raynaud.lean`): for every ring `R` with `IsNormalNoeth R` and every false
  elliptic curve `A` over `Spec R`, there is a closed immersion `i : A.F.left ⟶ PNR R N` with
  `i ≫ PNR.toSpec R N = A.F.hom`. p. 159 attributes the statement to Grothendieck,
  "cf. XI 1.4 ci-dessous"; the text of XI 1.4 is not read. Readings argued in the docstring:
  `IsNormalNoeth` for "S un schéma normal" (it adds noetherian, which weakens the leaf); `FEC` as
  an abelian scheme (Milne, §20); "projectif" in the sense of EGA II (5.5.1)–(5.5.2), turned into a
  closed subscheme of `P^N_R` over the affine base by (5.1.2) c'), (5.5.4)(ii) and (4.1.1), with
  (5.5.3)(ii) or (5.5.4)(i) for the other readings of "projectif". The form recalled on p. 185 (`S`
  integral and geometrically unibranch) covers the leaf through three steps:
  `exists_piEquiv_of_normal`, the background fact that a normal local domain is geometrically
  unibranch, and gluing closed immersions over the components (EGA II (5.5.5)–(5.5.6)). Only the
  first is a Lean theorem.
* `LocProjNormal` (`Projective.lean`) is not a printed statement. `locProjNormal_of_raynaud` proves
  it from `RaynaudLNM119Normal`. It asks only for a closed immersion of `A.F.hom ⁻¹ᵁ U` into
  `PNR Γ(X.left, U) N`, for `X : Over Z30Base` and `U` an affine open with
  `IsNormalNoeth Γ(X.left, U)`, with no compatibility with the structure map.
* `y3FullThreeRepZ30_of_printed_raynaud` takes seven hypotheses besides the two leaves (listed
  under Main results). The `_fsa` declarations of `ChainFSA.lean` take the hypotheses of their
  counterparts (in `../Y3FullThreeRepZ30/Quotients.lean`, `../SerreRigidityZ30/Chain.lean`,
  `../SerreRigidityZ30.lean` and `../BuzzardXDV15.lean`) unchanged except `ProjectiveFEC`, for
  example `BuzzardFrameRepTorsor 5`, `SerreRigidityFibreZ30` and
  `SourceDescent.DescentSmoothRelDimFiniteEtale`.
* Only the umbrella imports `Product.lean`, and no module imports the umbrella, so `TailZ111.lean`
  does not use `exists_piEquiv_of_normal` or `affine_piEquiv_of_B1`. `exists_piEquiv_of_normal`
  backs the first step of the p. 185 reading above.

`docs/research/y3-adversarial-readings.md`, sections 10 (`EGAIV17_5_7`) and 11
(`RaynaudLNM119Normal`), records readings of both leaves against the printed pages, with the
copies and pages read.

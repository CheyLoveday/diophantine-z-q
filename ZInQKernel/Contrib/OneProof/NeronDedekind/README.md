# NeronDedekind: Néron models over a Dedekind domain from the DVR case

This directory, with its umbrella module `ZInQKernel/Contrib/OneProof/NeronDedekind.lean`, proves
that Néron existence over discrete valuation rings gives Néron existence over every Dedekind
domain that is not a field: `NeronExtDedekind.neronSchemeExtensionDedekind_of_dvr` derives
`ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind` from `NeronSchemeExtensionDVR` (both
are defined in `ZInQKernel/Contrib/OneProof/MumfordGroupLawNeron.lean`). The umbrella's
docstring cites the argument as Bosch–Lütkebohmert–Raynaud, *Néron Models* (1990), §1.4 Prop. 1
and the proof of Thm. 3, with local existence over a DVR (§1.3 Cor. 2) as the remaining input.
The three modules generalize the gluing, spreading and local comparison that `NeronExtGlue.lean`,
`NeronExtSpread.lean` and `NeronSchemeExtensionExists.lean` carry out over a ring of integers
`𝓞_L`: `Glue.lean` works over a Noetherian domain, `Spread.lean` over a domain and `Near.lean`
over a Dedekind domain, each with fraction field `L`.

The only modules outside the directory and its umbrella that import one of them are in `NeronDVR`
(`ZInQKernel/Contrib/OneProof/NeronDVR/README.md`): `NeronDVR/StrictHenselization.lean` imports
the umbrella and `NeronDVR/EtaleNeighborhoods.lean` imports `NeronDedekind.Near`. In
`StrictHenselization.lean`,
`NeronDVR.neronSchemeExtensionDedekind_of_strictHenselizationDescent` applies
`neronSchemeExtensionDedekind_of_dvr`; in `NeronDVR/RelativeSquareReduction.lean`,
`NeronDVR.neronSchemeExtensionDedekind_of_relativeSquare` calls
`neronSchemeExtensionDedekind_of_strictHenselizationDescent`, and
`NeronDVR.neronSchemeExtensionDedekind_proof` (`NeronDVR/RelativeSquare.lean`) applies
`neronSchemeExtensionDedekind_of_relativeSquare` to `NeronDVR.relativeSquareStrictNeron`.
`EtaleNeighborhoods.lean` uses the prime-avoidance lemma `NeronExtDedekind.exists_avoid` in
`NeronSH.Dn_isPrincipalOpen`.

`ZInQKernel/OneProof/H/TailZ50.lean` made `neronSchemeExtensionDedekind` a field of the research
bundle (`OpenResearchLeaves31`, in place of `mumfordGroupLawConn`).
`ZInQKernel/OneProof/H/TailZ99.lean` imports `NeronDVR.RelativeSquare`, lists the field under
"Fields removed" and fills it with `NeronDVR.neronSchemeExtensionDedekind_proof` in
`HDec.HSyn.openResearchLeaves72_of_OpenResearchLeaves73`, which also passes that theorem to the
proofs of `r9a` and `r9b`. At 583a46e94, `ZInQKernel/OneProof/Main.lean` imports `TailZ119`, and
`neronSchemeExtensionDedekind` is not a hypothesis of `ZInQ.OneProof.frozenTarget`. It is no field
of the bundles `HDec.HSyn.OpenResearchLeaves90`, `OpenTextbookLeaves18` and `OpenAddedLeaves31`,
and the other binders (`hRC`, `hCT`, `es24`, `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`)
are the hypotheses of `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`,
which gives pole completeness. `docs/one-proof/OPEN.md` names `neronSchemeExtensionDedekind` only
in its Credits section. At that commit `frozenTarget` takes `ZInQ.SixContactMin` from
`HDec.HSyn.sixContactMin_of_open112` (`TailZ119.lean`). Its route runs through
`ZInQKernel/OneProof/H/AbProjChain.lean` (copies, without the fields `egaIV1757SmoothNormal` and
`raynaudLNM119Normal`, of the declarations of `ModuliHolReroute/Chain1.lean` and
`VonKanelReroute/Chain7.lean` that the route used at b9d94c034 down to the reader of those fields)
and then through the original `HDec.HSyn.sixContactMin_of_open101_cmj_vk`
(`VonKanelReroute/Chain7.lean`). At 583a46e94 the step that drops the field is the copy
`HDec.HSyn.openResearchLeaves72_of_OpenResearchLeaves73_ds_cmj_vk`
(`ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain6.lean`), which fills it with the same
`NeronDVR.neronSchemeExtensionDedekind_proof`.

## Main results

All declarations are in the namespace `NeronExtDedekind`. `S D` is `Spec D`, `gf D L` the
generic fibre functor `X ↦ X ×_D L`, and `res X U` the part of `X` over an open `U ⊆ Spec D`.
"Néron at `w`" means `NeronExt.LocNeron L w X`: the base change of `X` to `D_w` is a Néron model.

* `neronSchemeExtensionDedekind_of_dvr` (umbrella): `NeronSchemeExtensionDVR →
  NeronSchemeExtensionDedekind`. If every abelian variety `A` over the fraction field `K` of a DVR
  `R` has a smooth, separated, quasi-compact `R`-scheme `N` with `N_K ≅ A` to which every
  `K`-morphism from the generic fibre of a smooth `R`-scheme to `A` extends, then the same holds
  over every Dedekind domain `D` that is not a field. The proof takes a model from `goodModel`;
  at each point of `Spec D` it picks a maximal ideal `v` above it, takes the model over `D_v`
  given by the hypothesis, applies `near`, and glues with `glued`.
* `goodModel` (umbrella, private): for `D` Dedekind and not a field, an abelian variety `A` over
  `L` has a smooth, separated, quasi-compact `D`-scheme `M` with `M_L ≅ A`, and some `f ≠ 0` such
  that `M` is Néron at every maximal ideal not containing `f`.
* `NeronOn D L B U` (`Glue.lean`, `D` a Noetherian domain): a Néron model of `B` over the open
  `U`, phrased over `Spec D`: a smooth, separated, quasi-compact `D`-scheme lying over `U`, with
  `e : X_L ≅ B`, to which every `L`-morphism from the generic fibre of a smooth `D`-scheme lying
  over `U` extends. At `U = ⊤` this is the conclusion of `NeronSchemeExtensionDedekind`.
* `glued` (`Glue.lean`): for `D` a Noetherian domain, if every point of `Spec D` has an open
  neighbourhood `U` with `Nonempty (NeronOn D L B U)`, then there is a `NeronOn D L B ⊤`.
  `NeronOn.restrict` restricts a `NeronOn D L B V` to any open `U ≤ V` containing the generic
  point.
* `neron_extension_injective` (`Glue.lean`): for `D` a domain, `N` separated with `e : N_L ≅ B`
  and `Y` smooth, `f ↦ f_L ≫ e.hom` is injective on `Y ⟶ N`, so extensions are unique.
* `spread_generic` (`Spread.lean`): for `D` a domain, `V` quasi-compact and quasi-separated and
  `X` locally of finite presentation over `Spec D`, and a morphism `a : V_L ⟶ X_L`, there are a
  generic stage `s` (so `s ≠ 0`) and `g : res V (Dg s) ⟶ X` whose generic fibre is the generic
  fibre of the inclusion `resι V (Dg s)` followed by `a` (Stacks 01ZC, through Mathlib).
* `spreadAt` (`Near.lean`): for a prime `v` and a Néron model `N` over `D_v` with `N_L ≅ B`
  (`LocalModel B v N`), there are a smooth, separated, quasi-compact `D`-scheme `X` with
  `X_L ≅ B` that is Néron at `v`, and an open of `Spec D` containing `v` (the statement does not
  tie this open to `X`).
* `isoNear` (`Near.lean`): for two smooth, separated, quasi-compact `D`-schemes `X` and `𝒜` with
  generic fibre `B`, there are `s₁, s₂` such that at every prime of `Dg s₁ ⊓ Dg s₂`, if `𝒜` is
  Néron there then so is `X`. The proof builds an isomorphism of their parts over that open.
* `exists_avoid` (`Near.lean`): for `D` Dedekind and not a field, `v` maximal and `k ≠ 0`, some
  `g ∉ v` lies in every other maximal ideal containing `k`.
* `neronOn_of_local` (`Near.lean`): a smooth, separated, quasi-compact `X` lying over `U` with
  `X_L ≅ B`, Néron at every maximal ideal in `U`, is a `NeronOn D L B U`, provided every point
  of `U` lies below a maximal ideal in `U`.
* `near` (`Near.lean`): for `D` Dedekind and not a field, `v` maximal, `LocalModel B v N`, and a
  smooth, separated, quasi-compact `𝒜` with `𝒜_L ≅ B` that is Néron at every maximal ideal not
  containing some `f ≠ 0`, there is an open `U ∋ v` with `Nonempty (NeronOn D L B U)`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Glue.lean` | `NeronExtGlue` | `S`, `jL`, `gf`, `jL_preimage_eq_top`, `Supp`, `neron_extension_injective`, `NeronOn`, `res`, `NeronOn.restrict`, the relative gluing datum over the good opens, `glued` |
| `Spread.lean` | `Glue`, `NeronExtSpread` | `isLocalization_bot`, `GIdx`, `Dg`, `spread_generic` |
| `Near.lean` | `Glue`, `Spread`, `NeronSchemeExtensionExists` | `maxIn`, `neronOn_of_local`, `locNeron_res_iff`, `LocalModel`, `spreadAt`, `exists_avoid`, `isoNear`, `near` |
| `NeronDedekind.lean` (umbrella, one level up) | `NeronDedekind.Near`, `MumfordGroupLawNeron`, `EGAIV_8_10_5_xii`, `CloudW01Spread.FinitePresentation` | `goodModel` (private), `neronSchemeExtensionDedekind_of_dvr` |

## Assumptions and readings

* `neronSchemeExtensionDedekind_of_dvr` takes one hypothesis, the named Prop
  `NeronSchemeExtensionDVR` (`MumfordGroupLawNeron.lean`). This directory does not prove it;
  `NeronDVR/StrictHenselization.lean` derives it as
  `NeronDVR.neronSchemeExtensionDVR_of_strictHenselizationDescent` from
  `NeronDVR.NeronDescentFromStrictHenselization`, which the `NeronDVR` README describes. No file
  of the directory or the umbrella contains `sorry` or declares an `axiom`.
* `goodModel` uses the EGA IV theorems `ZInQ.Contrib.SpreadOut.EGAIV_8_8_2_ii_proof`,
  `ZInQ.Contrib.SpreadOut.EGAIV_17_7_8_ii_proof` (`ZInQKernel/Contrib/CloudW01Spread/`) and
  `ZInQ.Contrib.EGAProperLimit.egaIV_8_10_5_xii_proof`
  (`ZInQKernel/Contrib/OneProof/EGAIV_8_10_5_xii.lean`; see
  `ZInQKernel/Contrib/OneProof/EGAProperLimit/README.md`), through
  `ZInQ.Contrib.SpreadOut.exists_grpObj_descend`.
* Reading of the statement: `NeronSchemeExtensionDedekind` has an affine base `Spec D` with `D`
  not a field, renders "finite type" as smooth and quasi-compact, asks only for existence of the
  extension (uniqueness is `neron_extension_injective`) and asks for no group structure. Its
  docstring marks the BLR locators as unverified, and the page numbers in the umbrella's
  docstring are not checked against the book here.
* Research notes: `docs/research/neron-ext.md` §3 describes the same argument for a ring of
  integers `𝓞_L`, the case these modules generalize, under the names of the `NeronExt` versions
  (`NeronExt.glued`, `NeronExt.neronOn_of_local'`, `NeronExt.spread_generic`,
  `NeronExt.goodModel`, `NeronExt.isoNear`, `NeronExt.exists_avoid`, `NeronExt.near`).
  `docs/research/group-law-dvr.md` states `NeronSchemeExtensionDedekind` and
  `NeronSchemeExtensionDVR`. No research note covers this directory itself.

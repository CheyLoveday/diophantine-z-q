# AbelianProjective: finite sets in affines for the universal family, without EGA IV or Raynaud

The moduli statement `Y3RouteA.Y3FullThreeRepZ30` (a model of `Y₃` over `ℤ[1/30]`) follows from
`Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15_fsa` (`../SmoothNormal/ChainFSA.lean`) applied to the
seven printed rows of the moduli chain (listed under "Assumptions and open inputs") and the
property that, for every proof `hB1` of `BuzzardThm21Cor23V15'`, every finite set of points of the
total space of the universal false elliptic curve `(leafD hB1).A` lies in an affine open
(`Y3QuotientDescent.FiniteSetsInAffines`).
`Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud` (`../SmoothNormal/Raynaud.lean`)
gets that property from two inputs beyond the printed rows, `Y3Buzzard.SmoothNormal.EGAIV17_5_7`
(EGA IV₄ (17.5.7), `../SmoothNormal/Normal.lean`) and `Y3Buzzard.SmoothNormal.RaynaudLNM119Normal`
(Raynaud, LNM 119, Ch. XI). This directory obtains it with neither: `fsa_A1_of_interfaces` applied
to the eight interface proofs. Over an affine open `U` of the moduli scheme whose ring of sections
is a domain, it builds an invertible sheaf `L` on the restricted family, shows that some power of
`L` has finitely many global sections whose frame loci are affine and cover the total space, and
turns those sections into an affine morphism to projective space. The result is
`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final` (`Assembly.lean`):
`Y3RouteA.Y3FullThreeRepZ30` from the seven printed rows of the moduli chain and nothing else.
Every declaration is in the namespace `Y3Buzzard.AbProj`; `Bridge.lean` uses
`Y3Buzzard.AbProj.Bridge`, `C1.lean` uses `Y3Buzzard.AbProj.C1`, and the helpers of `C2.lean`,
`D2.lean` and `G.lean` sit in `C2Glue`, `D2` and `GGlue`.

At 9b5a86056 the directory serves the field `y3FullThreeRepZ30` of
`HDec.HSyn.OpenResearchLeaves80CMJ_vk` (`../VonKanelReroute/Chain7.lean`). The generation
`ZInQKernel/OneProof/H/TailZ119.lean` removed the fields `egaIV1757SmoothNormal` and
`raynaudLNM119Normal` and added none. Its copy chain `ZInQKernel/OneProof/H/AbProjChain.lean`
copies three bundles on the route that carried the two fields (`OpenResearchLeaves88_vk_h`,
`OpenResearchLeaves87_vk_h`, `OpenResearchLeaves83CMJ_vk`) and the six theorems between them, each
with the suffix `_ab`, and its `HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab`
fills `y3FullThreeRepZ30` with `y3FullThreeRepZ30_of_printed_abproj_final` applied to the bundle
fields `buzzardXDV15Lit`, `milneProp207At3`, `milneTorsionCount`, `buzzardLemma22Full5`,
`milneThm125Pts`, `milneZeroPreservingHomLN` and `milneProp207At5`, where the copied original read
the two removed fields through `y3FullThreeRepZ30_of_printed_raynaud`.

At 9b5a86056 the newest generation is `TailZ119`, and `ZInQ.OneProof.frozenTarget`
(`ZInQKernel/OneProof/Main.lean`) takes `r : HDec.HSyn.OpenResearchLeaves90`,
`t : HDec.HSyn.OpenTextbookLeaves18`, `l : HDec.HSyn.OpenAddedLeaves31`, `hRC`, `hCT`, `es24`,
`gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`. It gets `ZInQ.SixContactMin` from
`HDec.HSyn.sixContactMin_of_open112 r t l` (`TailZ119.lean`) and pole completeness from
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`. At 9b5a86056
`sixContactMin_of_open112` runs through `sixContactMin_of_open110_vk_h_ab`,
`sixContactMin_of_open109_vk_h_ab` and `sixContactMin_of_open104_cmj_vk_ab` (`AbProjChain.lean`),
which applies `openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab` and hands over to the
original `sixContactMin_of_open101_cmj_vk` (`../VonKanelReroute/Chain7.lean`). So at 9b5a86056
the chain uses `y3FullThreeRepZ30_of_printed_abproj_final`, and through it the eight interface
proofs of this directory, on the route of `frozenTarget`: `AbProjChain.lean` imports `Assembly.lean`
and calls it. At 9b5a86056 the only modules of the `ZInQKernel` library outside the directory that
import one of its modules are `AbProjChain.lean` and `TailZ119.lean`, and both import
`Assembly.lean`; a census script under `scratch/`, outside the library, also imports
`Assembly.lean`. There is no umbrella module.

## Main results

The chain of interface statements lives in `Interfaces.lean`. Each of `D1Prop` to `GProp`
concerns, for every proof `hB1` of `BuzzardThm21Cor23V15'` and every affine open `U` of the moduli
scheme `X1 hB1` with `Γ(X1 hB1, U)` a domain, the restriction `BU hB1 hU` of the universal family
to `Spec Γ(X1 hB1, U)`, with total space `T` over `Spec R`, `R = Γ(X1 hB1, U)`; `ZProp` is the
reduction to such opens. Each of the eight is proved, with no hypotheses, by the theorem named
after it.

* `D1Prop`, proved by `d1Prop_holds` (`D1.lean`): there is a `D1Package`: finitely many nonempty
  affine opens `W i` of `T`, together meeting every fibre, and invertible sheaves `L i` with
  sections `s i` whose zero schemes have support `(W i)ᶜ`. The proof shows that `T` is noetherian,
  separated and integral with regular, hence factorial, local rings
  (`nonempty_d1Package_of_regular`), and takes each `W i` to be the complement of an effective
  Cartier divisor (`nonempty_d1Package_of_ufd`).
* `D2Prop`, proved by `d2Prop_holds` (`D2.lean`): for every `D1Package` `P`, index `i` and prime
  `p`, `1 ≤ h0 (BU hB1 hU).F.hom (P.L i) p`, that is `P.L i` has a nonzero section on the fibre at
  `p`. The general form is `D2.one_le_h0_of_support_eq`: for `f` proper and flat over a noetherian
  domain, an invertible sheaf with a section whose zero scheme has support the complement of a
  nonempty open has `1 ≤ h0` at every prime; it goes by semicontinuity (`isClosed_setOf_le_h0`)
  and the generic point.
* `D3Prop`, proved by `d3Prop_holds` (`D3.lean`): if every `P.L i` has `1 ≤ h0` at every prime,
  some invertible `L` (the tensor product of the `P.L i`, `fibreCond_tensorFin`) satisfies
  `FibreCond` at every prime: on the geometric fibre the cube of `L` has a projective presentation,
  and the map to projective space of every projective presentation of `L ^ (3 (m + 1))` there is
  finite. The fibre step is `fibreCond_of_section`: for `t : X ⟶ Spec k` with `k` algebraically
  closed, `t` proper, smooth and geometrically connected, `X` integral, and a commutative group
  structure on `X` over `k`, an invertible sheaf with a section whose zero locus misses the generic
  point and has complement inside an affine open satisfies both clauses (theorem of the square,
  and finiteness of the translation stabilizer of the zero locus, `finite_stab`).
* `C1Prop`, proved by `C1.c1Prop_holds` (`C1.lean`): `FibreCond` at `p` gives `C1Out`: some power
  `L ^ (3 (d + 1))` has constant `h0` on the fibres over a basic open containing `p`. The general
  form `C1.c1Out_of_fibreCond` takes `f` proper, flat and locally of finite presentation. It uses
  `φ^* O(1) ≅ L'³` for the finite map `φ` of the geometric presentation
  (`C1.nonempty_pullback_twist_iso`), Serre vanishing for `φ`, and openness of the locus where the
  higher fibre cohomology vanishes and `h0` takes a given value.
* `C2Prop`, proved by `c2Prop_holds` (`C2.lean`): `FibreCond` and `C1Out` at `p` give `C2Out`:
  some power `L ^ (3 (d + 1))` has a projective presentation over a basic open containing `p`
  (general form `C2Glue.c2Out_of_fibreCond`, for `f` proper and flat over a noetherian domain,
  through cohomology and base change for constant `h0`).
* `C3Prop`, proved by `c3Prop_holds` (`C3.lean`): `FibreCond` and `C2Out` at `p` give
  `LocRelAmple`: some power of `L` has an `AffineFrameCover` over a basic open containing `p`
  (general form `locRelAmple_of_c2Out`, for `f` proper). The map of the presentation is
  quasi-finite over `p`, hence (Zariski's main theorem, properness) finite over a smaller basic
  open, so the preimages of the standard charts there are affine.
* `GProp`, proved by `gProp_holds` (`G.lean`): if `L` is invertible and `LocRelAmple` holds at
  every prime, some power `L ^ (n + 1)` has an `AffineFrameCover` on all of `T`. Local sections
  extend after multiplying by a power of the function cutting out the basic open
  (`GGlue.exists_extend`, `GGlue.globalize`), and powers of a section have the same frame loci
  (`GGlue.isFrameOn_of_isFrameOn_pow`).
* `ZProp`, proved by `zProp` (`ZReduction.lean`): for every `hB1`, if the preimage of every affine
  open `U` of `X1 hB1` with `Γ(X1 hB1, U)` a domain has finite sets in affines, so does the total
  space `(leafD hB1).A.F.left`. The proof uses that the local rings of `X1 hB1` are regular
  (`x1_isRegularLocalRing_stalk`) and that its connected components are open and integral.
* `finiteSetsInAffines_of_affineFrameCover` (`Interfaces.lean`): for `f : T ⟶ Spec R` and a sheaf
  of modules `M` on `T` with an `AffineFrameCover`, `T` has finite sets in affines; the sections
  give a projective presentation whose map to `ProjGlue.PNR R N` is affine.
* `fsa_BU_of_interfaces` and `fsa_A1_of_interfaces` (`Interfaces.lean`): `D1Prop` to `GProp` give
  finite sets in affines for the total space of `BU hB1 hU`; with `ZProp` and
  `fsa_preimage_of_fsa_BU`, for `(leafD hB1).A.F.left`.
* `y3FullThreeRepZ30_of_printed_abproj` (`Interfaces.lean`): `Y3RouteA.Y3FullThreeRepZ30` from
  `XDV15.BuzzardXDV15Lit`, `MilneProp207 3`, `MilneRem84`, `BuzzardLemma22Full5`, `MilneThm125Pts`,
  `ZeroPreservingIsHomLN`, `MilneProp207 5` and the eight interface statements, through
  `y3FullThreeRepZ30_of_printed_xdv15_fsa`. `y3FullThreeRepZ30_of_printed_abproj_z`
  (`ZReduction.lean`) drops `ZProp` from the hypotheses, and
  `C1.y3FullThreeRepZ30_of_printed_abproj_zc1` (`C1.lean`) drops `ZProp` and `C1Prop`.
* `y3FullThreeRepZ30_of_printed_abproj_final` (`Assembly.lean`): `Y3RouteA.Y3FullThreeRepZ30` from
  `XDV15.BuzzardXDV15Lit`, `MilneProp207 3`, `MilneRem84`, `BuzzardLemma22Full5`,
  `MilneThm125Pts`, `ZeroPreservingIsHomLN` and `MilneProp207 5`, with all eight interface
  statements supplied by their proofs.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Interfaces.lean` | `SmoothNormal.Raynaud` | base changes `bc`, `h0`, `geomField`, `isClosed_setOf_le_h0`, `FibreCond`, `C1Out`, `C2Out`, `IsAffineFrameLocus`, `AffineFrameCover`, `LocRelAmple`, `X1`, `BU`, `D1Package`; the statements `D1Prop`, `D2Prop`, `D3Prop`, `C1Prop`, `C2Prop`, `C3Prop`, `GProp`, `ZProp`; the glue `finiteSetsInAffines_of_affineFrameCover`, `fsa_preimage_of_fsa_BU`, `fsa_BU_of_interfaces`, `fsa_A1_of_interfaces`; `y3FullThreeRepZ30_of_printed_abproj` |
| `Utils.lean` | `SmoothNormal.Raynaud` | `tensorPowFLTAddIso`, `tensorPowFLTMulIso`, `pullbackTensorPowFLTIso`, `ProjPresentation.ofIso`; regular local rings of `Spec ℤ[1/30]` and of the moduli scheme (`z30Base_isRegularLocalRing_stalk`, `x1_isRegularLocalRing_stalk`) |
| `Bridge.lean` | `SmoothNormal.Raynaud` | namespace `Y3Buzzard.AbProj.Bridge`: `isInvertible_iff_sheafOfModules_isInvertible`, `isFrameOn_self_iff_isFreeGenerator`, `tensorPowIsoTensorPowFLT` |
| `ZReduction.lean` | `Interfaces`, `Utils` | `isNoetherian_X1`, `compOpen`, `isIntegral_compOpen`, `exists_isAffineOpen_over_comp`, `zProp`, `y3FullThreeRepZ30_of_printed_abproj_z` |
| `D1.lean` | `Interfaces`, `Utils` | `nonempty_d1Package_of_ufd`, `nonempty_d1Package_of_regular`, `isLocallyNoetherian_X1`, `d1Prop_holds` |
| `D2.lean` | `Interfaces` | namespace `D2`: `one_le_h0_of_bot`, `one_le_h0_of_mem`, `one_le_h0_of_support_eq`; `d2Prop_holds` |
| `D3.lean` | `Interfaces`, `Utils` | `tensorFin`, `sectionTensorFin`, translations (`transl`, `finite_stab`), `sectionPow`, `fibreCond_of_section`, base change along towers, `exists_section_affine_compl`, `exists_section_of_one_le_h0`, `fibreCond_tensorFin`, `d3Prop_holds` |
| `C1.lean` | `Interfaces`, `Bridge`, `Utils`, `ZReduction` | namespace `Y3Buzzard.AbProj.C1`: `hFiber_zero_eq_h0`, `nonempty_pullback_twist_iso`, `exists_hFiber_eq_zero`, `c1Out_of_fibreCond`, `c1Prop_holds`, `y3FullThreeRepZ30_of_printed_abproj_zc1` |
| `C2.lean` | `G`, `C1` | namespace `C2Glue`: frames in finite combinations, `h0_bc_away`, `c2Out_of_h0`, `c2Out_of_fibreCond`; `c2Prop_holds` |
| `C3.lean` | `Interfaces`, `Utils` | frame loci inside charts, `quasiFiniteAt_of_fibreCond`, `exists_basicOpen_quasiFiniteAt`, `isFinite_morphismRestrict`, `affineFrameCover_of_presentation`, `locRelAmple_of_c2Out`, `c3Prop_holds` |
| `G.lean` | `Interfaces`, `Bridge`, `Utils` | namespace `GGlue`: restrictions and frames, `isFrameOn_of_isFrameOn_pow`, `exists_extend`, `globalize`; `gProp_holds` |
| `Assembly.lean` | `ZReduction`, `C1`, `D1`, `D2`, `D3`, `G`, `C2`, `C3` | `y3FullThreeRepZ30_of_printed_abproj_final` |

## Assumptions and open inputs

The directory's sources contain no `sorry` and declare no `axiom`. The eight interface proofs take
no hypotheses: `D1Prop` to `ZProp` quantify over every proof of `BuzzardThm21Cor23V15'`, so none
of them assumes that statement. The moduli statements take the seven printed rows as named
hypotheses:

* `XDV15.BuzzardXDV15Lit` (`../BuzzardXDV15/Leaf.lean`): Buzzard, Duke Math. J. 87 (1997),
  Thm 2.1 and Cor. 2.3 at `V₁(5)`, in fine-moduli form.
* `MilneProp207 3` and `MilneProp207 5` (`../Y3FullThreeRepZ30/TorsionRep.lean`): Milne, *Abelian
  Varieties* (1986), Prop. 20.7: multiplication by `n` on a false elliptic curve over a
  `ℤ[1/30]`-scheme is finite and étale.
* `MilneRem84` (`../BuzzardFrameRepTorsor5/Defs.lean`): Milne, Rem. 8.4, the count of `n`-torsion
  points at geometric points.
* `BuzzardLemma22Full5` and `MilneThm125Pts` (`../SerreRigidityZ30/Leaves.lean`): Buzzard,
  Lemma 2.2 at `N = 5`, and Milne, Thm 12.5 on points.
* `ZeroPreservingIsHomLN` (`../Y3FullThreeRepZ30/ActionMulCompat.lean`): Milne, Cor. 20.2(a) over
  locally noetherian bases.

At 9b5a86056 all seven are fields of `HDec.HSyn.OpenResearchLeaves90` (`buzzardXDV15Lit`,
`milneProp207At3`, `milneTorsionCount`, `buzzardLemma22Full5`, `milneThm125Pts`,
`milneZeroPreservingHomLN`, `milneProp207At5`), the type of the binder `r` of `frozenTarget`, and
`docs/one-proof/OPEN.md` lists all seven. `SmoothNormal.EGAIV17_5_7` and
`SmoothNormal.RaynaudLNM119Normal` are not hypotheses of anything in this directory, and at
9b5a86056 `OpenResearchLeaves90` has no field of either type.

Besides Mathlib and the moduli chain (`../SmoothNormal/` and the modules it imports), the proofs
use results of the vendored libraries under `ZInQKernel/Contrib/CloudW07JacobiansCurves/`,
`ZInQKernel/Contrib/CloudB3W16Torsion/`, `ZInQKernel/Contrib/CloudW02Connectedness/` and
`ZInQKernel/Contrib/TauCeti/`. Among them are the theorem of the square
(`AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso`), commutativity
of proper smooth geometrically irreducible group schemes
(`AlgebraicGeometry.isCommMonObj_of_isProper_of_smooth_of_geometricallyIrreducible`),
semicontinuity of `h0`
(`AlgebraicGeometry.Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField`),
affine complements of effective Cartier divisors
(`AlgebraicGeometry.Scheme.exists_isInvertible_support_eq_compl`), projective presentations from
covering frames (`AlgebraicGeometry.Scheme.Modules.exists_projPresentation_of_iSup_eq_top`) and
regularity of the local rings of smooth schemes
(`TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth`).

Readings. The sheaf-of-modules notions (`Scheme.Modules.IsInvertible`, `IsFrameOn`,
`ProjPresentation`, `tensorPowFLT`, `zeroSchemeIdeal`) are those of the vendored interface used by
the projective-presentation results; `Bridge.lean` proves that its invertibility notion agrees
with `SheafOfModules.IsInvertible`, and that a section over `U` is a frame on `U` exactly when it
is a `Scheme.Modules.IsFreeGenerator`; the cohomology and divisor results use those two notions.
`h0` is the dimension of the global sections on the fibre over the residue field, and
`isClosed_setOf_le_h0` checks that it is the dimension of the semicontinuity theorem. `FibreCond`,
`C1Out`, `C2Out`, `LocRelAmple` and `AffineFrameCover` are internal stages of the argument, not
readings of a source. The target `Y3RouteA.Y3FullThreeRepZ30` (`../Y3FullThreeZ30.lean`) and its
stated differences from the manuscript (proper instead of projective, the universal property on
locally noetherian bases, the polarization-free functor) are those of its definition; this
directory does not change them.

Research notes: `docs/research/leaf-fold-abproj-1202.md` records the generation `TailZ119` and
its copy chain `AbProjChain.lean`, summarizes the route `D1` to `G`, reports the checks on
`frozenTarget` (`#print axioms` gives `propext`, `Classical.choice` and `Quot.sound`; `sorryAx`
is absent from its closure), and in section 6 lists every constant of the three vendored libraries
`CloudW07JacobiansCurves`, `CloudB3W16Torsion` and `CloudW02Connectedness`, and of `TauCeti`, that
a declaration of these modules uses directly.

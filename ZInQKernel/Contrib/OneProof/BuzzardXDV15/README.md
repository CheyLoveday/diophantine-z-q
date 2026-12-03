# BuzzardXDV15: Buzzard's level-`V₁(5)` moduli theorem with his own level structures

This directory states Buzzard's Thm 2.1 and Cor. 2.3 at `U = V₁(5)` (K. Buzzard, *Integral models
of certain Shimura curves*, Duke Math. J. 87 (1997), read in the author's preprint) with his own
definitions of level structures, as the leaf `Y3Buzzard.XDV15.BuzzardXDV15Lit`, and proves that
this leaf, with `MilneProp207 5` and `GeomCard5`, implies `Y3Buzzard.BuzzardThm21Cor23V15'`.
`BuzzardThm21Cor23V15'` (`Y3FullThreeRepZ30/BuzzardLeaves2.lean`) states the same moduli property
over the concrete `V15` record: a `5`-torsion point killed by `ι(e5)` and nonzero at every
geometric point. The proof identifies Buzzard's level structures with these records through the
invariant `α ↦ α(diag(0,1))` of his proof of Lemma 2.2.

The chain first used it in `ZInQKernel/OneProof/H/TailZ110.lean`, which imports the umbrella
`../BuzzardXDV15.lean`: `Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15` fills the field
`y3FullThreeRepZ30` of `HDec.HSyn.OpenResearchLeaves80` from eight fields of
`OpenResearchLeaves82`; that generation removes `buzzardThm21Cor23V15` (of type
`BuzzardThm21Cor23V15'`) and `serreRigidityLevel3` and adds `buzzardXDV15Lit`,
`buzzardLemma22Full5` and `milneThm125Pts`. The next generation, `TailZ111.lean`, builds
`OpenResearchLeaves83` from `OpenResearchLeaves80` again and fills `y3FullThreeRepZ30` with
`Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`, which reaches `b1Prime_of_literal`
through `Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15_fsa` (`SmoothNormal/ChainFSA.lean`, another
importer of the umbrella); `TailZ110` stays imported as history. From `TailZ116.lean` on,
the route runs through a copy of that conversion: `TailZ116.lean` builds `OpenResearchLeaves87`
from `OpenResearchLeaves83CMJ`, and `HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj`
(`CMjReroute/Chain3.lean`), reached through `HDec.HSyn.sixContactMin_of_open104_cmj`, fills
`y3FullThreeRepZ30` with the same `y3FullThreeRepZ30_of_printed_raynaud`. At 682898088 the route
of `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) uses the copy
`openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk` (`VonKanelReroute/Chain7.lean`, reached from
`TailZ118.lean` through `ModuliHolReroute/Chain1.lean`), with the same filler, and the field
`buzzardXDV15Lit : Y3Buzzard.XDV15.BuzzardXDV15Lit` is carried up to
`HDec.HSyn.OpenResearchLeaves89` (`TailZ118.lean`), the type of the hypothesis `r` of
`frozenTarget` there.

At 583a46e94 `Main.lean` imports the generation `TailZ119.lean`, which removes
`egaIV1757SmoothNormal` and `raynaudLNM119Normal` and adds no field, and the route of `frozenTarget`
does not pass through `y3FullThreeRepZ30_of_printed_raynaud`. `frozenTarget` takes
`r : HDec.HSyn.OpenResearchLeaves90` and gets `ZInQ.SixContactMin` from
`HDec.HSyn.sixContactMin_of_open112 r t l` (`TailZ119.lean`), which converts `r` by
`HDec.HSyn.openResearchLeaves88_vk_h_ab_of_OpenResearchLeaves90` and passes it to the copy chain
`ZInQKernel/OneProof/H/AbProjChain.lean`. There
`HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab` fills `y3FullThreeRepZ30` with
`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final` (`AbelianProjective/Assembly.lean`)
of the seven printed rows `buzzardXDV15Lit`, `milneProp207At3`, `milneTorsionCount`,
`buzzardLemma22Full5`, `milneThm125Pts`, `milneZeroPreservingHomLN` and `milneProp207At5`. That
theorem applies `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj`
(`AbelianProjective/Interfaces.lean`), which calls `y3FullThreeRepZ30_of_printed_xdv15_fsa` with
its finiteness hypothesis `hA1` built by `Y3Buzzard.AbProj.fsa_A1_of_interfaces` from the eight
interface statements of the abelian-projective route; `y3FullThreeRepZ30_of_printed_xdv15_fsa`
applies `b1Prime_of_literal`. So at 583a46e94 the chain uses this directory through
`SmoothNormal/ChainFSA.lean`, which imports the umbrella and which
`AbelianProjective/Interfaces.lean` reaches through `SmoothNormal/Raynaud.lean` and
`SmoothNormal/Projective.lean`. The field `buzzardXDV15Lit` of `HDec.HSyn.OpenResearchLeaves90` is
open there, and `docs/one-proof/OPEN.md` lists it. The umbrella's third importer,
`RowsEga1757Bz22/BuzzardLemma22.lean` (`Y3Buzzard.buzzardLemma22Full5_of_xdv15`:
`BuzzardLemma22Full5` from `BuzzardXDV15Lit`, `MilneProp207 5` and `MilneRem84`), is imported at
583a46e94 only by `ZInQKernel/Contrib/AllContrib.lean` among the modules under `ZInQKernel/`, and is
not on the route of `frozenTarget`.

Declarations are in the namespace `Y3Buzzard.XDV15`, except the two theorems of the umbrella
(namespace `Y3Buzzard`).

## Main results

* `Y3Buzzard.b1Prime_of_literal` (umbrella): `BuzzardXDV15Lit`, `MilneProp207 5` and `GeomCard5`
  give `BuzzardThm21Cor23V15'`. It is `b1_of_literal` applied to `invOrb_locallySurjective` and
  to `buzzardXDV15_of_lit`.
* `Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15` (umbrella): `Y3RouteA.Y3FullThreeRepZ30` from
  `BuzzardXDV15Lit`, `MilneProp207 3`, `MilneRem84`, `BuzzardLemma22Full5`, `MilneThm125Pts`,
  `ZeroPreservingIsHomLN`, `ProjectiveFEC` and `MilneProp207 5`. It feeds `b1Prime_of_literal`
  (with `GeomCard5` from `geomCard5_of_rem84`) into `y3FullThreeRepZ30_of_printed_buzzard22`
  (`SerreRigidityZ30.lean`).
* `buzzardXDV15_of_lit` (`Leaf.lean`): under `MilneProp207 5`, `BuzzardXDV15Lit` implies
  `BuzzardXDV15`, the same statement with full level-5 structures recorded by their value at `1`.
  The universal object keeps `X` and `A`; the level structure moves along `levelStrLitEquiv`, an
  equivalence `LevelStrLit A ≃ LevelStr A` (the sheafification of evaluation at `1` on orbit
  presheaves), and each morphism clause moves along `levelFibreLit_iff` (for `O`-linear `h`).
* `b1_of_literal` (`Bridge.lean`): from `hsurj` (for every `S` over `Z30Base` and every `A`, the
  orbit invariant `invOrb A` is étale-locally surjective), `BuzzardXDV15`, `MilneProp207 5` and
  `GeomCard5`, `BuzzardThm21Cor23V15'` holds with the same `X` and `A`, the universal `V15`-point
  being `Φ` of the universal level structure.
* `invOrb_locallyInjective` (`LocInj.lean`): under `BuzzardFrameRepTorsor 5` (the frame scheme
  is an étale `(O/5O)ˣ`-torsor), `[P] ↦ ι(1 - e5) P` is locally injective for the étale topology
  on `S`-schemes. `Bridge.lean` obtains the torsor from
  `Y3Buzzard.buzzardFrameRepTorsor5_of_milne` (`BuzzardFrameRepTorsor5.lean`).
* `invOrb_locallySurjective` (`LocSurj.lean`): under `MilneProp207 5` and `GeomCard5`, the same
  invariant is étale-locally surjective, on the cover by agreement loci inside `U ×_S Z`.
* `v15_isSheaf` (`Sheaf.lean`): the `V15`-points `V15Sub A` form an étale sheaf on `S`-schemes;
  `v15SubEquiv` identifies their value at `S` with the record `V15 A`.
* `levelPre_iso_of_locallyBijective` (`Defs.lean`): if `V15Sub A` is an étale sheaf and
  `invOrb A` is locally injective and locally surjective, the induced map from `LevelPre A` (the
  étale sheafification of the orbit presheaf) to `V15Sub A` is an isomorphism. `Φ_bijective`
  (`BaseChange.lean`): under the same hypotheses, `Φ A` from `LevelStr A` to the `V15`-points
  over `S` is bijective.
* `levelFibre_iff` (`BaseChange.lean`): for a cartesian `O`-linear square `h` over `g` and the
  same hypotheses on `A` and `A'`, the third bullet of Buzzard's morphisms (`LevelFibre`) holds
  iff `h` carries `Φ` of `α'` to the pullback along `g` of `Φ` of `α`. `psiH_unique`: the
  isomorphism of sheaves in that bullet is determined by its compatibility with frames.
* `kappa5` (`Kappa5.lean`): a ring isomorphism `M₂(F₅) ≃+* O/5O` sending `e₁₁, e₁₂, e₂₁, e₂₂`
  to `e5`, `X`, `Y`, `1 - e5`. `mem_H5_iff`: `δ ∈ H5` iff the second row of `kappa5⁻¹ δ` is
  `(0, 1)`. `V15Group_eq_H5` (`Leaf.lean`): Buzzard's group `H = κ⁻¹{(a b; 0 1)}` is `H5`.
* `litFramesIso` (`LitFrames.lean`): if multiplication by `5` on `A` is étale, evaluation at
  `1` is a natural isomorphism from literal frames (`LitFrame`, Def. 1.1: `O`-linear
  isomorphisms `(O/5O)_T ≅ A[5]_T`) to `Frames5 A`, with inverse `P ↦ (q ↦ ι(q) P)`;
  `litOrbitsIso` is the same on `H5`-orbits.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Defs.lean` | `BuzzardFrameRepTorsor5` (umbrella) | `etaleOver`, `f5`, `H5`, `Frames5`, `Orbits5`, `LevelPre`, `LevelStr`, `LevelFibre`, `BuzzardXDV15`, `V15Sub`, `B5Bridge`, `invFrame`, `invOrb`, `levelPre_iso_of_locallyBijective` |
| `Kappa5.lean` | `Defs`, `BuzzardFrameRepTorsor5.GeomFree5` | matrix units in `O/5O`, `kappa5`, `kappa5_e11`, `kappa5_e22`, `mem_H5_iff` |
| `LitFrames.lean` | `Defs` | `LitFrame`, `LitFrames5`, `evalEquiv`, `litFramesIso`, `LitFrame.act`, `LitOrbits5`, `litOrbitsIso`, `litFramesIsoMilne`, `litOrbitsIsoMilne` |
| `Leaf.lean` | `Defs`, `LitFrames`, `Kappa5` | `V1GL5`, `kappaGL5`, `V15Group`, `V15Group_eq_H5`, `LitOrbitsV`, `LevelPreLit`, `LevelStrLit`, `LevelFibreLit`, `BuzzardXDV15Lit`, `levelStrLitEquiv`, `levelFibreLit_iff`, `buzzardXDV15_of_lit` |
| `Sheaf.lean` | `Defs` | `v15_isSheaf`, `v15SubEquiv` |
| `LocInj.lean` | `Defs` | `mem_H5_of_inv_eq`, `invOrb_locallyInjective` |
| `LocSurj.lean` | `Defs` | linear algebra at a geometric point, `LocSurj.exists_unit_at`, `LocSurj.exists_agree_loci`, `LocSurj.imageSieve_mem`, `invOrb_locallySurjective` |
| `BaseChange.lean` | `Defs` | `levelIso`, `Φ`, `Φ_bijective`, `v15Map_app_bijective`, `v15Iso`, `psiH`, `psiH_unique`, `levelFibre_iff` |
| `Bridge.lean` | `Defs`, `Sheaf`, `LocInj`, `BaseChange`, `Kappa5`, `BuzzardFrameRepTorsor5` (umbrella) | `b1_of_literal` |
| `../BuzzardXDV15.lean` (umbrella) | `Bridge`, `LocSurj`, `Leaf`, `SerreRigidityZ30` | `b1Prime_of_literal`, `y3FullThreeRepZ30_of_printed_xdv15` |

The directory's sources contain no `sorry` and declare no `axiom`. There is no `#print axioms`
file.

## What is assumed

* **The leaf `BuzzardXDV15Lit`** (`Leaf.lean`) is a definition, not proved. It asks for `X` over
  `Spec ℤ[1/30]`, proper, smooth of relative dimension 1, with a closed immersion into some
  `PN N` over the base, and a false elliptic curve over `X` with a literal level structure,
  universal in fine-moduli form: every object over `S` has a morphism to it over exactly one
  `g : S ⟶ X`, and that morphism is unique given `g`. Its docstring records the readings:
  "algebraic stack" and "regular" are dropped; "projective" is the closed immersion (EGA II
  (5.5.4)(ii) over the affine base); over the empty base every clause holds trivially. The
  docstring of `LevelFibreLit` records that the first two bullets of Buzzard's morphisms are a
  cartesian square with an `O`-linear `h`, which agrees with Buzzard's by Milne, *Abelian
  Varieties* (1986), Cor. 20.2(a), cited and not formalized here.
* **`κ`.** Buzzard fixes an isomorphism `κ` once and for all; the leaf uses `kappa5⁻¹` modulo 5.
  The argument that this is the reduction of an admissible `κ` (Skolem–Noether, then a lift to
  `GL₂(ℤ₅)`) is in the docstring of `kappaGL5`, not in Lean.
* **Further inputs.** `MilneProp207 5` (Milne 1986, Prop. 20.7: `ι(5)`, multiplication by `5`,
  is finite and étale) and `GeomCard5` (`625` points of `5`-torsion at each geometric point;
  `y3FullThreeRepZ30_of_printed_xdv15` takes it from `MilneRem84` by `geomCard5_of_rem84`).
  `BuzzardFrameRepTorsor 5` is not an extra input: `Bridge.lean` derives it from these two. At
  583a46e94, in `HDec.HSyn.OpenResearchLeaves90` (`TailZ119.lean`), `MilneProp207 5` and
  `MilneRem84` are the fields `milneProp207At5` and `milneTorsionCount`.
* **`B5Bridge`** (`Defs.lean`) is the statement
  `BuzzardXDV15 → MilneProp207 5 → GeomCard5 → BuzzardThm21Cor23V15'`. No declaration is stated
  with this type; the form the chain uses is `b1Prime_of_literal`, with `BuzzardXDV15Lit` in place
  of `BuzzardXDV15` (at 583a46e94 through `Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15_fsa`,
  `SmoothNormal/ChainFSA.lean`).
* **Projectivity.** `y3FullThreeRepZ30_of_printed_xdv15` takes `ProjectiveFEC`.
  `TailZ111.lean` removes the bundle field `projectiveFalseEllipticCurve`: on the route of
  `y3FullThreeRepZ30_of_printed_raynaud` (directory `SmoothNormal`), the leaves
  `Y3Buzzard.SmoothNormal.EGAIV17_5_7` and `Y3Buzzard.SmoothNormal.RaynaudLNM119Normal` (fields
  `egaIV1757SmoothNormal` and `raynaudLNM119Normal`) take its place. `TailZ119.lean` removes those
  two fields as well; at 583a46e94 the route takes `y3FullThreeRepZ30` from
  `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`, which takes neither
  `ProjectiveFEC` nor the two leaves.

`docs/research/y3-adversarial-readings.md`, section 9 (unit U11), records a reading of
`Leaf.lean`, `LitFrames.lean` and `Kappa5.lean` against page images of Buzzard's preprint and of
EGA II, with the two unstated steps above (comparison maps and the empty base) and the `κ`
lifting argument; the docstring changes that followed are at
`ec7ac6e020c45b9701b5f17bd71beed4362b837f`. The same note says the leaf replaces
`BuzzardThm21Cor23V15'`, which had rested on an unprinted dictionary between Buzzard's level
structures and the `V15` record; here that passage is a Lean proof (`b1Prime_of_literal`), under
`MilneProp207 5` and `GeomCard5`.

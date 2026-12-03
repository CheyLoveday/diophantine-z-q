# BuzzardFrameRepTorsor5: full level-5 frames from Milne's Prop. 20.7 and Remark 8.4

`Y3Buzzard.BuzzardFrameRepTorsor 5` (`Y3FullThreeRepZ30/BuzzardLeaves2.lean`) is the Lean form of
Buzzard's sentence after Def. 1.1 (Duke Math. J. 87 (1997), §1), printed without proof: for a
false elliptic curve `A` over a `Z[1/30]`-scheme `S` there is a closed subscheme `Z` of `A`,
finite, étale and surjective over `S`, whose `T`-points are exactly the generators of the
5-torsion, with an action of `(O/5O)ˣ` compatible with `ι` whose action relation is the kernel
pair of `Z → S`. This directory proves it from two statements of Milne's *Abelian Varieties*
(1986): Prop. 20.7 at `n = 5` (`MilneProp207 5`) and the count of Remark 8.4 (`MilneRem84`,
which gives `GeomCard5`). `ZInQKernel/OneProof/H/TailZ109.lean` imports the umbrella module and
fills the field `y3FullThreeRepZ30` by `Y3Buzzard.y3FullThreeRepZ30_of_printed_rem84`. Later
generations fill that field by other theorems (`TailZ110`, `TailZ111`, and `TailZ119` through its
copy chain `ZInQKernel/OneProof/H/AbProjChain.lean`), which still use
`buzzardFrameRepTorsor5_of_milne` and the other results below, so at 583a46e94 Buzzard's unproved
sentence is not an input of the chain. The directory's declarations are in the namespace
`Y3Buzzard`, and names below are given relative to it.

## Main results

- `buzzardFrameRepTorsor5_of_milne (hM5 : MilneProp207 5) (hC5 : GeomCard5) :
  BuzzardFrameRepTorsor 5` (umbrella `BuzzardFrameRepTorsor5.lean`): the composite of
  `geomFree5_of_card`, `LevelM.frameRepM_of 5` and `frameRepTorsor_of_rep 5` below.
- `y3FullThreeRepZ30_of_printed_milne5` and `y3FullThreeRepZ30_of_printed_rem84` (umbrella):
  `Y3RouteA.Y3FullThreeRepZ30` from `BuzzardThm21Cor23V15'`, `MilneProp207 3`,
  `SerreRigidityLevel3'`, `ZeroPreservingIsHomLN`, `ProjectiveFEC` and `MilneProp207 5`, together
  with `GeomCard3` and `GeomCard5` (eight inputs) or with `MilneRem84` alone (seven inputs).
- `geomCard3_of_rem84` and `geomCard5_of_rem84` (`Defs.lean`): `MilneRem84` gives the counts
  `GeomCard3` and `GeomCard5`, since 3 and 5 are nonzero in a field that receives a map from
  `Z[1/30]` (`natCast_ne_zero_of_Z30`, `ringHomOfPoint`).
- `geomFree5_of_card (h : GeomCard5) : GeomFreeM 5` (`GeomFree5.lean`): if the 5-torsion of every
  geometric fibre has 625 points, it has a generator. The elements `GF5.mE = 3 + 2k`,
  `GF5.mX = 2 - i + (1 + j)/2` and `GF5.mY = -2i - j` behave modulo `5O` as the matrix units
  `e₁₁`, `e₁₂`, `e₂₁` of `M₂(F₅)` (`GF5.rel_EE` to `GF5.rel_EYX`). They split the 5-torsion
  into two halves of 25 points, and the orbit map `O/5O → A[5]` of a suitable point is a
  surjection between sets of 625 elements (`GF5.card_OMod5`, `GF5.OAct.exists_gen`).
- `LevelM.frameRepM_of (M : ℕ) [NeZero M] (hM : MilneProp207 M) (hF : GeomFreeM M) :
  BuzzardFrameRep M` (`FrameRepM.lean`): the generators of the `M`-torsion form a closed
  subscheme `Z` of `A`, finite, étale and surjective over the base, whose `T`-points are exactly
  the generators. `Z` is `A[M]` minus the loci `K a` (`a ∉ MO`) where `ι(a)` vanishes; each `K a`
  is open and closed because `A[M] → S` is finite étale, and the union is finite because `O/MO`
  is. `LevelM.frameRepM_three (hM : MilneProp207 3) (hF : GeomFree3)` is the case `M = 3`.
- `frameRepTorsor_of_rep (M : ℕ) [NeZero M] (h : BuzzardFrameRep M) : BuzzardFrameRepTorsor M`
  (`Torsor.lean`), with no further hypothesis: `FrameTorsor.frameAct` lets `(O/MO)ˣ` act on `Z`
  by lifts of `ι(σ g)`, and `FrameTorsor.isPullback_act` shows that the action relation is the
  kernel pair of `Z → S`, since the comparison map `∐_g Z → Z ×_S Z` is a surjective open
  immersion (`FrameTorsor.cmpMap_isIso`).
- `iota_injective (hR : MilneRem84) (S : Over Z30Base) (A : FEC S.left) [Nonempty S.left] :
  Function.Injective A.iota` (`IotaInjective.lean`): over a nonempty base the quaternionic action
  of a false elliptic curve is injective, as Buzzard's definition asks; the proof uses that the
  norm form of `B = (2, -3)_ℚ` is anisotropic (descent modulo 3). `iota_eq_of_isEmpty` shows that
  the nonempty hypothesis is needed.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Defs.lean` | `Y3FullThreeRepZ30.FrameRep3Card`, `Y3FullThreeRepZ30.FrameAction` | `MilneRem84`, `GeomCard5`, `GeomFreeM`, `natCast_ne_zero_of_Z30`, `ringHomOfPoint`, `geomCard3_of_rem84`, `geomCard5_of_rem84` |
| `FrameRepM.lean` | `Y3FullThreeRepZ30.FrameRep3`, `Defs` | `LevelM.WM`, `LevelM.KM`, `LevelM.UM`, `LevelM.iM`, `LevelM.charM`, `LevelM.surjM`, `LevelM.frameRepM_of`, `LevelM.frameRepM_three` |
| `GeomFree5.lean` | `Y3FullThreeRepZ30.OrderMod`, `.BuzzardLeaves`, `.TorsionRep`, `.FrameAction`, `Defs` | the matrix units `GF5.mE`, `GF5.mX`, `GF5.mY`, `GF5.card_OMod5`, `GF5.OAct` and `GF5.OAct.exists_gen`, `GF5.fecAct`, `geomFree5_of_card` |
| `Torsor.lean` | `Y3FullThreeRepZ30.BuzzardLeaves`, `.BuzzardLeaves2`, `.OrderMod`, `.FrameRep3`, `.FrameModuli`, `.FrameAction`, `.ActionRelation` | `FrameTorsor.frameAct`, freeness `FrameTorsor.eq_of_frameActHom_eq`, transitivity `FrameTorsor.exists_frameActHom`, `FrameTorsor.cmpMap_isIso`, `FrameTorsor.isPullback_act`, `frameRepTorsor_of_rep` |
| `IotaInjective.lean` | `Y3FullThreeRepZ30.BuzzardLeaves`, `.OrderMod`, `.FrameRep3`, `Defs` | `iotaInj_conj`, `iotaInj_eq_zero`, `iota_injective`, `iota_eq_of_isEmpty` |

The umbrella `ZInQKernel/Contrib/OneProof/BuzzardFrameRepTorsor5.lean` imports `Defs`,
`FrameRepM`, `GeomFree5`, `Torsor` and `Y3FullThreeRepZ30`, and states
`buzzardFrameRepTorsor5_of_milne`, `y3FullThreeRepZ30_of_printed_milne5` and
`y3FullThreeRepZ30_of_printed_rem84`. It does not import `IotaInjective.lean`. The directory's
sources contain no `sorry` and declare no `axiom`.

Importers outside the directory, all of them at 583a46e94:

- the umbrella: `BuzzardXDV15/Bridge.lean`, `BuzzardXDV15/Defs.lean`,
  `RowsEga1757Bz22/BuzzardLemma22.lean`, `SerreRigidityZ30/Chain.lean` and
  `ZInQKernel/OneProof/H/TailZ109.lean`;
- `Defs.lean`: `SerreRigidityZ30/Leaves.lean` and `SerreRigidityZ30/Rigidity.lean`;
- `GeomFree5.lean`: `BuzzardXDV15/Kappa5.lean` and `SerreRigidityZ30/Rigidity.lean`;
- `IotaInjective.lean`: `SerreRigidityZ30/Rigidity.lean`.

## How the chain uses it

`TailZ109` removes `y3FullThreeRepZ30` and adds seven leaves, among them `milneTorsionCount`
(`MilneRem84`) and `milneProp207At5` (`MilneProp207 5`); at 583a46e94 it is the only generation
whose code calls `y3FullThreeRepZ30_of_printed_rem84`. Later generations fill the field by other
theorems. `TailZ110` fills it by `y3FullThreeRepZ30_of_printed_xdv15` and removes
`buzzardThm21Cor23V15` and `serreRigidityLevel3`. `TailZ111` fills it by
`SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud` and removes `projectiveFalseEllipticCurve`.
From `TailZ114` to `TailZ118`, the route reached the same Raynaud filler through copy chains:
`HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj`
(`ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean`) fills `y3FullThreeRepZ30` by
`SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`, and at 682898088 the route of `frozenTarget`
(`TailZ118.lean`, through `ModuliHolReroute/Chain1.lean`) uses its copy
`openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk` (`VonKanelReroute/Chain7.lean`), which does
the same. `TailZ119` removes the research fields `egaIV1757SmoothNormal` and
`raynaudLNM119Normal`, which the chain read only as two arguments of the Raynaud filler, and adds
no leaf; its copy chain `ZInQKernel/OneProof/H/AbProjChain.lean` carries the change down to the
reader. At 583a46e94, `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) gets
`ZInQ.SixContactMin` from `HDec.HSyn.sixContactMin_of_open112` (`TailZ119.lean`), which goes
through the copies `HDec.HSyn.sixContactMin_of_open110_vk_h_ab`, `sixContactMin_of_open109_vk_h_ab`
and `sixContactMin_of_open104_cmj_vk_ab` (`AbProjChain.lean`); the last of these calls
`HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab`, which fills
`y3FullThreeRepZ30` by `AbProj.y3FullThreeRepZ30_of_printed_abproj_final`
(`ZInQKernel/Contrib/OneProof/AbelianProjective/Assembly.lean`) of the seven printed rows
`buzzardXDV15Lit`, `milneProp207At3`, `milneTorsionCount`, `buzzardLemma22Full5`,
`milneThm125Pts`, `milneZeroPreservingHomLN` and `milneProp207At5`. That theorem passes through
`AbProj.y3FullThreeRepZ30_of_printed_abproj` (`AbelianProjective/Interfaces.lean`) to
`y3FullThreeRepZ30_of_printed_xdv15_fsa` (`SmoothNormal/ChainFSA.lean`), so at 583a46e94 the
directory is still on the route of `frozenTarget`, through these uses:

- `BuzzardXDV15/Bridge.lean`: `XDV15.b1_of_literal` uses `buzzardFrameRepTorsor5_of_milne`.
  `b1Prime_of_literal` (`BuzzardXDV15.lean`) passes it `GeomCard5`, which
  `SmoothNormal/ChainFSA.lean` supplies by `geomCard5_of_rem84` in
  `y3FullThreeRepZ30_of_printed_xdv15_fsa`.
- `SmoothNormal/ChainFSA.lean`: `y3FullThreeRepZ30_of_printed_milne5_z30_fsa` uses
  `buzzardFrameRepTorsor5_of_milne`, and `y3FullThreeRepZ30_of_printed_rem84_z30_fsa` uses
  `geomCard3_of_rem84` and `geomCard5_of_rem84`.
- `BuzzardXDV15/LocSurj.lean`: `XDV15.LocSurj.imageSieve_mem` uses `LevelM.frameRepM_of 5` with
  `geomFree5_of_card`.
- `SerreRigidityZ30/Rigidity.lean`: `serreRigidityFibreZ30_of_leaves` uses `iota_injective`,
  `geomFree5_of_card` and `geomCard5_of_rem84`.
- `BuzzardXDV15/Kappa5.lean` and `BuzzardXDV15/Defs.lean` use the matrix units, `GF5.card_OMod5`
  and the action `GF5.fecAct`.

`SerreRigidityZ30/Chain.lean` also imports the umbrella: its
`y3FullThreeRepZ30_of_printed_milne5_z30` and `y3FullThreeRepZ30_of_printed_rem84_z30` use
`buzzardFrameRepTorsor5_of_milne`, `geomCard3_of_rem84` and `geomCard5_of_rem84`.
`SerreRigidityZ30/Leaves.lean` imports `Defs.lean`. `RowsEga1757Bz22/BuzzardLemma22.lean` imports
the umbrella: its `buzzardLemma22Full5_of_xdv15` uses `buzzardFrameRepTorsor5_of_milne`,
`geomCard5_of_rem84` and `geomFree5_of_card`. At 583a46e94 the only module under `ZInQKernel/`
that imports it is `ZInQKernel/Contrib/AllContrib.lean`, and `buzzardLemma22Full5` is still a
field of `HDec.HSyn.OpenResearchLeaves90`.

## What is assumed

Together, `buzzardFrameRepTorsor5_of_milne` (with `geomCard5_of_rem84` for its hypothesis
`GeomCard5`) and `iota_injective` rest on two named Props, both fields of
`HDec.HSyn.OpenResearchLeaves90` (`ZInQKernel/OneProof/H/TailZ119.lean`), the type of the
hypothesis `r` of `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) at 583a46e94;
`docs/one-proof/OPEN.md` lists both as open leaves there.

1. `MilneRem84` (`Defs.lean`, field `milneTorsionCount`): Milne, Remark 8.4 with Thm 8.2, at
   `g = 2`: at a geometric point whose characteristic does not divide `n`, the `n`-torsion of a
   false elliptic curve over a `Z[1/30]`-scheme has `n ^ 4` points. The dimension 2 comes from
   the field `SmoothOfRelativeDimension 2` of `FEC`; that a geometric fibre is an abelian variety
   is a reading of Milne's §20 definition of an abelian scheme.
2. `MilneProp207 5` (`Y3FullThreeRepZ30/TorsionRep.lean`, field `milneProp207At5`): `ι(5)` is
   finite and étale for every false elliptic curve over a `Z[1/30]`-scheme.

`GeomCard5` and `GeomFreeM 5` are intermediate statements, proved from these. The two theorems
for `Y3RouteA.Y3FullThreeRepZ30` in the umbrella also take the other inputs listed above. The
reading of `MilneRem84` against Milne's text is recorded in
`docs/research/y3-adversarial-readings.md`, section 7 (unit U8), which also notes that
`buzzardFrameRepTorsor5_of_milne` derives `BuzzardFrameRepTorsor 5` from `MilneProp207 5` and
`GeomCard5`; unit U2 there is the reading of Buzzard's sentence, on which, at 583a46e94, the
chain does not rely. The statement of `BuzzardFrameRepTorsor` and the reading of Buzzard's frames
are in `ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/README.md` (B-4), and the injectivity of
`ι` in the same README (B-1).

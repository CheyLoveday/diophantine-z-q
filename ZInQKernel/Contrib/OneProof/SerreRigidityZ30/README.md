# SerreRigidityZ30: rigidity at level three on geometric fibres over `Z[1/30]`

The level-three moduli argument behind `Y3RouteA.Y3FullThreeRepZ30` needs rigidity at level
three: an `O`-linear automorphism of a false elliptic curve that fixes a generator of the
3-torsion of a geometric fibre fixes every point of that fibre. The input this directory replaces,
`SerreRigidityLevel3'` (`../Y3FullThreeRepZ30/BuzzardLeaves2.lean`), goes through Buzzard's
principal polarization and Milne's Prop. 17.5(b). This directory needs rigidity only on geometric
fibres over `Z[1/30]` (`SerreRigidityFibreZ30`), proves that form from Buzzard's Lemma 2.2 at
`N = 5` (`BuzzardLemma22Full5`), Milne's Theorem 12.5 on points (`MilneThm125Pts`), Milne's
Remark 8.4 (`MilneRem84`) and `ZeroPreservingIsHomLN`, and repeats the chain of proofs of
`Y3RouteA.Y3FullThreeRepZ30` with it in place of `SerreRigidityLevel3'`. Every declaration is in
the namespace `Y3Buzzard` (the 3-adic lemmas in `Y3Buzzard.ThreeAdic`, the helpers of
`Rigidity.lean` in `Y3Buzzard.SR30`).

It serves the field `y3FullThreeRepZ30` of the bundle `HDec.HSyn.OpenResearchLeaves80`
(`ZInQKernel/OneProof/H/TailZ108.lean`). `ZInQKernel/OneProof/H/TailZ110.lean` removed the fields
`buzzardThm21Cor23V15` and `serreRigidityLevel3`, added `buzzardXDV15Lit`, `buzzardLemma22Full5`
and `milneThm125Pts`, and filled `y3FullThreeRepZ30` with `y3FullThreeRepZ30_of_printed_xdv15`
(`../BuzzardXDV15.lean`), which applies this directory's `y3FullThreeRepZ30_of_printed_buzzard22`.
`ZInQKernel/OneProof/H/TailZ111.lean` removed `projectiveFalseEllipticCurve` (the `ProjectiveFEC`
input), added `egaIV1757SmoothNormal` and `raynaudLNM119Normal`, and filled `y3FullThreeRepZ30`
with `SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud` (`../SmoothNormal/Raynaud.lean`)
instead. That theorem reaches `serreRigidityFibreZ30_of_printed` (umbrella) and `hfix_z30`
(`Chain.lean`) through `y3FullThreeRepZ30_of_printed_xdv15_fsa` (`../SmoothNormal/ChainFSA.lean`,
which imports the umbrella), whose `_fsa` copies take a finite-sets-in-affines hypothesis in place
of `ProjectiveFEC`; it does not use `y3FullThreeRepZ30_of_printed_buzzard22` or the declarations
of `Chain.lean` from `quotientDataOfLeaves_z30` on, all of which take `ProjectiveFEC`. See
`../SmoothNormal/README.md` and `../BuzzardXDV15/README.md`.

At b9d94c034 the route of `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) ran from
`HDec.HSyn.sixContactMin_of_open111` (`ZInQKernel/OneProof/H/TailZ118.lean`) through
`../ModuliHolReroute/Chain1.lean` to
`HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk` (`../VonKanelReroute/Chain7.lean`),
which fills the field `y3FullThreeRepZ30` of `HDec.HSyn.OpenResearchLeaves80CMJ_vk`, a rerouted
variant of `OpenResearchLeaves80` with the same `y3FullThreeRepZ30` field, with
`SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`. So on that route
the chain used `serreRigidityFibreZ30_of_printed` and `hfix_z30` from this directory, and
`TailZ110`'s filler `y3FullThreeRepZ30_of_printed_xdv15` is off it.

At 9b5a86056 that route is replaced. `ZInQKernel/OneProof/H/TailZ119.lean` removed the fields
`egaIV1757SmoothNormal` and `raynaudLNM119Normal` with no new field, and `frozenTarget` gets
`ZInQ.SixContactMin` from `HDec.HSyn.sixContactMin_of_open112 r t l` (`TailZ119.lean`); its bundle
`HDec.HSyn.OpenResearchLeaves90` is the type of the hypothesis `r`. The copy chain
`ZInQKernel/OneProof/H/AbProjChain.lean` carries the route through `_ab` copies of the bundles and
theorems of `../ModuliHolReroute/Chain1.lean` and `../VonKanelReroute/Chain7.lean` to
`HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab`, which fills the field
`y3FullThreeRepZ30` of `OpenResearchLeaves80CMJ_vk` with
`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final` (`../AbelianProjective/Assembly.lean`)
in place of `SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`, which is off the route. That
theorem takes `XDV15.BuzzardXDV15Lit`, `MilneProp207 3`, `MilneRem84`, `BuzzardLemma22Full5`,
`MilneThm125Pts`, `ZeroPreservingIsHomLN` and `MilneProp207 5`, and applies
`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj` (`../AbelianProjective/Interfaces.lean`),
which applies `y3FullThreeRepZ30_of_printed_xdv15_fsa` (`../SmoothNormal/ChainFSA.lean`) with the
finite-sets-in-affines hypothesis built from the eight interface statements of
`../AbelianProjective/`. So at 9b5a86056 the chain uses `serreRigidityFibreZ30_of_printed`
(umbrella) and `hfix_z30` (`Chain.lean`) from this directory: `ChainFSA.lean` imports the umbrella
and applies them in `y3FullThreeRepZ30_of_printed_buzzard22_fsa` and
`quotientDataOfLeaves_z30_fsa`. `y3FullThreeRepZ30_of_printed_buzzard22` and the declarations of
`Chain.lean` from `quotientDataOfLeaves_z30` on stay off the route.

At 9b5a86056, outside the directory, `../RowsEga1757Bz22/BuzzardLemma22.lean` imports
`Leaves.lean`, and `../BuzzardXDV15.lean` and `../SmoothNormal/ChainFSA.lean` import the umbrella
`../SerreRigidityZ30.lean`; no module under `ZInQKernel/OneProof/` imports `ThreeAdic.lean`,
`Leaves.lean`, `Rigidity.lean`, `Chain.lean` or the umbrella directly (`TailZ110` imports
`../BuzzardXDV15.lean`; `TailZ111` imports `../SmoothNormal/Raynaud.lean`, which reaches the
umbrella through `Projective.lean` and `ChainFSA.lean`; `TailZ119` and `H/AbProjChain.lean` import
`../AbelianProjective/Assembly.lean`, which reaches `Raynaud.lean` through the modules of
`../AbelianProjective/` that import it, among them `Interfaces.lean`).

## Main results

* `ThreeAdic.fixes_threePow` (`ThreeAdic.lean`): let `G` be a commutative group whose
  `3 ^ j`-torsion has exactly `3 ^ (r * j)` elements for every `j`. A monoid endomorphism `φ` of
  `G` with `φ^[m] = id` for some `m > 0` that fixes every `x` with `x ^ 3 = 1` fixes every element
  killed by some `3 ^ n`. The proof splits `m`: `fixes_of_coprime` handles `3 ∤ m` in any
  commutative group; `fixes_of_cube` handles `φ ^ 3` trivial on 3-power torsion, using the count
  through `exists_cube_root`; strong induction on `m` joins them. The argument uses that `3` is
  odd (the module docstring notes that the analogue for `2` is false).
* `ThreeAdicStmt` (`Rigidity.lean`) is that statement as a `Prop`; `threeAdicStmt_holds`
  (umbrella) proves it from `ThreeAdic.fixes_threePow`.
* `SerreRigidityFibreZ30` (`Leaves.lean`, a definition): for every algebraically closed field `k`
  with a morphism `Spec k ⟶ Z30Base`, every false elliptic curve `A` over `Spec k`, every
  automorphism `θ` of `A.F` commuting with every `ι(a)`, and every `k`-point `P` generating the
  3-torsion (`IsGenAt 3`), if `θ` fixes `P` then `θ` fixes every `k`-point.
* `serreRigidityFibreZ30_of_leaves` (`Rigidity.lean`): `SerreRigidityFibreZ30` from
  `ThreeAdicStmt`, `BuzzardLemma22Full5`, `MilneThm125Pts`, `MilneRem84` and
  `ZeroPreservingIsHomLN`. `θ` fixes the unit section (it commutes with `ι(0)`), so
  `ZeroPreservingIsHomLN` makes it a homomorphism; `θ` permutes the 625 points of the 5-torsion
  (`MilneRem84`), so some power `θ^m` fixes a generator of it (`SR30.exists_iterate_eq`), and
  `BuzzardLemma22Full5` gives `θ^m = 1`; the counts `3 ^ (4 * j)` of the `3 ^ j`-torsion from
  `MilneRem84` and `ThreeAdicStmt` make `θ` trivial on 3-power torsion; `MilneThm125Pts` at
  `l = 3` gives `θ = 1`.
* `serreRigidityFibreZ30_of_printed` (umbrella): `SerreRigidityFibreZ30` from
  `BuzzardLemma22Full5`, `MilneThm125Pts`, `MilneRem84` and `ZeroPreservingIsHomLN`.
* `Chain.lean`, each declaration a copy of a counterpart with `SerreRigidityFibreZ30` in place of
  `SerreRigidityLevel3'`:
  * `actionTot_fixes_fibre_z30`: for the level-(5,3) moduli datum `M : Moduli35`,
    `δ : Y3OrderMod.G 5`, a geometric point `s` of `M.X` fixed by the action of `δ`, and a false
    elliptic curve `As` over `Spec k` given with an `O`-compatible pullback square onto the fibre
    of `M.A` over `s`, `actionTot M δ` fixes every point of that fibre. It takes
    `ringChar k ≠ 2` and `ringChar k ≠ 3` and does not use them.
  * `fixedPointFree_geom_z30`, `fixedPointFree_z30`, `hfix_z30`: under `SerreRigidityFibreZ30` and
    `FECGeomFibre`, for `δ ≠ 1` every scheme mapping into the fixed locus of `ρ M δ` is empty.
  * `quotientDataOfLeaves_z30`, `Y_proper_smooth_z30` (the quotient by `G 5` is proper and smooth
    of relative dimension 1 over `Z[1/30]`, under the hypotheses it lists), `y3Packet_of_parts_z30`.
  * `y3FullThreeRepZ30_of_printed_z30`, `y3FullThreeRepZ30_of_printed_min_z30`,
    `y3FullThreeRepZ30_of_printed_min5_z30`, `y3FullThreeRepZ30_of_printed_milne5_z30` and
    `y3FullThreeRepZ30_of_printed_rem84_z30`: `Y3RouteA.Y3FullThreeRepZ30` from printed inputs;
    the last takes `BuzzardThm21Cor23V15'`, `MilneProp207 3`, `MilneRem84`,
    `SerreRigidityFibreZ30`, `ZeroPreservingIsHomLN`, `ProjectiveFEC` and `MilneProp207 5`.
* `y3FullThreeRepZ30_of_printed_buzzard22` (umbrella): `Y3RouteA.Y3FullThreeRepZ30` from
  `BuzzardThm21Cor23V15'`, `MilneProp207 3`, `MilneRem84`, `BuzzardLemma22Full5`,
  `MilneThm125Pts`, `ZeroPreservingIsHomLN`, `ProjectiveFEC` and `MilneProp207 5`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `ThreeAdic.lean` | none (Mathlib only) | namespace `Y3Buzzard.ThreeAdic`: `torsionLevel`, `mem_torsionLevel`, `pow_three_pow_succ`, `exists_cube_root`, `fixes_of_coprime`, `fixes_cube_of_fixes`, `fixes_of_cube`, `fixes_threePow` |
| `Leaves.lean` | `BuzzardFrameRepTorsor5.Defs` | the leaves `BuzzardLemma22Full5` and `MilneThm125Pts`, with sources; the target `SerreRigidityFibreZ30` |
| `Rigidity.lean` | `SerreRigidityZ30.Leaves`, `BuzzardFrameRepTorsor5.Defs`, `BuzzardFrameRepTorsor5.GeomFree5`, `BuzzardFrameRepTorsor5.IotaInjective`, `Y3FullThreeRepZ30.ActionMulCompat` | `ThreeAdicStmt`; in `SR30`: `isoPow`, `isoPow_zero_hom`, `isoPow_succ_hom`, `comp_isoPow`, `isoPow_isMonHom`, `exists_iterate_eq`, `homMk_iota_comm`, `homMk_iota_zero`, `one_comp_of_comm_zero`, `isoPow_comm`, `ptsCommGroup`; `serreRigidityFibreZ30_of_leaves` |
| `Chain.lean` | `BuzzardFrameRepTorsor5` (umbrella), `SerreRigidityZ30.Leaves` | the `_z30` copies, from freeness of the `G 5` action to `Y3RouteA.Y3FullThreeRepZ30` |
| `../SerreRigidityZ30.lean` (umbrella) | `ThreeAdic`, `Rigidity`, `Chain` | `threeAdicStmt_holds`, `serreRigidityFibreZ30_of_printed`, `y3FullThreeRepZ30_of_printed_buzzard22` |

## Assumptions and open inputs

The directory's sources and the umbrella contain no `sorry` and declare no `axiom`. The results
take these named hypotheses:

* `BuzzardLemma22Full5` (leaf, `Leaves.lean`): over an algebraically closed `k` with
  `(30 : k) ≠ 0`, an automorphism of a false elliptic curve over `Spec k` with `ι` injective that
  is a homomorphism, commutes with `O` and fixes a point `P` generating the 5-torsion is the
  identity. Source: Buzzard, Duke Math. J. 87 (1997), Lemma 2.2, read in the author's preprint
  (p. 6); the docstring explains how `P` gives a full level-5 structure and a `V₁(5)`-structure.
* `MilneThm125Pts` (leaf, `Leaves.lean`): over an algebraically closed `k`, two homomorphic
  endomorphisms of a false elliptic curve that agree on every point of `l`-power order, `l` a
  prime with `(l : k) ≠ 0`, are equal. Source: Milne, *Abelian Varieties* (1986), Thm 12.5, with
  Rem. 8.4 and Cor. 2.4; the docstring derives the row from the printed injectivity of
  `Z_l ⊗ End(A) → End(T_l A)` and the freeness of `End(A)`.
* `MilneRem84` (`../BuzzardFrameRepTorsor5/Defs.lean`): for a false elliptic curve over a
  `Z[1/30]`-scheme, the `n`-torsion at a geometric point has `n ^ 4` points for `n` invertible in
  `k`. It gives the 5-torsion count, the `3 ^ j`-torsion counts and, through `iota_injective`
  (`../BuzzardFrameRepTorsor5/IotaInjective.lean`), the injectivity of `ι` that
  `BuzzardLemma22Full5` asks for.
* `ZeroPreservingIsHomLN` (`../Y3FullThreeRepZ30/ActionMulCompat.lean`): a unit-preserving
  morphism of false elliptic curves over a locally noetherian base is a homomorphism (Milne,
  Cor. 20.2(a)).
* `Chain.lean` takes the inputs of its counterparts in `../Y3FullThreeRepZ30/`,
  `../Y3FullThreeRepZ30.lean` and `../BuzzardFrameRepTorsor5.lean`; see
  `../Y3FullThreeRepZ30/README.md`. `FECGeomFibre` is proved by `fecGeomFibre`
  (`../Y3FullThreeRepZ30/PacketOfLeaves.lean`) and supplied in `y3Packet_of_parts_z30`.

At b9d94c034 the bundle `HDec.HSyn.OpenResearchLeaves89` (`ZInQKernel/OneProof/H/TailZ118.lean`),
then the type of the hypothesis `r` of `frozenTarget`, had the fields `buzzardLemma22Full5`,
`milneThm125Pts`, `milneTorsionCount : MilneRem84` and
`milneZeroPreservingHomLN : ZeroPreservingIsHomLN`. At 9b5a86056 the bundle
`HDec.HSyn.OpenResearchLeaves90` (`ZInQKernel/OneProof/H/TailZ119.lean`), the type of `r`, has the
same four fields, and `docs/one-proof/OPEN.md` lists all four; no generation from `TailZ111` to
`TailZ119` removes any of them. `ThreeAdicStmt` is not a field: `threeAdicStmt_holds` supplies it.
`../RowsEga1757Bz22/BuzzardLemma22.lean` derives `BuzzardLemma22Full5` from
`XDV15.BuzzardXDV15Lit`, `MilneProp207 5` and `MilneRem84` (`buzzardLemma22Full5_of_xdv15`); at
9b5a86056, among the modules under `ZInQKernel/`, only `ZInQKernel/Contrib/AllContrib.lean`
imports that module, and nothing under `ZInQKernel/OneProof/` does.

Research notes: `docs/research/y3-adversarial-readings.md`, section 8 (units U9 and U10), reads
the two leaves of `Leaves.lean` against page images of Buzzard's preprint and Milne's text.
`docs/research/rows-ega1757-bz22.md` records the derivation of `BuzzardLemma22Full5` and compares
the freeness argument of `Chain.lean` with the manuscript's paragraph on the `G 5` action, which
gets the finite order of the automorphism from the polarization rather than from the 5-torsion.

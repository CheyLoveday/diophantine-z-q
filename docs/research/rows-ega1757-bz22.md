# rows-ega1757-bz22: two LEAF rows of OpenResearchLeaves89 closed in Lean

- Folds in this run: none yet. Both rows stay in the top bundle, `HDec.HSyn.OpenResearchLeaves89`, until the lead's fold.
- Error verdicts: none.
- egaIV1757SmoothNormal: closed by `Y3Buzzard.SmoothNormal.egaIV17_5_7_proof : Y3Buzzard.SmoothNormal.EGAIV17_5_7`, with no hypotheses. Autofold entry: `{"field": "egaIV1757SmoothNormal", "proof": "_root_.Y3Buzzard.SmoothNormal.egaIV17_5_7_proof"}`. It imports the compiled R2NOS ring theorem and copies nothing. Step (4) took the first way, so none of the Sol's bookkeeping (:76-111) was adapted.
- buzzardLemma22Full5: derived by `Y3Buzzard.buzzardLemma22Full5_of_xdv15 (hL : XDV15.BuzzardXDV15Lit) (hM5 : MilneProp207 5) (hR : MilneRem84) : BuzzardLemma22Full5`. Autofold entry: `{"field": "buzzardLemma22Full5", "proof": "_root_.Y3Buzzard.buzzardLemma22Full5_of_xdv15 {n}.buzzardXDV15Lit {n}.milneProp207At5 {n}.milneTorsionCount"}`. The only adapted text is the proof block of `Y3Buzzard.LevelM.surjM` (BuzzardFrameRepTorsor5/FrameRepM.lean:481-512 at the base), which became `Y3Buzzard.RowsEga1757Bz22.isGen_of_isGenAt`.
- Main result: both items are proved and committed. Both modules build, with axioms only propext, Classical.choice and Quot.sound. `#discharges` reports both rows (see DISCHARGES below), and the autofold dry run removes both, 39 -> 37 open hypotheses. What remains is the lead's fold. No branch of this run stopped.

Base: e6069e194a2da33cc12cea022cdf60ec26f464c1 (the brief's pin). Setup printed the pin's values for (a), (b), (d) and (e), recorded in scratch/rows-ega1757-bz22/log.md: top bundle OpenResearchLeaves89 at ZInQKernel/OneProof/H/TailZ118.lean:19, the fields at :142 (buzzardLemma22Full5) and :171 (egaIV1757SmoothNormal), 39 kinds.tsv rows, and a recorded summary of 689 discharge one. The ring theorem's module is in Main's import closure (`True 25`). Its bundle path (c) printed the first link with the next link's name blank and stopped; the log gives the remaining links from the brief, and each is the base's (checked at the base with git grep).

## For the lead's fold

Spec (scratch/rows-ega1757-bz22/autofold.json):

```json
{"name": "rows-ega1757-bz22",
 "imports": ["ZInQKernel.Contrib.OneProof.RowsEga1757Bz22.EGAIV1757",
             "ZInQKernel.Contrib.OneProof.RowsEga1757Bz22.BuzzardLemma22"],
 "discharges": [
  {"field": "egaIV1757SmoothNormal", "proof": "_root_.Y3Buzzard.SmoothNormal.egaIV17_5_7_proof"},
  {"field": "buzzardLemma22Full5", "proof": "_root_.Y3Buzzard.buzzardLemma22Full5_of_xdv15 {n}.buzzardXDV15Lit {n}.milneProp207At5 {n}.milneTorsionCount"}
 ]}
```

`python3 scripts/one_proof/autofold.py scratch/rows-ega1757-bz22/autofold.json --dry-run` at the base names the new bundle `OpenResearchLeaves90` and prints:
`strict count: 26/3 on 29 -> 24/3 on 27; strictest 23/6 -> 21/6`.

Variant for when the y3 lane's fold has removed milneProp207At5 and milneTorsionCount, or when both go in one spec: use the proof
`_root_.Y3Buzzard.buzzardLemma22Full5_of_xdv15 {n}.buzzardXDV15Lit _root_.Y3Buzzard.milneProp207At5_proof _root_.Y3Buzzard.milneRem84_proof`
(those two names are the y3 lane's). The derived row then rests on buzzardXDV15Lit alone.

Records the fold must handle by hand:
- The docs/one-proof/reviews.tsv rows of the removed fields, egaIV1757SmoothNormal and buzzardLemma22Full5, move unchanged to docs/one-proof/reviews-retired.tsv in the same commit. Append a dated note to docs/one-proof/reviews-retired.md after the newest note (at the base, the one beginning "Later (hrank-twist fold, 2026-11-29)"). Reason: validate() in scripts/one_proof/render_open.py rejects a reviews row whose field has left kinds.tsv ("is not a hypothesis in kinds.tsv"). Of the records, autofold.py edits only kinds.tsv and claims.tsv, and neither field has a claims.tsv row.
- Stale prose that a fold would copy, in the docstrings of fields that stay in TailZ118.lean: buzzardXDV15Lit's "One of the eight rows that replace y3FullThreeRepZ30" (the eight include buzzardLemma22Full5); milneThm125Pts's docstring, which says it proves the fibre rigidity "With buzzardLemma22Full5" and is "One of the eight rows that replace y3FullThreeRepZ30"; and raynaudLNM119Normal's "One of the nine rows that replace y3FullThreeRepZ30" (the nine include both removed fields).
- No re-threading and no assembly swap. The y3 lane's assemblies keep taking hBz and hE, and the fold passes the two theorems.

## New declarations

Files (new, additive): ZInQKernel/Contrib/OneProof/RowsEga1757Bz22/EGAIV1757.lean and ZInQKernel/Contrib/OneProof/RowsEga1757Bz22/BuzzardLemma22.lean. Neither imports ZInQKernel.OneProof.Main. The scan (scripts/one_proof/sandbox/scan_contrib.py) finds 0 likely and 0 possible hits in both files.

1. `theorem Y3Buzzard.SmoothNormal.egaIV17_5_7_proof : Y3Buzzard.SmoothNormal.EGAIV17_5_7`
   Imports ZInQKernel.Contrib.OneProof.SmoothNormal.Normal and ZInQKernel.Contrib.CloudR2NOS.Source.Theorems.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime. It applies `ZInQ.Contrib.CloudW03NeronSurj.FLT.Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime` by name. It does not restate, rename or re-prove it, and it adapts no text.
   Proof, steps (1)-(5) of the brief:
   (1) Take affine opens V ∋ f x of Y and U ∋ x of X with U ≤ f⁻¹V.
   (2) Put A = Γ(Y,V) and B = Γ(X,U), with B smooth over A (`f.smooth_appLE`).
   (3) R = 𝒪_{Y,f x} is a localization of A at p (`isLocalization_stalk`). S = R ⊗[A] B is smooth over R (`Algebra.Smooth.baseChange`), and it is a localization of B at the image M of p.primeCompl (`IsLocalization.tensorRight`, under the local `rightAlgebra`).
   (4) Since q.comap φ = p (`comap_primeIdealOf_appLE`), M misses q. So P = q.map (B → S) is prime and lies over q (`isPrime_of_isPrime_disjoint`, `under_map_of_isPrime_disjoint`). Then `Localization.AtPrime P` is a localization of B at q (`isLocalization_isLocalization_atPrime_isLocalization`, with the scalar tower from `IsScalarTower.of_algebraMap_eq' rfl`). One detail: rewriting the comap equality inside `IsLocalization.AtPrime` fails because `primeCompl` depends on the IsPrime instance, so the proof shows the two `primeCompl` submonoids equal (`Submonoid.ext`) and transports along that equality.
   (5) Apply the ring theorem at R, S, P and `Localization.AtPrime P`, then `isDomain_isIntegrallyClosed_of_ringEquiv` along `IsLocalization.algEquiv q.primeCompl` to 𝒪_{X,x}.
2. `theorem Y3Buzzard.RowsEga1757Bz22.isGen_of_isGenAt (M : ℕ) [NeZero M] {S : Scheme.{0}} (A : FEC S) (het : AlgebraicGeometry.Etale (A.iota (M : O))) (hF : LevelM.GeomFreeAtM M A) {k : Type} [Field k] (s : Spec (CommRingCat.of k) ⟶ S) (Q : Over.mk s ⟶ A.F) (hQ : IsGenAt M A s Q) : IsGen M A Q.left`
   Copy: this is adapted from ZInQKernel/Contrib/OneProof/BuzzardFrameRepTorsor5/FrameRepM.lean:481-512, the proof block of `Y3Buzzard.LevelM.surjM`, at base e6069e194a2da33cc12cea022cdf60ec26f464c1. A provenance comment sits above the declaration. The adaptation takes the point Q and its `IsGenAt` hypothesis as arguments (so the block's `intro x`, its choice of Q from hF and the copy `hQ'` are dropped), puts a general field k and point s in place of `geomK x` and `geomPt x`, qualifies `KM`, `range_sub_KM_iff` and `geom_cond_iff` with `LevelM.`, drops one comment line, and ends with `LevelM.isGen_of_lift`. It uses only clause 1 of IsGenAt and the fact that Spec of a field has one point.
3. `theorem Y3Buzzard.buzzardLemma22Full5_of_xdv15 (hL : XDV15.BuzzardXDV15Lit) (hM5 : MilneProp207 5) (hR : MilneRem84) : BuzzardLemma22Full5`
   (b) The map φ : Spec k → Spec ℤ[1/30] is Spec of `IsLocalization.Away.lift (30 : ℤ)` applied to `Int.castRingHom k`, where 30 is a unit because (30 : k) ≠ 0. Put Sφ = Over.mk φ.
   (c) M5 = `moduli5 (b1Prime_of_literal hL hM5 (geomCard5_of_rem84 hR)) (buzzardFrameRepTorsor5_of_milne hM5 (geomCard5_of_rem84 hR))`. P.left is a section by `Over.w P`. It is IsGen 5 by item 2, with s = 𝟙, `het := (hM5 Sφ A).2` and hF from `geomFree5_of_card`.
   (d) `M5.rep` gives g and h. θ.hom.left ≫ h also satisfies the three conditions: the pullback square comes from `IsPullback.paste_horiz` of `IsPullback.of_horiz_isIso` with h's square, O-linearity comes from hθι, and the section condition from `P ≫ θ.hom = P`. `M5.huniq` then gives h = θ.hom.left ≫ h. `IsPullback.hom_ext` turns this into 𝟙 = θ.hom.left, and `Over.OverMorphism.ext` gives θ.hom = 𝟙.
   The proof does not use IsAlgClosed k, `Function.Injective A.iota` or `IsMonHom θ.hom`. scratch/rows-ega1757-bz22/NoUnusedHyps.lean compiles the same proof for the statement with those three hypotheses deleted. All three come from the print, not from the Lean phrasing: Lemma 2.2 assumes k algebraically closed (p. 6 of the author's preprint); Buzzard's definition of a false elliptic curve asks i : O_D → End_S(A) to be injective (§1, p. 2), which the tree's `FEC` leaves out; and the automorphisms of Lemma 2.2 are automorphisms of the abelian variety A/k commuting with O_D (its proof, p. 6), so homomorphisms. The derivation needs none of them because it takes the absence of automorphisms from the last clause of buzzardXDV15Lit, over every ℤ[1/30]-scheme, and that clause covers every cartesian, O-linear map compatible with the level structures (identified with Buzzard's isomorphisms in the docstring of LevelFibreLit, ZInQKernel/Contrib/OneProof/BuzzardXDV15/Leaf.lean:177-184).

No new definitions.

Axioms (scratch/rows-ega1757-bz22/Axioms1.lean and Axioms2.lean):
```
'Y3Buzzard.SmoothNormal.egaIV17_5_7_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Y3Buzzard.buzzardLemma22Full5_of_xdv15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Y3Buzzard.RowsEga1757Bz22.isGen_of_isGenAt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## DISCHARGES

scratch/rows-ega1757-bz22/Discharges.lean was run once, after `lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` plus the two modules (Build completed successfully, 20197 jobs). The lines for this lane's theorems, and the summary, verbatim (also in scratch/rows-ega1757-bz22/Discharges-output.txt):

```
DISCHARGES [OpenResearchLeaves89.egaIV1757SmoothNormal] by Y3Buzzard.SmoothNormal.egaIV17_5_7_proof
  still assumes: []
  axioms: [propext, Classical.choice, Quot.sound]
DISCHARGES [OpenResearchLeaves89.buzzardLemma22Full5] by Y3Buzzard.buzzardLemma22Full5_of_xdv15
  still assumes: [Y3Buzzard.XDV15.BuzzardXDV15Lit, Y3Buzzard.MilneProp207 5, Y3Buzzard.MilneRem84]
  axioms: [propext, Classical.choice, Quot.sound]
#discharges: 39 open hypotheses, 26543 theorems checked, 691 discharge one
```

The baseline is 691 minus the 2 lines from this lane's theorems, which is 689. That equals the recorded summary at the base, so the new modules add no other match.

## Known issues

- Item 2 reverses Buzzard's order. Buzzard's proof of Cor. 2.3 gets the no-automorphism clause from Lemma 2.2 at geometric points, with Deligne-Rapoport II 1.14 over the base; see the docstring of `BuzzardThm21Cor23V15'`, ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/BuzzardLeaves2.lean:75-77. Here the clause is taken from the row buzzardXDV15Lit. Its last clause, the uniqueness of the comparison map given g, says that objects have no non-trivial automorphisms; with the ∃! clause before it, it is the leaf's fine-moduli form of Cor. 2.3's "stack associated to a scheme" (the leaf drops "regular"; docstring of `XDV15.BuzzardXDV15Lit`, ZInQKernel/Contrib/OneProof/BuzzardXDV15/Leaf.lean:204-215). The printed statement implies the clause, and the printed proof establishes it first. Lemma 2.2 is derived from it. The manuscript cites Thm 2.1 and Cor. 2.3 only (tex 444), so the derivation follows the manuscript. The row buzzardLemma22Full5 would come back if that uniqueness clause were ever split off buzzardXDV15Lit. In the print, that clause still rests on the principal polarization of Buzzard's §1: his proof of Lemma 2.2 (p. 6) gets the finite order of θ from it and from Buzzard's reference [M], Prop. 17.5, and §1 (p. 3) proves the polarization in characteristic 0 by citation and sketches the extension to characteristic p. The Lean drops the polarization as an input (module docstring of ZInQKernel/Contrib/OneProof/SerreRigidityZ30.lean), but the print still relies on it. This was already so while buzzardLemma22Full5 was a leaf.
- Inherited issue: Milne's printed proof of Cor. 20.2(a) applies Prop. 20.1, which is stated for a connected base (the skeptic lens's MAJOR, docs/research/y3-adversarial-readings.md:17 and :138-139). The row milneZeroPreservingHomLN restricts to locally noetherian bases. The y3 lane's bypass proves the reduced case only. The non-reduced case stays unproved, and it is unused on the frozenTarget route once the y3 lane's fold lands: at this base milneZeroPreservingHomLN is still a field of OpenResearchLeaves89 (TailZ118.lean:160), and after that fold the nine-row assembly and the older bundles still take it. This lane meets Cor. 20.2(a) only through buzzardXDV15Lit, a hypothesis of item 2. The fidelity argument of that leaf still cites the printed Cor. 20.2(a), over any base, to identify the leaf's comparison maps with Buzzard's isomorphisms (docstring of LevelFibreLit, ZInQKernel/Contrib/OneProof/BuzzardXDV15/Leaf.lean:177-184; docs/research/y3-adversarial-readings.md:348-354). So Cor. 20.2(a) is still relied on.

## What remains

| Item | Tier | Reduces to |
|---|---|---|
| The lead's fold of both rows (spec above), 39 -> 37 | [cheap extraction] | no mathematics; autofold plus the reviews-retired move |
| buzzardXDV15Lit (input of item 2; out of this lane's scope) | [large] | K. Buzzard, Integral models of certain Shimura curves, Duke Math. J. 87 (1997), Thm 2.1 and Cor. 2.3 (theorem numbers in the tree, ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/BuzzardLeaves2.lean:81-83; Duke pages UNVERIFIED) |
| milneProp207At5, milneTorsionCount (inputs of item 2; proved by the y3 lane, fold pending) | [cheap extraction] | J. S. Milne, Abelian varieties (1986), Prop. 20.7 and Rem. 8.4 (numbers in the tree, ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/TorsionRep.lean:28-36 and ZInQKernel/Contrib/OneProof/BuzzardFrameRepTorsor5/Defs.lean:22-26) |

## Manuscript check

- tex 443-446 (apply Buzzard's Thm 2.1 and Cor. 2.3 to V₁(5) over ℤ[1/30]): OK. The row buzzardXDV15Lit is this citation. Item 2 derives Lemma 2.2 at N = 5, which the manuscript never cites, from it, using Milne's Prop. 20.7 and Rem. 8.4 at n = 5 for the frame moduli datum (the live chain's `moduli5`) and to make the given point a generator (`isGen_of_isGenAt`).
- tex 447-449 (a full five-marking refining the V₁(5)-marking gives the full-five moduli scheme): gap filled, relied on. The manuscript asserts the scheme without an argument; the tree builds it (the live chain's `moduli5`) from the tex 444 row and frame representability proved from Milne's Prop. 20.7 and Rem. 8.4 at n = 5. Item 2 uses its universal property and its unique comparison maps (`Moduli5.rep`, `Moduli5.huniq`).
- tex 464-472 (the X35 paragraph, freeness of the G₅ action): gap filled (a different route at the finite-order step), relied on. The Lean keeps the outline: a stabilizer gives an O-linear automorphism of a geometric fibre fixing the full three-marking (`actionTot_fixes_fibre_z30`), that automorphism is the identity, and the full five-marking then forces the group element to be the identity (`fixedPointFree_geom_z30`), both in ZInQKernel/Contrib/OneProof/SerreRigidityZ30/Chain.lean. The manuscript gets the finite order from the polarization ("a polarized automorphism ... hence a finite-order element of 1+3M_4(Z_3)"); the Lean uses no polarization. `serreRigidityFibreZ30_of_leaves` takes a power θ^m that fixes a generator of the 5-torsion (pigeonhole on the 625 points of A[5](k)) and applies buzzardLemma22Full5 to it (ZInQKernel/Contrib/OneProof/SerreRigidityZ30/Rigidity.lean:175). It then uses a 3-adic statement on the group of points (`ThreeAdicStmt`) in place of the torsion-freeness of 1+3M_4(Z_3), and Milne's Thm 12.5 for the last step. The manuscript never cites Lemma 2.2; item 2 makes that row a consequence of the tex 444 citation, with Milne's Prop. 20.7 and Rem. 8.4 at n = 5.
- tex 473-478 (smooth projective quotient, descent of the universal family): gap filled, relied on in a weaker form. The manuscript states the quotient and the descent without an argument. The tree's form is weaker than the manuscript's statement: proper instead of projective, the universal property only on locally noetherian bases, and no polarization (docstring of `Y3RouteA.Y3FullThreeRepZ30`, ZInQKernel/Contrib/OneProof/Y3FullThreeZ30.lean:281-283). Item 1 fills one gap in that argument on the spot: the normality of the moduli base, which the manuscript never states. The Lean consumes egaIV1757SmoothNormal there, through `fsa_A1_of_locProjNormal` (ZInQKernel/Contrib/OneProof/SmoothNormal/Projective.lean:30) and `stalk_of_smooth` (ZInQKernel/Contrib/OneProof/SmoothNormal/Normal.lean:104-106). The manuscript cites no EGA here or anywhere else (no "EGA" or "Grothendieck" in diophantine_zq.tex), so item 1's proof is ON THE SPOT (provenance (c)). Sketch: steps (1)-(5) under New declarations, item 1. It is a localization comparison that reduces normality of 𝒪_{X,x} to the vendored ring theorem, that a smooth algebra over an integrally closed domain has integrally closed domains as its local rings. For that ring statement, EGA IV₄ (17.5.7) (Publ. Math. IHÉS 32 (1967), p. 70, quoted at Normal.lean:26-28) is background only.

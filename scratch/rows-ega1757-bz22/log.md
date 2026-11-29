# rows-ega1757-bz22 results log

## Setup (base e6069e194a2da33cc12cea022cdf60ec26f464c1)

```
(a) base e6069e194a2da33cc12cea022cdf60ec26f464c1
ZInQKernel/OneProof/Main.lean: import ZInQKernel.OneProof.H.TailZ118
ZInQKernel/OneProof/Main.lean: theorem _root_.ZInQ.OneProof.frozenTarget
ZInQKernel/OneProof/Main.lean:     (r : HDec.HSyn.OpenResearchLeaves89) (t : HDec.HSyn.OpenTextbookLeaves18) (l : HDec.HSyn.OpenAddedLeaves31)
ZInQKernel/OneProof/Main.lean:     (HDec.HSyn.sixContactMin_of_open111 r t l)
(b) OpenResearchLeaves89 in ZInQKernel/OneProof/H/TailZ118.lean
ZInQKernel/OneProof/H/TailZ118.lean:19: structure OpenResearchLeaves89 : Prop where
ZInQKernel/OneProof/H/TailZ118.lean:86:   gaudronRemondThm14GR1 : _root_.ZInQ.HeightModelM.GaudronRemondThm14GR1
ZInQKernel/OneProof/H/TailZ118.lean:96:   egaIV_9_7_7_OL : _root_.ZInQ.HeightModelM.EGAIV_9_7_7_OL
ZInQKernel/OneProof/H/TailZ118.lean:112:   buzzardXDV15Lit : _root_.Y3Buzzard.XDV15.BuzzardXDV15Lit
ZInQKernel/OneProof/H/TailZ118.lean:132:   milneTorsionCount : _root_.Y3Buzzard.MilneRem84
ZInQKernel/OneProof/H/TailZ118.lean:142:   buzzardLemma22Full5 : _root_.Y3Buzzard.BuzzardLemma22Full5
ZInQKernel/OneProof/H/TailZ118.lean:160:   milneZeroPreservingHomLN : _root_.Y3Buzzard.ZeroPreservingIsHomLN
ZInQKernel/OneProof/H/TailZ118.lean:171:   egaIV1757SmoothNormal : _root_.Y3Buzzard.SmoothNormal.EGAIV17_5_7
ZInQKernel/OneProof/H/TailZ118.lean:193:   milneProp207At5 : _root_.Y3Buzzard.MilneProp207 5
ZInQKernel/OneProof/H/TailZ118.lean:205:   gaudronRemondDuke163Bost : _root_.ZInQ.GRDuke163.GaudronRemondDuke163Bost
(c) bundle path
ZInQKernel/OneProof/H/TailZ118.lean:241: sixContactMin_of_open111 ->  through openResearchLeaves88_vk_h_of_OpenResearchLeaves89 at ZInQKernel/OneProof/H/TailZ118.lean:212
  copies ZInQKernel/OneProof/H/TailZ118.lean:225:   buzzardLemma22Full5 := n.buzzardLemma22Full5
  copies ZInQKernel/OneProof/H/TailZ118.lean:228:   egaIV1757SmoothNormal := n.egaIV1757SmoothNormal
(d) kinds.tsv
docs/one-proof/kinds.tsv: research buzzardLemma22Full5 LEAF LEAF
docs/one-proof/kinds.tsv: research egaIV1757SmoothNormal LEAF LEAF
open hypotheses (rows): 39
(e) recorded #discharges summary
docs/one-proof/CONTRIBUTING.md: #discharges: 39 open hypotheses, 26542 theorems checked, 689 discharge one
scratch/contrib-kit/DischargesTest-output.txt: #discharges: 39 open hypotheses, 26542 theorems checked, 689 discharge one
closure check (ring theorem module in Main's import closure): True 25
```

Remaining bundle-path links (from the brief, checked at the base): ZInQKernel/Contrib/OneProof/ModuliHolReroute/Chain1.lean:570 -> :531 (copies at :549 and :552) -> :303 -> :264 (copies at :286 and :289) -> ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain7.lean:1808 -> :1776, whose y3FullThreeRepZ30 filler at :1784-1787 uses both fields (:1785, :1786).

## Item 1

- Y3Buzzard.SmoothNormal.egaIV17_5_7_proof : Y3Buzzard.SmoothNormal.EGAIV17_5_7 (ZInQKernel/Contrib/OneProof/RowsEga1757Bz22/EGAIV1757.lean). Built (lake build, Build completed successfully).
- Step (4) by the first way (isLocalization_isLocalization_atPrime_isLocalization, IsScalarTower.of_algebraMap_eq' rfl, IsLocalization.algEquiv q.primeCompl); no copy of the Sol bookkeeping.
- rw of the comap equality inside IsLocalization.AtPrime fails (motive: primeCompl depends on IsPrime); fixed by Submonoid.ext on primeCompl and ▸.
- axioms: 'Y3Buzzard.SmoothNormal.egaIV17_5_7_proof' depends on axioms: [propext, Classical.choice, Quot.sound]

## Item 2

- Y3Buzzard.RowsEga1757Bz22.isGen_of_isGenAt (M : ℕ) [NeZero M] {S : Scheme.{0}} (A : FEC S) (het : Etale (A.iota (M : O))) (hF : LevelM.GeomFreeAtM M A) {k : Type} [Field k] (s : Spec (CommRingCat.of k) ⟶ S) (Q : Over.mk s ⟶ A.F) (hQ : IsGenAt M A s Q) : IsGen M A Q.left — port of the proof block of LevelM.surjM (FrameRepM.lean:481-512 at the base), provenance comment above it.
- Y3Buzzard.buzzardLemma22Full5_of_xdv15 (hL : XDV15.BuzzardXDV15Lit) (hM5 : MilneProp207 5) (hR : MilneRem84) : BuzzardLemma22Full5 (ZInQKernel/Contrib/OneProof/RowsEga1757Bz22/BuzzardLemma22.lean). Built first try (lake build, Build completed successfully).
- axioms (from the run's output): 'Y3Buzzard.buzzardLemma22Full5_of_xdv15' depends on axioms: [propext, Classical.choice, Quot.sound]; 'Y3Buzzard.RowsEga1757Bz22.isGen_of_isGenAt' depends on axioms: [propext, Classical.choice, Quot.sound]
- scratch/rows-ega1757-bz22/NoUnusedHyps.lean: the same proof for the statement without [IsAlgClosed k], Function.Injective A.iota and IsMonHom θ.hom compiles (no output): none of the three is used.

## Checks

- Discharge check (scratch/rows-ega1757-bz22/Discharges.lean, one run): DISCHARGES [OpenResearchLeaves89.egaIV1757SmoothNormal] by Y3Buzzard.SmoothNormal.egaIV17_5_7_proof (still assumes: []); DISCHARGES [OpenResearchLeaves89.buzzardLemma22Full5] by Y3Buzzard.buzzardLemma22Full5_of_xdv15 (still assumes: [Y3Buzzard.XDV15.BuzzardXDV15Lit, Y3Buzzard.MilneProp207 5, Y3Buzzard.MilneRem84]); summary "#discharges: 39 open hypotheses, 26543 theorems checked, 691 discharge one" (baseline 689 = recorded).
- autofold dry run (scratch/rows-ega1757-bz22/autofold.json): strict count: 26/3 on 29 -> 24/3 on 27; strictest 23/6 -> 21/6 (new bundle OpenResearchLeaves90).
- scan_contrib.py on both Lean files: 0 likely, 0 possible hits.
- build of Main, Discharges and the two modules (from the run's output): Build completed successfully, 20197 jobs.

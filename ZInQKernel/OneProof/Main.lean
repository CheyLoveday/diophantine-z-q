import ZInQKernel.OneProof.H.TailZ123
import ZInQKernel.MainGreenTao
import ZInQKernel.Contrib.OneProof.DeRhamRange
import ZInQKernel.Contrib.OneProof.PoleCompletenessFromRCGenuineFinal
import ZInQKernel.Contrib.OneProof.CasselsTatePairing
import ZInQKernel.Contrib.RC53Assist.BCDTPrint.Descent
import ZInQKernel.Contrib.OneProof.SilvermanRankOne
import ZInQKernel.Contrib.OneProof.HRankV1.Assembly
import ZInQKernel.Contrib.OneProof.SerreTate.TraceOfTate
import ZInQKernel.Contrib.OneProof.CasselsIV.RowsFold
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Fold
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.FoldCplus

/-!
# The whole proof in one theorem

`ZInQ.OneProof.frozenTarget` derives the frozen target `ZInQ.FrozenTarget` from every statement that is still open on
the development fork, and from nothing else: the open bundles of the H chain, the manuscript's Theorem 5.3 (the restricted
converse, `ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`, `diophantine_zq.tex` lines 1005–1011, over the genuine
`Sel_{2^∞}(E_ℓ/ℚ)`), Cassels's Theorem 1.1 of 1962 for every elliptic curve over ℚ
(`ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`: a pairing on Ш and its `m`-criterion; the manuscript cites
the Cassels–Tate pairing for its Lemma 5.4 at `diophantine_zq.tex` L1079–1081, and Lemma 5.4 is proved from Cassels's
theorem through the form printed by Poonen and Stoll), and three printed inputs that give a point of infinite order
on each curve `E_ℓ` of analytic rank one (Ligozat's newform of level 24, Gross–Zagier's Theorem (7.3), and
Atkin–Li's theorem on twists of newforms; the rank, trace, Cassels IV, route C and route C+ paragraphs below name
them).
Pole completeness PC (`ZInQ.PoleCompleteness`, Theorem 5.2, lines 1001–1004, for the manuscript's pole polynomial) is
proved from these by `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`
(`Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`): `HRankV1.hRankV1Target_of_rows_cplus` gives the point of
infinite order, `PoleRC.poleRCPointHyp_of_hRankV1Target` turns it into `PoleRC.PoleRCPointHyp`, and
`SilvermanRank.poleCompleteness_of_pointHyp_casselsIV` runs the manuscript's descent (lines 1019–1121), the proof of
`SilvermanRank.poleCompleteness_of_rankOne` (`Contrib/OneProof/SilvermanRankOne.lean`, fork issue #83) with that point
in place of its rank-one input and Lemma 5.4 from Cassels's theorem (`CasselsIV/Glue.lean`,
`CasselsTatePS/Basic.lean`), with Lemma 5.4 (`Contrib/OneProof/SelmerCorankFam.lean`,
`Contrib/OneProof/Lemma54FromCasselsTate.lean`), the matrix construction, the local images, the 2-descent,
Mordell–Weil for `E_ℓ` and the Kummer identification `#Sel₂(E_ℓ/ℚ) = #SelM ℓ` proved.
It composes the compiled H chain with the headline
`ZInQ.exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness`
(`ZInQKernel/MainGreenTao.lean`: the assembly with route AP, Green–Tao in its dense form and Proposition D proved).

* H: `HDec.HSyn.sixContactMin_of_open18` (`OneProof/H/`) proves `ZInQ.SixContactMin` from the open research leaves
  (`OpenResearchLeaves14`), textbook leaves (`OpenTextbookLeaves10`), added leaves (`OpenAddedLeaves13`) and glue
  (`OpenGlue7`). The modules up to `TailK` are leaf-fold4's chain moved onto the kernel's declarations (op-dedupe,
  op-compact); `TailL`-`TailN` are leaf-fold5's and `TailO` is leaf-fold6's, copied from their olean chains;
  `TailP`-`TailX` are leaf-fold7's (the split tasks av-glue, av-split, curve-split, hodge-split, qm-split, mcr-glue
  folded in; docs/research/leaf-fold7.md); `TailY`-`TailZ4` are leaf-fold8's (height-split, height-glue,
  qm-glue and six cloud-worker Contrib proofs folded in; docs/research/leaf-fold8.md); `TailZ5`-`TailZ9` are leaf-fold9's
  (`r1rec`, `r5` proved from `r1r2`, `r15` from `dsThm966` (modular-split), `r7b`, `r8` from published-form leaves
  (reduct-split), `r5count` from González–Rotger's count on `X₆` (shimura-split), and cloud PR #11's two proofs;
  docs/research/leaf-fold9.md); `TailZ10`-`TailZ15` are leaf-fold10's (dimjac-glue's proof of
  `dimJacobianEqGenus`, `y3Connected` from Deligne's printed theorem (shimura-glue), `r6`, `semistableReductionThm`
  and `semistablePersists` from published-form leaves (reduct-glue); docs/research/leaf-fold10.md); `TailZ16`-`TailZ17`
  are route-a-fold's (r1univ-rigid's Mumford rigidity: the moduli leaves `r1r2`, `shimuraFamily`,
  `gonzalezRotgerCountX6`, `deligneComponentsY3Printed` restated on abelian schemes, as printed, plus the leaf
  `mumfordRigidityCore`; docs/research/route-a-fold.md); `TailZ18`-`TailZ19` are leaf-fold12's (cm24-value's proof of
  `igusaCMValue24`; c-to-printed's `neronLocalizesDVR`, `faltingsLemma5BC`, `semistableNeronBaseChange` from printed
  leaves); `TailZ20`-`TailZ22` are x6-fold's (x6-glue's `r1r2Ab` and `x6ConicModel` from Deligne's, Baba–Granath's,
  González–Rotger's and Elkies' printed theorems, the textbook criterion `GeomConnOfAlgClosure`, T5 and the ray-class
  form of Shimura reciprocity; docs/research/x6-fold.md); `TailZ23` is leaf-fold14's reduct fold (reduct-b's proofs of
  `semistableReductionDVR`, `raynaudSemistable` and of SS1/SS3 from the strictly henselian printed leaves of SGA 7 IX
  4.7 and 3.3 and `StrictHenselizationPair`) and `TailZ24` its t09-pic fold (`t09SymmIsogenyExists` from four printed
  leaves over the Picard functor: representability, `Pic⁰`, `φ_L` an isogeny, Mumford's `ē_n`;
  docs/research/leaf-fold14.md); `TailZ40` is rigid-prune's (TailZ23's conversions use the field
  `mumfordRigidityCore` only as Mumford's GIT Thm 6.14 on QM families, `QMFamilyGroupLaw`, proved from gt-rigidity's
  `MumfordGroupLaw` without Cor. 6.4; docs/research/rigid-prune.md); dcy3-fold removed the added field `deligneComponentsY3PrintedAb`: the chain
  reads it only as `TSHecke.Y3Connected`, now proved by dcy3-used's `DCY3Used.y3Connected_of_leaves` from
  `mumfordGroupLaw` and `shimuraMainThmIDeligneY3AbU` and passed from `sixContactMin_of_open28` down to
  `addedLeaves8_of_open9`; docs/research/dcy3-fold.md); `TailZ41` is leaf-fold30's persists-dvr fold (`sixContactMin_of_open34`; written
  as TailZ40 by leaf-fold30's autofold over rigid-prune's module and moved to TailZ41); pi0-fold removed
  the added fields `deligneComponentsX6PrintedAb` and `geomConnOfAlgClosure`: they fed only the clause `R1pi0Props` of
  the row `LeafAdopt.R1R2fpRep`, which no consumer reads, so the chain carries the weak row `LeafAdopt.R1R2fpRepW`, whose
  base witness comes from González–Rotger's `GonzalezRotgerX6` (`QMSplit.Moduli.x6Rows_of_leavesW`, TailZ21;
  docs/research/pi0-fold.md).

PC replaces the Route K inputs (lane74, fork issues #77 and #78): the Tian–Yuan–Zhang hypotheses (`h21S`, `h33c`),
Shimura's Theorem 5.4 (`hCM`), Bump–Friedberg–Hoffstein (`hBFH`) and Gross–Zagier (`hGZss`) are no longer hypotheses,
and the files that proved PC for the Route K polynomial from them were removed (they stay reachable at the tag
`route-k-final`). The manuscript proves Theorem 5.2 from its restricted converse Theorem 5.3.

The textbook bundle `OpenTextbookLeaves15` (`TailZ48`) is `OpenTextbookLeaves14` without `homFreeFiniteAlgClosed`: homfree-noemb's
reroute (`Contrib/OneProof/HomFreeFiniteAlgClosedReroute.lean`, generated by `scratch/homfree-noemb/gen/gen.py`) copies
the T6 branch with Mumford §19 Thm 3 taken over fields with a ring hom to `ℂ` (`HomFreeC.HomFreeFiniteC`, proved), and
`HDec.HSyn.sixContactMin_of_open41` goes through its `sixContactMin_of_open40_hf` (leaf-fold33).

fold33-copy (sga3-nbhd) removed the research field `sga3_VIB_3_10_Nbhd` by a copy reroute: the research bundle
`OpenResearchLeaves30` (`TailZ49`) is `OpenResearchLeaves29` without it, and `HDec.HSyn.sixContactMin_of_open42` goes
through `sixContactMin_of_open40_hf_ns` (`OneProof/H/NoSGA3Copy.lean`, generated by
`scratch/fold33-copy/gen/gen.py`), a copy of the research chain `OpenResearchLeaves14`-`29` and of every declaration
that takes one of these bundles, without the field and with sga3-nbhd's leaf-free readers. The originals are unchanged.
fold33-copy (goodmodel-iso, fold G) then replaced the research field `mumfordGroupLawConn` and the textbook field
`neronSchemeExtensionExists` by the one printed leaf `neronSchemeExtensionDedekind` (BLR 1.4 Thm 3 over an affine
Dedekind scheme), again by a copy: `OpenResearchLeaves31` and `OpenTextbookLeaves16` (`TailZ50`), and
`HDec.HSyn.sixContactMin_of_open43` goes through `sixContactMin_of_open40_hf_gm` (`OneProof/H/GoodModelIsoCopy.lean`,
the same 65 declarations copied with both folds: `mumfordGroupLaw` narrowed to `MumfordGroupLawDVR`,
`GoodModelIso.mumfordGroupLawDVR_of_dedekind`), with `neronSchemeExtensionExists` supplied by
`GroupLawNeron.neronSchemeExtensionExists_of_dedekind`.

fold33-pic (phisurj) removed the added fields `weilPairingMumford` and `mumfordPhiSurjectiveAC`. The first is proved
(`PhiSurj.weilPairingMumford_of_open`, from L1, L2 and the torsion leaf; autofold, `OpenAddedLeaves21`, `TailZ51`).
The second is not proved but rerouted: its readers only compute `T09Pic.PhiAmpleIsogeny` from it, which is now
`PhiSurj.phiAmpleIsogeny_of_open` (L1, L2, the torsion leaf, a dimension count and the descent half of Mumford §20).
So `OpenAddedLeaves22` (`TailZ52`) is `{picRepresentableAbVar, picZeroAbVar}`, and `HDec.HSyn.sixContactMin_of_open45`
enters the existing chain at the generation `OpenAddedLeaves18` (whose field is `phiAmpleIsogeny`) through
`sixContactMin_of_open37_hf_gm`; no declaration is copied or changed.

fold33-pic (piczero-char0) then replaced the added field `picZeroAbVar` (GLUE, every field), which the proof reads
only in characteristic `0`, by three printed leaves: `OpenAddedLeaves23` (`TailZ53`) is `OpenAddedLeaves22` without it
and with `picLocFinType`, `identityComponentLFT` and `kleimanPicZeroProper`, and `HDec.HSyn.sixContactMin_of_open46`
goes through `sixContactMin_of_open45_pz` (`OneProof/H/PicZeroCharZeroCopy.lean`, generated by
`scratch/fold33-pic/gen/gen.py`), a copy of every declaration that reads the field or takes a bundle carrying it, with
its characteristic-`0` form `PicZeroChar0.PicZeroAbVar0`, proved by `PicZeroChar0.picZeroAbVar0_of_leaves` (Cartier's
theorem, `cartierSmooth_proof`; `Contrib/OneProof/PicZeroAbVarCharZero.lean`), and phisurj's theorems in
characteristic `0` (`Contrib/OneProof/PhiSurjCharZero.lean`). The originals are unchanged.

coeff-field-tc (landed on main by the integrator, regenerated here on TailZ73 with fold-b100's generator, `TailZ74`):
`eigenformCoeffFieldFinite_proof` proves `DSCoeffExt.EigenformCoeffFieldFinite` outright, so `heckePrimeIntegralToRational` and
`gamma1IntegralBasis` leave the research bundle (copy reroute of the live path, originals unchanged).

fold-b105 (fold-chev regenerated, chevalley-free) removed the research field `chevalleyPerfect` (Chevalley over a perfect
field) with no new leaf: the chain read it only through `SemiAbDescend.semiAbelianDescendsPerfect_of_chevalley`,
and `ZInQ.HeightFix.SemiAbelianDescendsPerfect` is proved (`ZInQ.ChevFree.semiAbelianDescendsPerfect_proof`,
`Contrib/OneProof/ChevalleyFree.lean`). `OpenResearchLeaves49` (`TailZ75`) is `OpenResearchLeaves48` without it, and
`HDec.HSyn.sixContactMin_of_open68` enters the coeff-field-tc copy chain at `OpenResearchLeaves36EBCF` through the composite
conversion `openResearchLeaves36EBCF_of_OpenResearchLeaves49` (bypass, generated by `scratch/fold-b105/gen_chev_bypass.py`); no
declaration is copied or changed.

fold-b105 (pb-p1) replaced the research fields `panPrintedP` and `bergerPrintedVT` by `panPrintedF` (Pan,
arXiv:1901.07166v2 Thm 1.0.4) and `bergerSurveyF` (Berger's survey IV.5.1), both over Fontaine's `B_st` as
printed (`Contrib/OneProof/PanBergerFontaine.lean`); `r11r12` follows by `HDec.PkgI4.PanDict.panBerger_of_F`.
`OpenResearchLeaves51` (`TailZ77`) enters the chain at `OpenResearchLeaves36EBCF` through the composite conversion `openResearchLeaves36EBCF_of_OpenResearchLeaves51`
(bypass, generated by `scratch/fold-b105/gen_pbp1_bypass.py`); no declaration is copied or changed.

igusa-drop removed the research field `igusaGL2DSGalSome` (Diamond-Shurman Thm 7.6.3, printed form) with no new
leaf: the chain read it only through `AfTateLam.r16CoreY_of_ds965`, which uses it as `X1PointsConjugate`,
proved from `X0Transitive` (`AfTateLam.r16CoreY_of_ds965_x0`, `Contrib/OneProof/IgusaDrop.lean`).
`OpenResearchLeaves53` (`TailZ79`) is `OpenResearchLeaves52` without it, and `HDec.HSyn.sixContactMin_of_open72` enters the
chain at `OpenResearchLeaves36EBCF` through the composite conversion `openResearchLeaves36EBCF_of_OpenResearchLeaves53` (bypass, generated by
`scratch/igusa-drop/gen_igusa_drop.py`); no declaration is copied or changed.

bost-gr9 (folded by fold-b112) replaced the research field `bostLowerBoundAnSS` (Bost's bound, not cited by the manuscript and
strictly stronger than its citation) by `gaudronRemondSec9LowerAnSS` (Gaudron-Remond, Duke 2014, section 9, `h_F >= -(3/2) dim`, the
manuscript's citation at L894-895, over the printed semistability; `Contrib/OneProof/GaudronRemondSection9.lean`
and `GaudronRemondSection9SS.lean`). `OpenResearchLeaves54` (`TailZ80`) is `OpenResearchLeaves53` with the field replaced, and
`HDec.HSyn.sixContactMin_of_open73` goes through a copy of the 89 declarations of the chain that carry
the field (namespace `HDec.HSyn.GR9`, weaker-leaf bypass, generated by `scratch/fold-b112/gen_gr9_fold.py`); no
existing declaration is changed.

ss-faltings (folded by fold-b115) replaced the research field `sga7_IX_Cor3_3_Def34` (SGA 7 IX Cor. 3.3, not in the
manuscript's bibliography) by `faltingsSemistableHeightBC` (Faltings 1983 §3, p. 354, invariance of the height of a
semiabelian scheme under extension of the base field, read for Néron models: SGA 7 IX Cor. 3.3's content is
named inside this leaf; the manuscript uses it uncited at L596-598); the field of
semistable reduction is proved from Raynaud's criterion over `K(A[15])` (`Contrib/OneProof/SSFaltings.lean`).
`OpenResearchLeaves58` (`TailZ84`) is `OpenResearchLeaves57` with the field replaced, and `HDec.HSyn.sixContactMin_of_open77` goes through
`sixContactMin_of_open76_sf`, a copy of the chain of declarations that carry the field (`OneProof/H/SSFChain.lean`,
generated by `scratch/ss-faltings/gen/gen_chain.py`; bypass); no existing declaration is changed.

d2a6b (folded by fold-b116, chain and bypass regenerated on the post-ss-faltings top) replaced the research field
`sga7_IX_3_5_ForwardGeom_Def34` (SGA 7 IX 3.5, not in the manuscript's bibliography) by `elliotWildInertiaTrivial`
(the manuscript's uncited sentence L817-818); D2 now goes through Raynaud's criterion as cited at L816
(`silverbergZarhinThm35`), and A6 and the kernel field's good reduction (L529-530) through the model of `Y₃` over
ℤ[1/30] (`y3FullThreeRepZ30`; `Contrib/OneProof/A6Z30.lean`, `D2A6Wrap.lean`). `OpenResearchLeaves59` (`TailZ85`) is `OpenResearchLeaves58`
with the field replaced, and `HDec.HSyn.sixContactMin_of_open78` goes through `sixContactMin_of_open73_sf_u`, a copy of the
chain of declarations of `sixContactMin_of_open73_sf` (ss-faltings' chain) that carry the field
(`OneProof/H/D2A6Chain.lean`, generated by `scratch/fold-b116/gen-d2a6b/gen_chain.py`; bypass); no existing
declaration is changed. No SGA 7 statement remains a field.

The joint C8 fold (fold-c8: c8-conrad3, conrad-b3, ht-merge with derham-scholze and ht-abvar, and PR #86) removed the
added fields `picRepresentableAbVar` and `kleimanPicZeroProper954SiteQ` and the research field `hodgeTateDecompOr`,
and added `conradAppB` (Conrad App. B p. 32 and Prop. B.3, the manuscript's citation at L760-762),
`scholzeH1AbVar` (Scholze 2013 with the Hodge numbers of `H¹`, lem:de-rham-descent) and `t10TateDuality` (Milne):
step C8 now follows the manuscript (`C8Conrad.g12DetPZ_of_inputs`, `Contrib/OneProof/C8*.lean`), Poincaré's
complete reducibility is proved (`ZInQ.Contrib.CloudR2Poincare.poincareComplement_proof`), and
`hodgeTateDecompAbVar` comes from Scholze and Milne (`DeRhamScholze.HTMerge.hodgeTateDecompAbVar_of_scholzeH1`).
`OpenResearchLeaves61` and `OpenAddedLeaves28` (`TailZ87`) are the new generations, and `HDec.HSyn.sixContactMin_of_open80` goes through
`sixContactMin_of_open79_hm`, a copy of the chain of declarations that read the Weil-pairing fields of step C8
(`OneProof/H/C8Chain.lean`, generated by `scratch/fold-c8/fold_c8.py`; copy reroute); no existing declaration
is changed.

fold-cm (the CM-branch package, cm-branch, cm-branch2, cox-lattice and cm-fold-rebase; Jack's ruling, verbatim: "Fold now
at +4 (Recommended)") replaced the base of the chain, NoCM (FS5, from González–Rotger's Thm 5.12 on `X₆`, its count and the
`X₆` Kummer fibre), by the manuscript's CM branch (L581-631): the research field `gonzalezRotgerThm512X6RCF` is no longer
read, and the CM-branch inputs `cmFibreSplit` (glue), `fowlerProp27`, `cmjDegree`, `cmPotentialGood` and `cmHeight62`
(leaves pending review) became fields (none of these is still a field; each was discharged or replaced by the folds
below). `OpenResearchLeaves62` (`TailZ88`) is the new generation, and
`HDec.HSyn.sixContactMin_of_open81` goes through the chain of `sixContactMin_of_open80` with the CM inputs threaded and the
CM branch at its base (`Contrib/OneProof/CMBranchUC8.lean`, `OneProof/H/CMTopLive.lean`), the moduli row carried in its
weak form (`R5ptProps` as `True`, `OneProof/H/CMR5*.lean`) and the bundles without the field (`OneProof/H/CMOpen.lean`);
generated by `scratch/fold-cm/gen/`; copy reroute; no existing declaration is changed.
Its second component (y3-x6b, with y3-p1j and y3-x6) replaced the `X₆` witness of the moduli row by the row over
`Y₃` (`Y3X6.R1R2fpY3`, L411-526): the research fields `x6CoarseModuliIdeal` and `elkiesX6StarEveryIdeal` are no longer
read, and `y3ToP1j` (the manuscript's map `Y₃ → P¹_j`, L420-440; leaf pending review) and `heckeSqrtBranchAny` (glue,
formerly derived from Elkies' model of `X₆`; its `Y₃`-only argument is on the spot) are fields. `OpenResearchLeaves63`
(`TailZ89`) is the new generation, and `HDec.HSyn.sixContactMin_of_open82` goes through `OneProof/H/Y3Copy*.lean` and
`OneProof/H/Y3Open.lean` (generated by `scratch/fold-cm/gen/`; copy reroute).

hecke-sqrt proved `heckeSqrtBranchAny` from `y3ToP1j` (`SGRDirect.heckeSqrtBranchAny_proof`; autofold, `TailZ90`,
`OpenResearchLeaves64`, `HDec.HSyn.sixContactMin_of_open83`). nos-narrow removed `neronOggShafarevichSep` with no
replacement: its two live readers (the kernel field, L557-560, and A6, L752-753) read only good reduction ⇒ inertia
fixes prime-to-p torsion, which is proved (`NOSNarrow.nosForward_proof`). `OpenResearchLeaves65` (`TailZ91`) is the new
generation, and `HDec.HSyn.sixContactMin_of_open84` goes through `sixContactMin_of_open83_nos`, the chain of
`sixContactMin_of_open83` with the field omitted (`Contrib/OneProof/NOSNarrowChain.lean`, generated by
`scratch/nos-narrow-fold/gen_chain.py`; readers in `Contrib/OneProof/NOSNarrow.lean` and `NOSNarrowNC.lean`; copy
reroute); no existing declaration is changed.
Fork PR #106 and cm-port2 removed `deRhamVpAbVarDirect` (derived from the added fields `scholzeH1AbVar` and
`t10TateDuality` by `DeRhamScholze.HTMerge.deRhamVpAbVarDirect_of_scholzeH1Milne`, the manuscript's
lem:de-rham-descent route) and `cmFibreSplit` (cm-curve-order's proof on the live route,
`HDec.CMBranch.FibreSplit.cmFibreSplit_of_liveInputs_nos`, from six research fields, with nos-narrow's forward
implication in place of the removed NOS field). `OpenResearchLeaves66` (`TailZ92`, autofold) is the new generation and
`HDec.HSyn.sixContactMin_of_open85` the new top.
faltings-dict2 (with faltings-dict and faltings-restate) replaced `faltingsSemistableHeightBC` by Faltings' Lemma 1 as
printed (`faltingsLemma1DVRPrint`, Invent. Math. 73 (1983) p. 350; leaf, rated LEAF): the field is
`ZInQ.FaltingsRestate.faltingsSemistableHeightBC_of_faltingsLemma1Print` from the leaf, `silverbergZarhinThm35` and
`neronSchemeExtensionDedekind`. `OpenResearchLeaves67` (`TailZ93`, autofold) is the new generation and
`HDec.HSyn.sixContactMin_of_open86` the new top.
fowler-unique (with fowler-bridges) replaced `fowlerProp27` by Fowler's Proposition 2·7 as printed
(`fowlerProp27PrintCanonical`, Math. Proc. Cambridge Philos. Soc. 180 (2026) p. 615; leaf, rated LEAF): the field is
`HDec.CMBranch.FowlerBridges.fowlerProp27_of_canonical` from the leaf, Lean proving that the order of discriminant Δ and
its proper class number are determined by Δ. `OpenResearchLeaves68` (`TailZ94`, autofold) is the new generation and
`HDec.HSyn.sixContactMin_of_open87` the new top.
bsh-family proved `bShStandardModel` outright (`BShFamily.bShStandardModel_proof`, no new leaf).
`OpenResearchLeaves69` (`TailZ95`, autofold) is the new generation and `HDec.HSyn.sixContactMin_of_open88` the new top.
cm-serre-tate (fork PR #132) proved `cmPotentialGood` from the leaf `neronSchemeExtensionDedekind` by the Serre–Tate route
(`HDec.CMSerreTate.cmPotentialGood_of_neronSchemeExtensionDedekind`, no new leaf). `OpenResearchLeaves70` (`TailZ96`,
autofold) is the new generation and `HDec.HSyn.sixContactMin_of_open89` the new top.
elliot-wild (fork PR #133) replaced `elliotWildInertiaTrivial` by Silverberg–Zarhin's Theorem 3.3 (`silverbergZarhinThm33`;
rated glue) through Raynaud's criterion (`SZRaynaud.elliot_of_sz33`). `OpenResearchLeaves71` (`TailZ97`, autofold) is the
new generation and `HDec.HSyn.sixContactMin_of_open90` the new top.
cmj-close (j-descent4, j-descent5) replaced `cmjDegree` by Fowler's degree statement as printed (`cmjDegreePrint`,
Math. Proc. Cambridge Philos. Soc. 180 (2026) section 2·1, p. 613; leaf, rated LEAF): the field is
`HDec.CMBranch.CMjBridges.cmjDegree_of_print_closed` from the leaf, with j-descent4's `abVarFunctionFieldGenusOne`
(proved unconditionally) and Lean proving that the order of discriminant Δ and its proper class number are determined
by Δ. `OpenResearchLeaves72` (`TailZ98`, autofold) is the new generation and `HDec.HSyn.sixContactMin_of_open91` the new top.
Five outside discharges (fork PRs #152, #156, #153, #155, #157) proved `neronSchemeExtensionDedekind`
(`NeronDVR.neronSchemeExtensionDedekind_proof`) and `faltingsLemma1DVRPrint`
(`ZInQ.FaltingsRestate.faltingsLemma1DVRPrint_proof`) outright, `r9a` and `r9b` from `gaudronRemondThm14AnSS`,
`silverbergZarhinThm35` and the proved `neronSchemeExtensionDedekind`
(`ZInQ.Contrib.TateFiniteApproximation.faltingsSemisimple_of_existing_leaves`, `faltingsTate_of_existing_leaves`), and
`y3ToP1j` from `y3FullThreeRepZ30` and `deligneCanonicalModelY3EveryPrint` (`Y3P1j.y3ToP1j_of_printed_moduli`); no
new leaf. `OpenResearchLeaves73` (`TailZ99`, autofold) is the new generation and `HDec.HSyn.sixContactMin_of_open92`
the new top.
An outside discharge (fork PR #177) proved Silverberg–Zarhin's Theorem 3.3 outright
(`SZRaynaud.silverbergZarhinThm33_proof`, `Contrib/OneProof/SZThm33/`); no new leaf. `OpenResearchLeaves74`
(`TailZ100`, autofold) is the new generation and `HDec.HSyn.sixContactMin_of_open93` the new top (25 → 24 assumptions).
The same PR derives Theorem 3.5 from the semistable reduction theorem (`SZRaynaud.silverbergZarhinThm35_of_sz34`).
sz35-swap-1121 folds that swap after a two-lens reading of SZ Thm. 3.4 / SGA 7 IX Th. 3.6 (faithful, sound): the leaf
`silverbergZarhinThm34` (Grothendieck's semistable reduction theorem, SZ Thm. 3.4, pp. 405–406) replaces
`silverbergZarhinThm35` (Raynaud's criterion), which `SZRaynaud.silverbergZarhinThm35_of_sz34` proves from it with the
proved Theorem 3.3. `OpenResearchLeaves76` (`TailZ102`, autofold) is the new generation and
`HDec.HSyn.sixContactMin_of_open95` the new top (24 → 24 assumptions).

bcdt-print replaced the frozen `ZInQ.Manuscript.PoleS12.BCDTThmA` by BCDT Theorem A as printed
(`ZInQ.Contrib.RC53Assist.BCDTPrint.BCDTThmAPrinted`: condition (2) of Breuil–Conrad–Diamond–Taylor,
J. Amer. Math. Soc. 14 (2001), Theorem A, for an eigenform of weight 2 on `Γ₁(N)` at some level `N`;
leaf, rated LEAF): the hypothesis is `ZInQ.Contrib.RC53Assist.BCDTPrint.bcdtThmA_of_printed` from the
leaf, Lean proving the trivial nebentypus (the Hecke relation against the recurrence of the curve's
coefficients at good primes, Dirichlet's theorem for the diamond operators, then `Γ₀(N)`).

The forward-rank fold replaces the two root arguments `hB` and `hK` with `hRank`, the rank-one line of
Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed. (2009), Appendix C, Evidence 16.5.5, p. 453.
Only Mordell–Weil rank one is used here; the pole proof does not use the finite-Sha conclusion.
Theorem 5.3, the Cassels–Tate pairing, and the H bundles are unchanged (26 → 25 assumptions).
Its record cites Miller's Theorem 4.4, from which
`ZInQ.Manuscript.ForwardRankLiterature.silvermanRankOne_of_miller` proves it.

Diamond–Shurman, Theorem 9.6.5, p. 404 (corrected fourth printing, 2016), supplies the
weight-at-least-two representation in its
prime-ideal convention. Lean proves the comparison with the existing inertia and arithmetic Frobenius
interfaces. This changes one premise without adding to the count; ds965-reroute-fold (below) later removed the
premise from the live route.

pb-refereed-fold (`TailZ103`, docs/research/pb-refereed-fold.md) took `panPrintedF` to `panThm104F`,
the same statement, token for token, with Fontaine's definition of potential semistability
(Astérisque 223 (1994), Exp. III, 5.6.1 and 1.8.5) in place of Brinon–Conrad's unrefereed notes;
Pan's theorem was read in arXiv:1901.07166v2, and the numbering in J. Amer. Math. Soc. 35 (2022) is
unchecked. It also replaced `bergerSurveyF` by `colmezThm01` (Colmez, Astérisque 319 (2008),
Théorème 0.1), which is strictly stronger: Colmez prints the basis form of semistability, which
implies the dimension form `IsPstF` (`bergerSurveyF_of_colmez`), and the converse needs the
`G_K`-regularity of `B_st`, not proved here. That swap is undone: `bergerSurveyF` is the field
again, sourced to Berger, Invent. Math. 148 (2002), the manuscript's citation (theorem number to be
checked), with Fontaine's definitions; Colmez's theorem is kept as a record (it passed an
adversarial AI reading, docs/research/pb-adversarial-readings.md). The count does not
change.

`OpenResearchLeaves77` (`TailZ103`) is pb-refereed-fold's generation and `HDec.HSyn.sixContactMin_of_open96` its top
(24 → 24 assumptions). The berger restore described above keeps the number of assumptions but moves one of them
from published to glue in the strict count: `colmezThm01` had been read against its print, and Berger 2002 has not.

outside-fold-1126 (`TailZ104`, autofold) folds a proof of Conrad's Appendix B over `ℚ_p`,
`ZInQ.Contrib.SenWeightZero.conradAppB_proof` (`Contrib/OneProof/ConradAppB.lean`, from the rank-one weight-zero Sen
theorem): `conradAppB` is discharged with no new leaf. `OpenAddedLeaves29` is the new generation and
`HDec.HSyn.sixContactMin_of_open97` the new top (24 → 23 assumptions).

ds965-reroute-fold (`TailZ105`, fork PR #197) removes `dsThm965AtPrimes` without proving it. Its readers on the live
route are served by `modularHTCoeff` (weight at least 2) and `dsThm966Printed` (weight 1) through the copy chain
`Contrib/OneProof/DS965Reroute/Chain1` to `Chain5`, whose top is `sixContactMin_of_open96_ds`; the determinant clause
of `R14Det`, which the live route does not read, is dropped there. `OpenResearchLeaves78` is the new generation and
`HDec.HSyn.sixContactMin_of_open98` the new top (23 → 22 assumptions).

tate-prints-fold (`TailZ106`, the rows of fork PR #213, docs/research/tate-prints-adversarial-readings.md) replaces
the added fields `scholzeH1AbVar` and `t10TateDuality` by two single-print leaves, `colmez1992DeRhamAbVar` (Colmez,
Math. Ann. 292 (1992), Théorème 5.2 (i)-(ii), p. 639) and `fontaine1982HTAbVar` (Fontaine, Invent. Math. 65 (1982),
Théorème 2 and its proof, p. 388). `DeRhamScholze.TatePrints.vpDual_of_colmezFontaine` derives from them the one
field `vpDual` that vpdual-merge's copy chain (`Contrib/OneProof/VpDualMerge/Chain.lean`, top
`sixContactMin_of_open98_vp`) reads in place of the pair. `OpenAddedLeaves30` is the new generation and
`HDec.HSyn.sixContactMin_of_open99` the new top (22 → 22 assumptions).

gr14-printed (`TailZ107`, autofold, fork PR #209, `Contrib/OneProof/GR14Printed/README.md`) restates
`gaudronRemondThm14AnSS` with the printed hypotheses: Gaudron and Rémond assume `g ≥ 1` throughout (Duke Math. J. 163
(2014), p. 2058) and take isogenies to be surjective with finite kernel (p. 2062, a locator no reading covers yet),
while the field covered every `g` and used `IsIsogeny`. The leaf `gaudronRemondThm14Printed`
(`ZInQ.GR14Printed.GaudronRemondThm14Printed`) has `1 ≤ g` and `IsIsogenyPrinted`, and keeps the field's
specialization `K′ = k` and its split of the printed couple into two isogenies of degree at most κ, which is weaker
than the couple. `ZInQ.GR14Printed.gaudronRemondThm14AnSS_of_printed` proves the old field from it (the case `g = 0`
and `isIsogenyPrinted_iff` are proved in Lean), and `gaudronRemondThm14Printed_iff` proves the two equivalent.
`OpenResearchLeaves79` is the new generation and `HDec.HSyn.sixContactMin_of_open100` the new top (22 → 22
assumptions).

m1-afshimura (docs/research/m1-afshimura.md) supplies the field `afShimura` by its proof, `AfTateLam.afShimura_proof`
(`Contrib/OneProof/AfShimuraProof.lean`). The live route read `shimuraThm1Af` only to build that field, in the copies
of `DS965Reroute/Chain3`, so `shimuraThm1Af` is removed from `OpenResearchLeaves79`, `OpenResearchLeaves78`, the copy
chain and its vpdual-merge copy; the generations off the live route keep it. `AfShimura` carries only quotient
existence, the coefficient recurrence and the finiteness of `K_f`: it is weaker than Shimura 1973 Theorem 1, and its
proof is not a Lean proof of that theorem. No generation is added (22 → 21 assumptions).

cmj-reroute-fold (`TailZ114`, `Contrib/OneProof/CMjReroute/README.md`) removes `cmjDegreePrint` without proving it.
Its one reader on the live route, `CMBranch.faltingsHeight_le_bcm`, used it (as `cmjDegree`) only to bound the class
number of the CM order `R` of the matrix-unit curve by `[L:ℚ]`, before Fowler's Prop. 2·7 at `n = D`. The copy chain
`Contrib/OneProof/CMjReroute/Chain1` to `Chain4` (top `sixContactMin_of_open106_cmj`) applies Fowler at `n = 324` to a
sub-order `R₀ ⊆ R` with at most `324` proper ideal classes (`CMjReroute.cmBranchOut_of_bl`):
`CMjReroute.cmFibreSplitBL_of_liveInputs_nos` supplies `R₀` from the inputs of the CM split, as the order of the CM
point of the fibre, whose ring class field has degree at most the number of points of a fibre of `Y₃ → P¹_j`, by
Shimura's reciprocity law in `Y3Hodge.DeligneCanonicalModelY3EveryPrint`, which the chain derives from the rows that
replaced the field `deligneCanonicalModelY3EveryPrint`. `OpenResearchLeaves85` is the new generation and
`HDec.HSyn.sixContactMin_of_open107` the new top (33 → 32 assumptions).

cmheight62-fold (`TailZ115`, autofold, fork PR #252, `Contrib/OneProof/CMHeight62Full/`) proves `cmHeight62` in Lean,
with no hypotheses: `ZInQ.Contrib.CMHeight62Full.cmHeight62_unconditional` is `cmHeight62_of_step7'` applied to
`step7_unconditional`, the bound `|N_{L/ℚ} D| ≤ N(J)^12` for a proper smooth group model, from a local comparison at
every finite place (`CMHeight62Full/FinalAssembly.lean`). No leaf enters. `OpenResearchLeaves86` is the new generation
and `HDec.HSyn.sixContactMin_of_open108` the new top (32 → 31 assumptions).

y3-milne-1128 (`TailZ116`, fork PR #261, `Contrib/OneProof/DelignePrintShapedMilne/`) builds its generation from the cmj
chain's `OpenResearchLeaves83CMJ`: `deligneCanonicalModelY3EveryPrint` is filled by
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne` from `voightQMComplexModuliPrint` and four rows from
Boutot–Carayol (Astérisque 196–197, III 1.4 and Prop. (1.5)) and Milne (Clay Math. Proc. 4, Thm 14.8 and §14), and
`cmHeight62` by `cmHeight62_unconditional`; `cornutVatsalCMReciprocityPrint` and `fineModuliCanonicalModelGlue` leave.
`OpenResearchLeaves87` is the new generation and `HDec.HSyn.sixContactMin_of_open109` the new top (31 → 33 assumptions).

glue-leaves-1128 (`TailZ117`, autofold, fork PRs #223, #224, #232) replaces three fields by equivalent printed leaves,
at the same count: `silverbergZarhinThm34` by `silverbergZarhinThm34Printed` (SGA 7 I, Exp. IX, Th. 3.6, the Néron
model taken as given; `ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_iff_printed`), `afCharpolyDS965` by
`afConradThm514` (Conrad's Theorem 5.14 in the appendix to Ribet–Stein; `AfTateLam.Conrad.afCharpolyDS965_iff_conrad`)
and `gaudronRemondSec9LowerGR1Weak` by `gaudronRemondDuke163Bost` (Gaudron–Rémond, Duke 163, p. 2101, for g ≥ 1, with
g = 0 proved; `ZInQ.GRDuke163.gaudronRemondDuke163Bost_iff`). `OpenResearchLeaves88` is the new generation and
`HDec.HSyn.sixContactMin_of_open110` the new top (33 → 33 assumptions).

vonkanel-modulihol-1129 (`TailZ118`, fork PRs #271, #278, #279, #280 and #281; `Contrib/OneProof/VonKanelJ1/`,
`Contrib/OneProof/VonKanelReroute/`, `Contrib/OneProof/DelignePrintShapedMilne/ModuliHol.lean` and
`Contrib/OneProof/ModuliHolReroute/`) makes two replacements. First, `javanpeykarThm111An` is replaced by
`vonKanelLemma41Print` (von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1). The new row does not imply the old
one, so the fold re-roots: `VonKanelReroute/Chain1` to `Chain9` copy the 52 bundles and 124 theorems that carry the
field, with the field replaced, down to the consumer `CMBranch.nonCMBranch_of_u_y3c_nos`, which now reads
`G0Split.JavanpeykarJ1` from `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F` (Néron-model existence,
`faltingsSemistableHeightBC` and the semistable reduction theorem). Second, `milneShimuraFamilyPrint` and
`boutotCarayolRepresentabilityPrint`, which the chain reads only together, in `DelignePSMilne.holFamily_of_prints`, are
replaced by its conclusion `moduliMapHolomorphic` (`DelignePSMilne.ModuliMapHolomorphic`: the moduli map of every fine
moduli curve over ℚ is holomorphic in τ), proved from them by `DelignePSMilne.moduliMapHolomorphic_of_prints`;
`deligneCanonicalModelY3EveryPrint` is then filled by `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol` through
the copy chain `ModuliHolReroute/Chain1`, whose top `sixContactMin_of_open110_vk_h` this generation converts to.
`OpenResearchLeaves89` is the new generation and `HDec.HSyn.sixContactMin_of_open111` the new top (33 → 32
assumptions).

The rank fold (hrank-v1-1129; `Contrib/OneProof/PoleRCPointHyp.lean`, `Contrib/OneProof/SilvermanPointHyp.lean`,
`Contrib/OneProof/HRankTwist/` and `Contrib/OneProof/HRankV1/`, fork PRs #292, #293, #295 and #297–#301) replaces
the root argument `hRank`, Silverman's rank-one forward implication (Appendix C, Evidence 16.5.5), by eight printed
inputs:
`bcdtThmAPrinted` (Breuil, Conrad, Diamond and Taylor, J. Amer. Math. Soc. 14 (2001), Theorem A, with condition (2)
of the Introduction), `gzThm73NonTorsionAtLevel` (Gross and Zagier, Invent. Math. 84 (1986), Theorem (7.3) of
Chapter I, proved in Chapter V), `ddtProp212a` and `ddtThm31ae` (Darmon, Diamond and Taylor, Current Developments
in Mathematics 1995, Proposition 2.12(a) and Theorem 3.1(a), (e)), `serre1972Sec56a` and `serre1972Sec41Rem2Trace`
(Serre, Invent. Math. 15 (1972), §5.6 a) and §4.1, Remarques 2)), `alThm3` (Atkin and Lehner, Math. Ann. 185
(1970), Theorem 3) and `tate1974Thm2` (Tate, Invent. Math. 23 (1974), Theorem 2). From them and the research
bundle's `carayolThmAFrob`, `HRankV1.poleCompleteness_of_rows` proves pole completeness through
`PoleRC.PoleRCPointHyp`, a point of infinite order on each curve `E_ℓ` of analytic rank one, which suffices for
the pole construction (#292). The eight inputs are root hypotheses outside the H part (32 → 39 assumptions).

The trace fold (r6s-1129; `Contrib/OneProof/SerreTate/TraceOfTate.lean`, fork PR #320) removes the root argument
`serre1972Sec41Rem2Trace` (Serre, Invent. Math. 15 (1972), §4.1, Remarques 2), the trace clause): the theorem
`ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2` proves it from `tate1974Thm2` (Tate, Invent. Math.
23 (1974), Theorem 2), through the reduction of prime-to-`p` torsion at a place of `ℚ̄` above `p`, which is
injective, bijective by counting and compatible with Frobenius (39 → 38 assumptions).

The Cassels IV re-root (hct-1129; the row `Contrib/OneProof/CasselsIV/Row.lean`, on main since 2026-11-26, and
`Contrib/OneProof/CasselsIV/RowsFold.lean`, fork PR #306) re-cites the root argument `hCT` from Poonen and Stoll's
report of Cassels's theorem (Ann. of Math.
150 (1999), Introduction), which states it without proof, to Cassels, J. reine angew. Math. 211 (1962), Theorem
1.1, p. 95, as printed: an alternating biadditive form on Ш with values in ℚ/ℤ and the one-direction `m`-criterion,
for every elliptic curve over ℚ (`ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`). The binder keeps its
name and its type changes; `HRankV1.poleCompleteness_of_rows_casselsIV` proves pole completeness from it through
the form printed by Poonen and Stoll (`Contrib/OneProof/CasselsIV/Glue.lean`). The two statements are
incomparable, so the count is unchanged (38 assumptions).

The abproj fold (`TailZ119`, `OneProof/H/AbProjChain.lean`) removes the research fields
`egaIV1757SmoothNormal` (EGA IV (17.5.7)) and `raynaudLNM119Normal` (Raynaud, LNM 119, Ch. XI) with no
new leaf. The chain read them only as two arguments of
`Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`; `y3FullThreeRepZ30` now comes from the
seven printed rows by `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`, the
abelian-projective route of `Contrib/OneProof/AbelianProjective/`. `OpenResearchLeaves90` is the new
generation and `HDec.HSyn.sixContactMin_of_open112` the new top (38 → 36 assumptions).

The route C re-root (routec-fold; `Contrib/OneProof/HRankV1/RouteC/`) replaces the root argument
`bcdtThmAPrinted` (Breuil–Conrad–Diamond–Taylor's Theorem A) by `es24`, the newform of level 24 of Ligozat,
*Courbes modulaires de genre 1*, Theorem 2.2.3 (`ZInQ.Manuscript.PoleS12.HRankV1.ES24`: a newform of weight 2,
level 24 and trivial character with the coefficients of `E₁ = curve 1` at every `n > 0`). The rank rows read
Theorem A only at the curves `E_ℓ`; there `HRankV1.newformOfCurves_of_es24` gives the newform from the quadratic
twists of the newform of level 24 (`HRankV1.RouteC.exists_cuspForm_twist`), and the copied skeleton
`HRankV1.hRankV1Target_of_interfaces_curves` reads it. The count is unchanged.

The route C+ re-root (cplus-fold; `Contrib/OneProof/HRankV1/RouteC/AtkinLiRow.lean` and
`Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`) removes the root arguments `ddtProp212a`, `serre1972Sec56a`,
`ddtThm31ae`, `alThm3` and `tate1974Thm2` and adds `atkinLiTwistNewform` (Atkin and Li, Invent. Math. 48 (1978),
Theorem 3.1, Theorem 3.2 and Corollary 3.1: the twist of the newform of level 24 by the quadratic character of
`ℚ(√D)`, `D` odd, squarefree and prime to 3, is a newform of trivial character, coefficient by coefficient at every
`n > 0`; `ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform`). At `D = ℓ` it gives a newform with the
coefficients of `E_ℓ` at every `n > 0` (`HRankV1.allNNewformOfCurves_of_atkinLi`, from route C's
`RouteC.LFunction_qtwist_ecurve_eq` and `RouteC.curve_one_LFunction_even`), which Gross–Zagier's Theorem (7.3)
reads directly (`HRankV1.hRankV1Target_of_allN`); the local rows and the trace dictionary are no longer used, and
the research bundle's `carayolThmAFrob` is used only by the H part (36 → 32 assumptions).

The imq fold (`TailZ120`) removes the research field `fowlerProp27PrintCanonical` (Fowler, Proposition 2·7)
with no new leaf: `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` proves it for every `n`
(`Contrib/OneProof/ImagQuadClassNumber/`), from an explicit lower bound for the class numbers of imaginary
quadratic fields, vendored with its dependencies under `ImagQuadClassNumber/Vendor/`, and two bounds for orders
through Tau Ceti's ray class groups. `OpenResearchLeaves91` is the new generation and
`HDec.HSyn.sixContactMin_of_open113` the new top (32 → 31 assumptions).

The milne fold (`TailZ121`) removes the research fields `milneTorsionCount` (Milne, Abelian varieties (1986),
Remark 8.4 with Theorem 8.2), `milneProp207At3` and `milneProp207At5` (Proposition 20.7 at `n = 3` and `n = 5`)
with no new leaf: `Y3Buzzard.Rem84.milneRem84_proof` (`Contrib/OneProof/MilneRem84.lean`) counts the torsion points
of each geometric fibre with the torsion count of the vendored good-reduction library, and
`Y3Buzzard.Prop207.milneProp207_three` and `milneProp207_five` (`Contrib/OneProof/MilneProp207.lean`) make
multiplication by `3` and by `5` finite and étale, from `H101DirectFieldRoute.multiplication_etale` over the charts
of an affine cover. `OpenResearchLeaves92` is the new generation and `HDec.HSyn.sixContactMin_of_open114` the new
top (31 → 28 assumptions).

The zero-preserving fold (`TailZ122`) removes the research field `milneZeroPreservingHomLN` (Milne, Abelian
varieties (1986), Corollary 20.2(a), over locally noetherian bases) with no new leaf:
`Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof` (`Contrib/OneProof/ZeroPreservingLN/`) turns a morphism of
FECs that fixes the identity into an endomorphism of their fibre product and applies the endomorphism rigidity of
`Contrib/OneProof/MumfordRigidity.lean`, with `𝒪_S ≅ p_*𝒪_X` proved from vendored theorems of the Fermat's Last
Theorem development (`Contrib/ProperPushforward/`). `OpenResearchLeaves93` is the new generation and
`HDec.HSyn.sixContactMin_of_open115` the new top (28 → 27 assumptions).

The Thm125 fold (`TailZ123`) removes the research field `milneThm125Pts` (Milne, Abelian varieties (1986),
Theorem 12.5, on points) with no new leaf: `ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof`
(`Contrib/TorsionDensity/`) applies the density of `ℓ`-power torsion, vendored from the Fermat's Last Theorem
development (`Contrib/TorsionDensity/Vendor/`), to the closed set where two endomorphisms agree, and concludes from the
density of the `k`-points. `OpenResearchLeaves94` is the new generation and `HDec.HSyn.sixContactMin_of_open116` the
new top (27 → 26 assumptions).

The hypotheses of `frozenTarget` are therefore exactly the open statements. Discharging one means replacing a field or
hypothesis by its proof; the theorem's statement then loses that hypothesis.
-/

namespace ZInQ.OneProof

/-- **Theorem 1.1, from every statement still open:** the open H bundles, the manuscript's Theorem 5.3 over
its genuine Selmer condition, Cassels's Theorem 1.1 of 1962 (a pairing on Ш and its `m`-criterion) for every
elliptic curve over ℚ, and three printed inputs that give a point of infinite order on each curve `E_ℓ` of analytic
rank one (Ligozat's newform of level 24, Gross–Zagier's Theorem (7.3), Atkin–Li's theorem on twists of
newforms). Pole completeness (Theorem 5.2) uses Theorem 5.3, Cassels's theorem and the three printed inputs. -/
theorem _root_.ZInQ.OneProof.frozenTarget
    (r : HDec.HSyn.OpenResearchLeaves94) (t : HDec.HSyn.OpenTextbookLeaves18) (l : HDec.HSyn.OpenAddedLeaves31)
    (hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic)
    (es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24)
    (gzThm73NonTorsionAtLevel : ZInQ.Manuscript.PoleS12.HRankTwist.GZThm73NonTorsionAtLevel)
    (atkinLiTwistNewform : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform) :
    ZInQ.FrozenTarget :=
  ZInQ.exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness
    (HDec.HSyn.sixContactMin_of_open116 r t l)
    (ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus es24
      gzThm73NonTorsionAtLevel atkinLiTwistNewform hRC hCT)

end ZInQ.OneProof

#print axioms ZInQ.OneProof.frozenTarget

# Retired review rows

`reviews-retired.tsv` keeps the rows of `reviews.tsv` whose field is no longer an open hypothesis: the field was
replaced by a fold on wip/leaf-fold33b before the review landed on main (kleimanPicZeroProper by
kleimanPicZeroProper954, bostLowerBoundPrinted and gaudronRemondThm14Printed by the r3-residual `An` leaves,
javanpeykarPrintedMapHF by javanpeykarThm111, elkiesX6StarEvery by elkiesX6StarEveryIdeal, hGZ by hGZss). The
readings were of the old statements and do not rate the new ones; they are kept here as a record.

Later (batch TailZ72): the rows of gonzalezRotgerThm512X6 (replaced by gonzalezRotgerThm512X6RCF, gr512-bridge), bergerPrintedV (replaced by bergerPrintedVT, pb-pst) and modularHTPrinted (replaced
by modularHTCoeff, htnew-assembly) moved here for the same reason.

Later (fold-b105, pb-p1): the row of panPrintedP (replaced by panPrintedF, Pan over Fontaine's B_st as printed) moved here for the same reason.

Later (ds965-reroute-fold, #197): the rows of dsThm965AtPrimes moved here. The field was removed by a reroute (its readers now use modularHTCoeff and dsThm966Printed), with no replacement leaf; the readings, one of them a human reading of the characteristic-equation clause, are kept here as a record.

Later (item-m-fold, the rows of #219): the row of gaudronRemondSec9LowerAnSS moved here. The field was replaced by
gaudronRemondSec9LowerGR1Weak, Cor. 8.4 of Gaudron-Rémond (Comment. Math. Helv. 89 (2014)) weakened in Lean over the
height of a semi-abelian model, and gaudronRemondThm14Printed by gaudronRemondThm14GR1, the same theorem over that
height, with the leaf egaIV_9_7_7_OL; with it the new rows imply the old fields in Lean, and the converse is not
proved. gaudronRemondThm14Printed had no row in reviews.tsv (its earlier reading, of a different statement under the
same name, is the e1b31749 row above). The readings of the new rows are in docs/research/item-m-adversarial-readings.md.

Later (y3-f2-1127, the rows of #222 and #225): the rows of buzzardThm21Cor23V15 and serreRigidityLevel3 moved here.
Both were consequence rows of the y3FullThreeRepZ30 fold (#212). #225 replaces buzzardThm21Cor23V15 by
buzzardXDV15Lit, Buzzard's Thm 2.1 with Cor. 2.3 at V1(5) stated with his own level structures, and proves the old
statement from it in Lean; #222 proves, over Z[1/30], the fibre rigidity the chain took from serreRigidityLevel3,
from buzzardLemma22Full5 (Buzzard's Lemma 2.2) and milneThm125Pts (Milne's Thm 12.5) together with the rows
milneTorsionCount and milneZeroPreservingHomLN. With them
y3FullThreeRepZ30 is Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15 of eight rows. The readings of the old rows were of
the old statements; those of the new rows are sections 8 and 9 of docs/research/y3-adversarial-readings.md.

Later (y3-f3-1127, the rows of #226 and #243): the row of projectiveFalseEllipticCurve moved here. It was a
consequence row of the y3FullThreeRepZ30 fold (#212), resting on Buzzard's polarization, Lan's thesis and the Stacks
Project through step B-6. #243 replaces it by raynaudLNM119Normal, the statement printed in Raynaud, LNM 119 (1970),
Ch. XI, p. 159 (an abelian scheme over a normal base is projective, attributed there to Grothendieck), and proves in
Lean the form the construction uses, with the normality of the moduli curve from egaIV1757SmoothNormal (EGA IV (17.5.7),
#226). The reading of the old row was of the old statement; those of the new rows are sections 10 and 11 of
docs/research/y3-adversarial-readings.md.

Later (y3-colmez-1127, #247): the row of colmez1992DeRhamAbVar moved here. The field was replaced by
milneThm71Projective (Milne, Abelian varieties (1986), Thm 7.1: every abelian variety is projective) and
colmez1992DeRhamAbVarModel (Colmez 1992, Thm 5.2, on a proper model), from which
ZInQ.Contrib.ColmezProperModel.colmez1992DeRhamAbVar_of_model_milne proves it in Lean through the scheme-theoretic
closure. The readings of the old row were of the old statement; those of the new rows are section 6 of
docs/research/tate-prints-adversarial-readings.md.

Later (cmj-reroute-fold): the row of cmjDegreePrint moved here. The field was removed by a reroute, with no
replacement leaf: its one reader, the CM branch's bound h_F(E) <= B_cm, used it only to bound the class number of the
CM order of E by [L:Q] before Fowler's Prop. 2.7 at n = D. The reroute bounds instead by 324 the class number of a
sub-order, the order of the CM point of the fibre, from Shimura's reciprocity law in
Y3Hodge.DeligneCanonicalModelY3EveryPrint (which the conversion of TailZ112 proves from voightQMComplexModuliPrint,
cornutVatsalCMReciprocityPrint and fineModuliCanonicalModelGlue) and the fibre bound of Y3 -> P^1_j, and applies Fowler
at n = 324 (ZInQKernel/Contrib/OneProof/CMjReroute/README.md). The reading, a human reading of Fowler's p. 613 sentence
that the maintainer ruled YES for this field, is kept here as a record.

Later (cmheight62-fold, #252): cmHeight62 left the open statements, proved in Lean with no hypotheses
(ZInQ.Contrib.CMHeight62Full.cmHeight62_unconditional, ZInQKernel/Contrib/OneProof/CMHeight62Full/FinalAssembly.lean).
It had no row in reviews.tsv, so no row moves here; its rating in kinds.tsv (GLUE after the two-lens skeptic pass of
11-17, with Silverman's Prop. 1.1 unread) is retired with the field.

Later (y3-milne-1128, #256): the row of cornutVatsalCMReciprocityPrint moved here. The field left the board when the
Deligne row was rerouted through Milne's existence argument: DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne
proves Y3Hodge.DeligneCanonicalModelY3EveryPrint from voightQMComplexModuliPrint, boutotCarayolPolarizationPrint,
boutotCarayolRepresentabilityPrint, milneShimuraFamilyPrint and milneCanonicalModelPrint, and the reciprocity law at
CM points now comes from Milne's PEL criterion (milneCanonicalModelPrint) instead of Cornut-Vatsal's Lemma 3.11. The
reading of the old row stands as a record of Cornut-Vatsal's statement (docs/research/y3-adversarial-readings.md,
section 12, unit U15); those of the new rows are section 13.

Later (glue-leaves-1128, the rows of #223, #224 and #232): the rows of silverbergZarhinThm34, afCharpolyDS965 and
gaudronRemondSec9LowerGR1Weak moved here.

- **#223** replaces silverbergZarhinThm34 by silverbergZarhinThm34Printed: SGA 7 I, Exposé IX, Théorème 3.6, at
  S = Spec O, with the Néron model taken as given. This is the restatement that the human readings of CheyLoveday
  (c0534273, e9956cda) named as their follow-up. Lean proves it equivalent to the old field
  (ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_iff_printed, with the existence of Néron models proved). The
  earlier AI reading of the old statement (a728cb72) is kept with them.
- **#224** replaces afCharpolyDS965 by afConradThm514: Theorem 5.14 of Conrad's appendix to Ribet and Stein's
  lectures, without its dimension clause. Lean proves it equivalent to the old field
  (AfTateLam.Conrad.afCharpolyDS965_iff_conrad). The human reading of Diamond and Shurman's print (zachbaugher,
  7110be3e3), which rated that print a consequence, is kept as a record.
- **#232** replaces gaudronRemondSec9LowerGR1Weak by gaudronRemondDuke163Bost: the inequality as printed on p. 2101
  of Gaudron and Rémond's Duke paper, for g ≥ 1, with g = 0 proved. Lean proves it equivalent to the old field
  (ZInQ.GRDuke163.gaudronRemondDuke163Bost_iff). The earlier AI reading (5cafadc3f) of GR1 Cor. 8.4 over the same
  height stands as the reading of the proof that the Duke sentence cites.

The readings of the old rows were of the old statements. The readings of the new rows are in
docs/research/sga7-conrad-duke-readings-1128.md.

Later (vonkanel-reroute-1128, the row of [#271](https://github.com/Deicyde/diophantine-z-q/pull/271)):
javanpeykarThm111An left the open statements by a re-root, with no Lean proof of it. The new row vonKanelLemma41Print
is Lemma 4.1 of von Känel, The effective Shafarevich conjecture for abelian varieties of GL2-type, Forum Math. Sigma 9
(2021), e39, p. 8 ([DOI 10.1017/fms.2021.29](https://doi.org/10.1017/fms.2021.29)): the bounds for h_F(J_0(N)),
h_F(J_1(N)) and h_F(J(N)) as printed (ZInQKernel/Contrib/OneProof/VonKanelJ1/Print.lean). The chain read Javanpeykar's
Theorem 1.1.1 only at J = J_1(N), as G0Split.JavanpeykarJ1 in its one live consumer, CMBranch.nonCMBranch_of_u_y3c_nos
(ZInQKernel/Contrib/OneProof/NOSNarrowChain.lean). The fold fills that term by VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F
([#278](https://github.com/Deicyde/diophantine-z-q/pull/278)) from the new row, Néron-model existence,
faltingsSemistableHeightBC and the semistable reduction theorem, through a copy of the chain of bundles that carried
the old field (ZInQKernel/Contrib/OneProof/VonKanelReroute/). Von Känel derives his lemma from Javanpeykar's theorem, so the old row implies
the new one mathematically, which is not proved in Lean; the new row covers only the three modular families and does
not imply the old one, and the count does not change. javanpeykarThm111An had no row in reviews.tsv, so no row moves
here; its rating in kinds.tsv (GLUE: the composite of Thm 1.1.1 with §2.3 ruled 11-17, its locators page-checked
against arXiv v1 on 11-17 and against the journal version in
[da1435307](https://github.com/Deicyde/diophantine-z-q/commit/da1435307e1507c64cf7c07a30a18f399c8f5c7a)) is retired with the field. The AI audit
reading of Javanpeykar's statement under an earlier name (javanpeykarPrintedMapHF, e1b31749) stays above, and the
statement check credited to alreadydone
([#14, comment 6955406000](https://github.com/Deicyde/diophantine-z-q/issues/14#issuecomment-6955406000)) stays in
the credits. The reading of the new row is in docs/research/vonkanel-lemma41-readings-1128.md.

Later (moduli-hol-1129, [#280](https://github.com/Deicyde/diophantine-z-q/pull/280) and
[#281](https://github.com/Deicyde/diophantine-z-q/pull/281)): the rows of milneShimuraFamilyPrint and
boutotCarayolRepresentabilityPrint moved here, with the further reading of milneShimuraFamilyPrint against Milne,
Points on Shimura varieties mod p, Proc. Sympos. Pure Math. 33, Part 2 (1979). The two fields left the open statements
in a merge. The chain read them only together, in DelignePSMilne.holFamily_of_prints, and its conclusion is the new
row moduliMapHolomorphic (DelignePSMilne.ModuliMapHolomorphic, ZInQKernel/Contrib/OneProof/DelignePrintShapedMilne/ModuliHol.lean):
the moduli map of every fine moduli curve over Q is holomorphic. Lean proves the new row from the two old ones
(DelignePSMilne.moduliMapHolomorphic_of_prints), and DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol proves
Y3Hodge.DeligneCanonicalModelY3EveryPrint from it with voightQMComplexModuliPrint, boutotCarayolPolarizationPrint and
milneCanonicalModelPrint, through a copy of the two bundles that carried the old fields
(ZInQKernel/Contrib/OneProof/ModuliHolReroute/Chain1.lean). Neither old field follows from the new one, and the count
falls by one. The readings of the old rows stand as records: Boutot-Carayol III 1.4 (section 13, unit U24, LEAF) is the
print behind one of the two statements the new row follows from, and the derived steps of milneShimuraFamilyPrint
(unit U22), with the steps that Milne's Corvallis paper leaves outlined, asserted or unprinted (section 15, unit U28),
are the new row's flag (docs/research/y3-adversarial-readings.md).

Later (hrank-twist fold, 2026-11-29): the rows of hRank moved here. The pole proof read hRank only through a point of
infinite order on each curve E_l: frozenTarget passed it through rankOne_of_aec to PoleRC.crm_of_restrictedConverse_M,
which reads rank 1 only through PoleRC.exists_not_isOfFinAddOrder_of_rank. The fold removes hRank from the open
statements and adds eight printed rows, each a separate argument of frozenTarget, stated in
ZInQKernel/Contrib/OneProof/HRankTwist/: bcdtThmAPrinted (Breuil-Conrad-Diamond-Taylor, J. Amer. Math. Soc. 14 (2001),
Theorem A with condition (2)); gzThm73NonTorsionAtLevel (Gross-Zagier, Invent. Math. 84 (1986), Theorem (7.3),
clause 1), in the form proved in Chap. V §2, pp. 309-312); ddtProp212a and ddtThm31ae (Darmon-Diamond-Taylor, Fermat's
Last Theorem, 2007 revision, Prop. 2.12 (a), p. 57, and Thm 3.1 (a), (e), pp. 85-86); serre1972Sec56a and
serre1972Sec41Rem2Trace (Serre, Invent. Math. 15 (1972), §5.6 a), pp. 311-312, and §4.1, Remarques 2), p. 294, with
§3.6, pp. 290-291); alThm3 (Atkin-Lehner, Math. Ann. 185 (1970), Thm 3, p. 147); and tate1974Thm2 (Tate, Invent.
Math. 23 (1974), Thm 2, p. 187). The four readings of hRank were of the old statement: 119a412d of Silverman's report
(AEC, App. C, 16.5.5), and fa21b107, 014ea897b and a6d49800b of Miller, LMS J. Comput. Math. 14 (2011), Thm 4.4. They
do not rate the new rows and are kept here as a record; hRank's rating in kinds.tsv (GLUE: a weakening of Miller's
Thm 4.4, the same-count swaps to ForwardRankAtMostOne and MillerRankOneOnMinimalQ declined) is retired with the
field. The readings of the new rows are in docs/research/hrank-twist-readings-1129.md.

Later (trace fold, 2026-11-29): the rows of serre1972Sec41Rem2Trace moved here. The row stated the trace clause of
Serre, Invent. Math. 15 (1972), §4.1, Remarques 2), p. 294, at K = Q: for an integral equation minimal at every
prime, a prime p of good reduction and l ≠ p, inertia above p acts trivially on T_l and the reversed characteristic
polynomial of an arithmetic Frobenius is 1 − Tr(σ_p | T_l(Ẽ_p))·T + p·T². It is now a Lean theorem from the row
tate1974Thm2 (Tate, Invent. Math. 23 (1974), Theorem 2): ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2
(ZInQKernel/Contrib/OneProof/SerreTate/TraceOfTate.lean, #320), through the reduction of prime-to-p torsion at a
place of Qbar above p (injective, bijective by counting, compatible with the Frobenius), so frozenTarget no longer
takes it (39 → 38 open). The readings of the row (docs/research/hrank-twist-readings-1129.md, row R6S′) stand as
records; its strictest residual, Serre's Abelian l-adic representations not read, no longer matters.

Later (hct-cassels-iv fold, 2026-11-29): the reviews row 181efe5b of hCT, the AI audit reading of
Poonen-Stoll's report of Cassels's theorem (Ann. of Math. (2) 150 (1999), Introduction), moved here verbatim.
The statement changed to the printed form; Poonen–Stoll reports Cassels without proof (maintainer 11-21, #125).
hCT now states Theorem 1.1 of Cassels, Arithmetic on curves of genus 1. IV. Proof of the Hauptvermutung, J. reine
angew. Math. 211 (1962), p. 95, as printed, at k = ℚ for every elliptic curve over ℚ
(SelmerTwoPower.CasselsIVThm11Elliptic, ZInQKernel/Contrib/OneProof/CasselsIV/Row.lean, on main since
2026-11-26): an alternating biadditive form on Ш with values in Q/Z such that, for every m > 0, an element that
pairs to zero with every element killed by m is divisible by m in Ш. The fold changes the type of frozenTarget's
binder hCT and proves pole completeness through HRankV1.poleCompleteness_of_rows_casselsIV
(ZInQKernel/Contrib/OneProof/CasselsIV/RowsFold.lean), which reads the row through
ZInQKernel/Contrib/OneProof/CasselsIV/Glue.lean as the form printed by Poonen–Stoll
(SelmerTwoPower.CasselsTatePairingPS). The new statement gives a kernel equal to Ч, the infinitely divisible
elements of Ш, which is the maximal divisible subgroup only with the finiteness of the q-primary parts of Ш / Ч
that Cassels's proof asserts (p. 105); the old statement (kernel the maximal divisible subgroup) does not give the
criterion at a finite level m; so the two are incomparable, and the count does not change. hCT's old rating in
kinds.tsv (GLUE until read, #125) is replaced by the new rating. The reading of the new row is in
docs/research/hct-cassels-iv-readings-1129.md.

Later (raynaud copy withdrawn, 2026-11-29): the reviews row 9b926ade of raynaudLNM119Normal moved here verbatim.
It read Raynaud, Lecture Notes in Math. 119 (1970), Ch. XI, p. 159, and Ch. XII, p. 185, in the publisher's free
preview, which was fetched from a host whose robots rules disallow the AI agents. Under the source-access decision of
2026-11-29 that copy is withdrawn; LNM 119 is not openly licensed, and no lawful copy was found (GDZ has no copy of
the volume), so the row is GLUE in both counts until a lawful copy of Ch. XI is read. The reading itself
(docs/research/y3-adversarial-readings.md, section 11, unit U13) stays as a record.

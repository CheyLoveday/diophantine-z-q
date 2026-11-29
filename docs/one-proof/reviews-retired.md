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

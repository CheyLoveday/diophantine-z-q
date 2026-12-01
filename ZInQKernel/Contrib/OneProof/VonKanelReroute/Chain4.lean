import ZInQKernel.Contrib.OneProof.VonKanelReroute.Chain3
import ZInQKernel.Contrib.OneProof.DS965Reroute.Chain3

/-! # The live chain with von Känel's Lemma 4.1 (part 4 of 9)

Copies of the declarations of the live chain under `HDec.HSyn.sixContactMin_of_open110` that
carry the Javanpeykar row, each with the suffix `_vk` (bundles and theorems), in the original
namespaces. The row is the field `vonKanelLemma41Print` (von Känel, Lemma 4.1) in place of
`javanpeykarThm111An` and `javanpeykarBound`. At the gen-8 hand-off
(`researchLeaves7_of_open8_hf_eb_sf_u_y3c_nos_ds_vk`) it gives the field
`j1 : G0Split.JavanpeykarJ1` through `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`, in place of
`r18`, and the non-CM branch reads `r.j1` where it applied `javanpeykarJ1_of_le`. Each copied
block keeps the scope and options of its source block (named in its `-- copied from` line); the
originals are unchanged.
-/

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:224
--   (HDec.HSyn.OpenResearchLeaves60_y3x6NOSDS)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn
/-- `OpenResearchLeaves60` without `gonzalezRotgerThm512X6RCF` (fold-cm). -/
structure OpenResearchLeaves60_y3x6NOSDS_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), pp. 513-514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1
    that is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- R12 (pb-p1, fold-b105). Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 (=
    arXiv:1901.07166v2 Thm 1.0.4 p. 5 with Conj. 1.0.1 p. 2; the manuscript cites this arXiv
    version), p >= 5, printed form with 'potentially semi-stable in the sense of Fontaine' in
    Fontaine's dimension form (Brinon-Conrad §5.2 pp. 67-68, Thm 9.3.5 p. 148) over the image in
    B_dR of Brinon-Conrad's B_st (Def. 9.2.3 p. 138, abstract; embedded pp. 140-142 with log p =
    0; injective by Thm 9.2.10 p. 143, not proved in Lean), A_cris p. 128 with its image in B_dR^+
    p. 129, on a model V = E^n (model-independent: PstModel.localIsPstF_iff_forall); otherwise as
    pb-fix3's PanPrintedP. Replaces panPrintedP (with bergerSurveyF: r11r12 by
    HDec.PkgI4.PanDict.panBerger_of_F). -/
  panPrintedF : _root_.HDec.PkgI4.PanDict.PanPrintedF
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
    K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
    characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS),
    every prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic
    Frobenius sigma at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda},
    DS Exercise 9.5.2(a)) has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda.
    Statement = aftate-fix2's AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff,
    Iff.rfl); it implies r16-close's glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- Fontaine, as printed by Berger, An introduction to the theory of p-adic representations
    (Geometric aspects of Dwork theory, de Gruyter 2004; arXiv math/0210184v1) section II.5.1, p.
    19: the Tate modules of abelian varieties are de Rham, i.e. dim_K D_dR(V_p(A)) = dim_{Q_p}
    V_p(A) with D_dR(V) = (B_dR (x)_{Q_p} V)^{G_K} a K-space through K -> Kbar -> B_dR^+. Lean
    form: A over a finite F/Q_p, G_F acting through gfToGqp (image G_{F'}, F' the image of F in
    Qbar_p, so the print's K is F'), D_dR = DeRhamPrint.Direct.ddrF an F'-space through iotaF : F'
    -> Qbar_p -> B_dR^+ -> B_dR, the unique theta-compatible lift (iotaPlusF_unique),
    G_F-invariant (bdrAct_iotaF). Equivalent to the old field deRhamVpAbVarPrinted by the tower
    law (deRhamVpAbVarPrinted_of_direct and its converse, proved). Berger's B_dR = B_dR^+[1/t]
    matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarDirect : _root_.DeRhamPrint.Direct.DeRhamVpAbVarDirect
  /-- Hodge-Tate decomposition of V_p(A), tensor form OR Hom form, bases chosen, dimensions
    unnamed: C_p (x) V_p(A) = C_p(1)^a + C_p^b (Fontaine, Invent. Math. 65 (1982), Theoreme
    principal, if printed in tensor form) or Hom_{Q_p}(V_p(A), C_p) = C_p^a + C_p(-1)^b (Tate 1967
    4, corollary on Hom(T(G), C), good reduction; Fontaine 1982, if printed in Hom form); the Hom
    form implies the tensor form by C_p-dualization proved in Lean (htdecomp-or); locators
    UNVERIFIED -/
  hodgeTateDecompOr : _root_.ZInQ.Contrib.HodgeTateOr.HodgeTateDecompOr
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
    embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level,
    l | N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda}
    / Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l,
    with either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight
    +1) or (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1),
    the multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product,
    the print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor
    C_l(w))^G = htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual
    and the coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Faltings, Endlichkeitssaetze fuer abelsche Varietaeten ueber Zahlkoerpern, Invent. Math. 73
    (1983), 349-366 (bibliography faltings1983, diophantine_zq.tex L11084-11086), §3, p. 354 (page
    read 11-17): the height of a semiabelian scheme does not change under extension of the base
    field; read for Neron models, which needs N'^0 = (N^0)_{R'} under semistability (SGA 7 IX Cor.
    3.3 / BLR 7.4/3, cited neither there nor in the manuscript; that content is part of this
    leaf). Stated over the kernel's objects (ZInQ.SSFaltings.FaltingsSemistableHeightBC): if the
    Neron model N of A_L over O_L is semistable (height-split's IsSemistable), the Neron model N'
    of A_{L'} for L'/L finite has N'.height = N.height (metrized Hodge line, Faltings'
    normalization (i/2)^g, degree normalized). The manuscript uses it uncited at L596-598 ('This
    extension does not change its stable Faltings height') and throughout through the stable
    height (L598, L876). A consequence of SS2 (faltingsSemistableHeightBC_of_ss2). With Raynaud's
    criterion (SemistableReductionThmIF, proved) it gives the height rows R18, R19, R21, R22,
    StableHeightFinite and R20's lower half (Contrib/OneProof/SSFaltings.lean) in place of SGA 7
    IX Cor. 3.3 (ss-faltings). -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- ELLIOT (provenance (a): the uncited sentence of diophantine_zq.tex L817-818, 'Its wild
    inertia acts trivially on each V_l(A) with l != p'), stated at a finite place of a number
    field (SZRaynaud.ElliotWildInertiaTrivial): semistable reduction in Silverberg-Zarhin's sense
    implies every wild inertia element acts trivially on T_l(A), l invertible. True and standard
    (SGA 7 IX 3.5 with wild inertia pro-p; SZRaynaud.elliot_of_semistableUnipotent), but the
    manuscript cites nothing. With silverbergZarhinThm35 it gives D2 (d2a6-reroute:
    Contrib/OneProof/D2WildNF.lean) and replaces sga7_IX_3_5_ForwardGeom_Def34. -/
  elliotWildInertiaTrivial : _root_.SZRaynaud.ElliotWildInertiaTrivial
  /-- R11 (pb-p1, fold-b105). Berger's theorem (Invent. Math. 148 (2002), Theoreme 0.7 = Cor.
    5.22 in the author copy (Theoreme 0.8 there is Sen's theorem) = Theoreme 0.6 = Theoreme 5.19
    of arXiv:math/0102179v3; journal locator UNVERIFIED) in the printed form of
    Brinon-Conrad Thm 9.3.5 p. 148 ('only if' half): potentially semistable over the image in B_dR
    of Brinon-Conrad's B_st (as above), dimension form (Brinon-Conrad §5.2 pp. 67-68), for a de
    Rham p-adic representation V = E^n of G_Qp. Replaces bergerPrintedVT. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5; Milne,
    Introduction to Shimura varieties, sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B =
    (2,-3|Q), stated as the print states it, for every witness (Y, Phi) of the printed fine-moduli
    clause list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly
    the print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for
    every g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*,
    h_A) = (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab
    for the classical topology, O acting by functoriality, the complex structure of Lie A through
    a holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's
    reciprocity law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), printed form over the printed semistability: Gaudron-Remond,
    Polarisations et isogenies, Duke Math. J. 163 (2014), 2057-2108, section 9, proof of Lemme
    9.1, p. 2098 (read by the locator audit, locators R21; cited by the manuscript at
    diophantine_zq.tex L894-895, step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a
    number field, Faltings' original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS
    (semistable reduction as printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS
    (strictly stronger: -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
    BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
    BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
    BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- Gaudron-Remond, Duke Math. J. 163 (2014) Thm 1.4 (p. 2060; kappa p. 2058; read by the
    audit), over the stable height with the metric on A_tau(C)^an (r3-residual) and semistable
    reduction as printed (identity component of the special fibre semi-abelian over k(p) and over
    k(p)bar; semistab-assembly). GaudronRemondThm14An verbatim with IsSemistableRes replaced by
    IsSemistablePrinted; it implies GaudronRemondThm14An (gaudronRemondThm14An_of_ss). -/
  gaudronRemondThm14AnSS : _root_.ZInQ.SemistabAssembly.GaudronRemondThm14AnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- Silverberg-Zarhin, Semistable reduction and torsion subgroups of abelian varieties, Ann.
    Inst. Fourier 45 (1995), 403-420, Theorem 3.5, p. 406 (Raynaud's criterion as
    diophantine_zq.tex L816 cites it; the manuscript's bibliography L11077): over any field with a
    discrete valuation, n >= 3 not divisible by the residue characteristic, the n-torsion defined
    over the field itself (the print allows an unramified extension), then semistable reduction in
    Silverberg-Zarhin's sense (section 3, p. 405): the identity component of the special fibre
    over the residue field of every Neron model is an extension of an abelian variety by a torus,
    not necessarily split (DictModels.RaynaudOr.IsSemistableResT). Replaces raynaudSemistableSHOr
    (SGA 7 IX 4.7, not in the manuscript's bibliography): its specialization to strictly henselian
    DVRs, left disjunct (SZRaynaud.raynaudSemistableSHOr_of_sz35). The step to the kernel's
    semistability (geometric fibre, split torus) is SZRaynaud.isSemistable_of_sz (Stacks 04KV,
    proved) -/
  silverbergZarhinThm35 : _root_.SZRaynaud.SilverbergZarhinThm35
  /-- y3-route-a, the manuscript's own conclusion (diophantine_zq.tex L473-477; one object: the
    integral model X35/G5 of Y3 with its universal family): the moduli problem of abelian surfaces
    with an action of the maximal order O of B = (2,-3|Q) and full O-linear level-3 structure
    (QMAbSchemeP: at every geometric point eta : O/3O = A_s[3], i.e. a section of Isom_O(O/3O,
    A[3])) is represented on locally noetherian Z[1/30]-schemes by a proper smooth curve over
    Z[1/30] with a universal QMAbSchemeP; its generic fibre is Y3 (proved:
    Y3RouteA.y3RepresentableQ_of_z30 gives Y3Audit.Y3RepresentableQ). Manuscript derivation:
    Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and Cor. 2.3 at V1(5) over Z[1/30] (L443-446); full
    five-marking (L447-449); the finite etale sheaf Isom_O(O/3O, A[3]), nonempty on geometric
    fibres since the Tate lattice is free of rank one over O_3 (L449-462); free action of G5 =
    (O/5O)^x by torsion-freeness of 1 + 3M4(Z3) (L465-472); quotient X35/G5 and descent of the
    universal abelian scheme with polarization, O-action and three-marking (L472-477). Weaker than
    the manuscript: proper for projective, locally noetherian universe-0 bases, no polarization
    (equivalent through the canonical principal polarization, relative Lemma P: ON THE SPOT, not
    proved in the tree). Implies Y3Fix.Y3FineModuliAbP (Y3RouteA.y3FineModuliAbP_of_z30). -/
  y3FullThreeRepZ30 : _root_.Y3RouteA.Y3FullThreeRepZ30
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
    CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
    Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
    (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi)
    with number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda})
    that is irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius
    of trace a_p and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim
    V^{I_p} + integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A +
    conductor of local Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved
    from the Frobenius determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element).
    Carayol's own form (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form
    (no pi_{f,p}, Weil-Deligne representations or local Langlands in Lean). Replaces
    carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- r16-thm1 (round 2), kept in r16-thm1b: the bridge B-Sh. Shimura's standard model of X_1(N)
    over Q with its Q-rational Hecke correspondences xi_p and diamond operators <d> is the
    kernel's model: for every X with IsX1Gen, a rational point and Jacobian J, there are
    endomorphisms T_p, <d> of J over Q acting on classes of the points x_tau by the double-coset
    formulas IsHeckeT, IsDiamond (pinned by AfTateLam.HeckePin). Same statement as
    AfTateLam.HeckeJ1DS (heckeJ1DS_of_bSh). Split (r16-thm1b section 3): (B2) rationality of the
    Hecke ring over Q on Shimura's model is printed in Shimura 1973 p. 526 (AI page read, no
    citation on the page); (B3) a Q-rational correspondence induces an endomorphism of J over Q
    (standard); left ON THE SPOT: (B1) the kernel's IsX1Gen model is Shimura's standard model
    (defined in Shimura 1971, which the 1973 print cites) and (B4) Shimura's xi_p, <d> act on the
    classes of the x_tau by DS's double-coset formulas (convention dictionary). -/
  bShStandardModel : _root_.R16Thm1.BShStandardModel
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- y3-x6 (glue, open): sgr-direct's `HeckeSqrtBranchAny` (for a triple with R1fp, R1hecke, R2fp
    and a Galois `E/ℚ(X)` with the normalization chart, `E ∋ √(c(27X + 16))`, `c ∈ ℚ^×`), formerly
    derived from Elkies' model of `X₆`; on the `Y₃` route it is the quadratic subcover of `Y₃ →
    P¹_j` ramified over `−16/27` and `∞` (the branch indices `4, 6, 2` at L421-422;
    docs/research/y3-x6.md §4). The step from the branch data to a global square root is the
    on-the-spot argument of y3-x6 §4 (not in the manuscript, which gives only the local equation
    at L521-526). -/
  heckeSqrtBranchAny : _root_.SGRDirect.HeckeSqrtBranchAny
end HDec.HSyn
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:449
--   (HDec.HSyn.OpenResearchLeaves59_y3x6NOSDS)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn
/-- `OpenResearchLeaves59` without `gonzalezRotgerThm512X6RCF` (fold-cm). -/
structure OpenResearchLeaves59_y3x6NOSDS_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), p. 514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1 that
    is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- R12 (pb-p1, fold-b105). Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 (=
    arXiv:1901.07166v2 Thm 1.0.4 p. 5 with Conj. 1.0.1 p. 2; the manuscript cites this arXiv
    version), p >= 5, printed form with 'potentially semi-stable in the sense of Fontaine' in
    Fontaine's dimension form (Brinon-Conrad §5.2 pp. 67-68, Thm 9.3.5 p. 148) over the image in
    B_dR of Brinon-Conrad's B_st (Def. 9.2.3 p. 138, abstract; embedded pp. 140-142 with log p =
    0; injective by Thm 9.2.10 p. 143, not proved in Lean), A_cris p. 128 with its image in B_dR^+
    p. 129, on a model V = E^n (model-independent: PstModel.localIsPstF_iff_forall); otherwise as
    pb-fix3's PanPrintedP. Replaces panPrintedP (with bergerSurveyF: r11r12 by
    HDec.PkgI4.PanDict.panBerger_of_F). -/
  panPrintedF : _root_.HDec.PkgI4.PanDict.PanPrintedF
  /-- aftate-fix2 (r16-det fold): the Hecke operators on J_1(N) over Q. For N >= 2, every model X
    of Diamond-Shurman's X_1(N)_alg with chosen generators (j_X, t_X) of K(X) = Q(j, f_1)
    (IsX1Gen: the integer relations of (j_X, t_X) are those of (j(tau), f_1(tau)), f_1 =
    T5Glue.weber <1,tau> (1/N)), every rational point P0 and every Jacobian (J, aj) (Albanese
    property): there are endomorphisms T_p (every prime p) and <d> (d in (Z/N)^*) of J over Q
    acting on degree-0 divisor classes of the points x_tau (AtTau: the complex point where every g
    in K(X) whose meromorphic function on H has a limit c at tau is regular with value c) by DS's
    double-coset formulas: T_p[x_tau] = sum_{j<p} [x_{(tau+j)/p}] + [x_{g(p tau)}] (last term for
    p not dividing N; g in SL_2(Z), N | c, d = p mod N), <d>[x_tau] = [x_{g tau}]. -/
  heckeJ1DS : _root_.AfTateLam.HeckeJ1DS
  /-- aftate-fix2 (r16-det fold): Shimura's A_f over Q. For a newform f in S_2(Gamma_1(N)) with
    nebentypus chi, N >= 2, X, (j_X, t_X), P0, (J, aj) as in heckeJ1DS and any T_p, <d> with DS's
    divisor action: K_f is a number field, and there are A, pi : J -> A and theta : K_f ->
    End^0(A) with IsAfQuotient (pi surjective, kills I_f J, universal among homomorphisms to
    abelian varieties killing I_f J; I_f = image of the kernel of T_p -> a_p(f), <d> -> chi(d) on
    the free algebra) and IsAfAction (theta(a_p) is the endomorphism induced by T_p, theta(chi(d))
    the one induced by <d>). -/
  afShimura : _root_.AfTateLam.AfShimura
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
    K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
    characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS),
    every prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic
    Frobenius sigma at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda},
    DS Exercise 9.5.2(a)) has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda.
    Statement = aftate-fix2's AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff,
    Iff.rfl); it implies r16-close's glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- Fontaine, as printed by Berger, An introduction to the theory of p-adic representations
    (Geometric aspects of Dwork theory, de Gruyter 2004; arXiv math/0210184v1) section II.5.1, p.
    19: the Tate modules of abelian varieties are de Rham, i.e. dim_K D_dR(V_p(A)) = dim_{Q_p}
    V_p(A) with D_dR(V) = (B_dR (x)_{Q_p} V)^{G_K} a K-space through K -> Kbar -> B_dR^+. Lean
    form: A over a finite F/Q_p, G_F acting through gfToGqp (image G_{F'}, F' the image of F in
    Qbar_p, so the print's K is F'), D_dR = DeRhamPrint.Direct.ddrF an F'-space through iotaF : F'
    -> Qbar_p -> B_dR^+ -> B_dR, the unique theta-compatible lift (iotaPlusF_unique),
    G_F-invariant (bdrAct_iotaF). Equivalent to the old field deRhamVpAbVarPrinted by the tower
    law (deRhamVpAbVarPrinted_of_direct and its converse, proved). Berger's B_dR = B_dR^+[1/t]
    matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarDirect : _root_.DeRhamPrint.Direct.DeRhamVpAbVarDirect
  /-- Hodge-Tate decomposition of V_p(A), tensor form OR Hom form, bases chosen, dimensions
    unnamed: C_p (x) V_p(A) = C_p(1)^a + C_p^b (Fontaine, Invent. Math. 65 (1982), Theoreme
    principal, if printed in tensor form) or Hom_{Q_p}(V_p(A), C_p) = C_p^a + C_p(-1)^b (Tate 1967
    4, corollary on Hom(T(G), C), good reduction; Fontaine 1982, if printed in Hom form); the Hom
    form implies the tensor form by C_p-dualization proved in Lean (htdecomp-or); locators
    UNVERIFIED -/
  hodgeTateDecompOr : _root_.ZInQ.Contrib.HodgeTateOr.HodgeTateDecompOr
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
    embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level,
    l | N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda}
    / Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l,
    with either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight
    +1) or (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1),
    the multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product,
    the print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor
    C_l(w))^G = htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual
    and the coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Faltings, Endlichkeitssaetze fuer abelsche Varietaeten ueber Zahlkoerpern, Invent. Math. 73
    (1983), 349-366 (bibliography faltings1983, diophantine_zq.tex L11084-11086), §3, p. 354 (page
    read 11-17): the height of a semiabelian scheme does not change under extension of the base
    field; read for Neron models, which needs N'^0 = (N^0)_{R'} under semistability (SGA 7 IX Cor.
    3.3 / BLR 7.4/3, cited neither there nor in the manuscript; that content is part of this
    leaf). Stated over the kernel's objects (ZInQ.SSFaltings.FaltingsSemistableHeightBC): if the
    Neron model N of A_L over O_L is semistable (height-split's IsSemistable), the Neron model N'
    of A_{L'} for L'/L finite has N'.height = N.height (metrized Hodge line, Faltings'
    normalization (i/2)^g, degree normalized). The manuscript uses it uncited at L596-598 ('This
    extension does not change its stable Faltings height') and throughout through the stable
    height (L598, L876). A consequence of SS2 (faltingsSemistableHeightBC_of_ss2). With Raynaud's
    criterion (SemistableReductionThmIF, proved) it gives the height rows R18, R19, R21, R22,
    StableHeightFinite and R20's lower half (Contrib/OneProof/SSFaltings.lean) in place of SGA 7
    IX Cor. 3.3 (ss-faltings). -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- ELLIOT (provenance (a): the uncited sentence of diophantine_zq.tex L817-818, 'Its wild
    inertia acts trivially on each V_l(A) with l != p'), stated at a finite place of a number
    field (SZRaynaud.ElliotWildInertiaTrivial): semistable reduction in Silverberg-Zarhin's sense
    implies every wild inertia element acts trivially on T_l(A), l invertible. True and standard
    (SGA 7 IX 3.5 with wild inertia pro-p; SZRaynaud.elliot_of_semistableUnipotent), but the
    manuscript cites nothing. With silverbergZarhinThm35 it gives D2 (d2a6-reroute:
    Contrib/OneProof/D2WildNF.lean) and replaces sga7_IX_3_5_ForwardGeom_Def34. -/
  elliotWildInertiaTrivial : _root_.SZRaynaud.ElliotWildInertiaTrivial
  /-- R11 (pb-p1, fold-b105). Berger's theorem (Invent. Math. 148 (2002), Theoreme 0.7 = Cor.
    5.22 in the author copy (Theoreme 0.8 there is Sen's theorem) = Theoreme 0.6 = Theoreme 5.19
    of arXiv:math/0102179v3; journal locator UNVERIFIED) in the printed form of
    Brinon-Conrad Thm 9.3.5 p. 148 ('only if' half): potentially semistable over the image in B_dR
    of Brinon-Conrad's B_st (as above), dimension form (Brinon-Conrad §5.2 pp. 67-68), for a de
    Rham p-adic representation V = E^n of G_Qp. Replaces bergerPrintedVT. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5; Milne,
    Introduction to Shimura varieties, sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B =
    (2,-3|Q), stated as the print states it, for every witness (Y, Phi) of the printed fine-moduli
    clause list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly
    the print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for
    every g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*,
    h_A) = (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab
    for the classical topology, O acting by functoriality, the complex structure of Lie A through
    a holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's
    reciprocity law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), printed form over the printed semistability: Gaudron-Remond,
    Polarisations et isogenies, Duke Math. J. 163 (2014), 2057-2108, section 9, proof of Lemme
    9.1, p. 2098 (read by the locator audit, locators R21; cited by the manuscript at
    diophantine_zq.tex L894-895, step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a
    number field, Faltings' original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS
    (semistable reduction as printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS
    (strictly stronger: -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
    BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
    BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
    BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- Gaudron-Remond, Duke Math. J. 163 (2014) Thm 1.4 (p. 2060; kappa p. 2058; read by the
    audit), over the stable height with the metric on A_tau(C)^an (r3-residual) and semistable
    reduction as printed (identity component of the special fibre semi-abelian over k(p) and over
    k(p)bar; semistab-assembly). GaudronRemondThm14An verbatim with IsSemistableRes replaced by
    IsSemistablePrinted; it implies GaudronRemondThm14An (gaudronRemondThm14An_of_ss). -/
  gaudronRemondThm14AnSS : _root_.ZInQ.SemistabAssembly.GaudronRemondThm14AnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- Silverberg-Zarhin, Semistable reduction and torsion subgroups of abelian varieties, Ann.
    Inst. Fourier 45 (1995), 403-420, Theorem 3.5, p. 406 (Raynaud's criterion as
    diophantine_zq.tex L816 cites it; the manuscript's bibliography L11077): over any field with a
    discrete valuation, n >= 3 not divisible by the residue characteristic, the n-torsion defined
    over the field itself (the print allows an unramified extension), then semistable reduction in
    Silverberg-Zarhin's sense (section 3, p. 405): the identity component of the special fibre
    over the residue field of every Neron model is an extension of an abelian variety by a torus,
    not necessarily split (DictModels.RaynaudOr.IsSemistableResT). Replaces raynaudSemistableSHOr
    (SGA 7 IX 4.7, not in the manuscript's bibliography): its specialization to strictly henselian
    DVRs, left disjunct (SZRaynaud.raynaudSemistableSHOr_of_sz35). The step to the kernel's
    semistability (geometric fibre, split torus) is SZRaynaud.isSemistable_of_sz (Stacks 04KV,
    proved) -/
  silverbergZarhinThm35 : _root_.SZRaynaud.SilverbergZarhinThm35
  /-- y3-route-a, the manuscript's own conclusion (diophantine_zq.tex L473-477; one object: the
    integral model X35/G5 of Y3 with its universal family): the moduli problem of abelian surfaces
    with an action of the maximal order O of B = (2,-3|Q) and full O-linear level-3 structure
    (QMAbSchemeP: at every geometric point eta : O/3O = A_s[3], i.e. a section of Isom_O(O/3O,
    A[3])) is represented on locally noetherian Z[1/30]-schemes by a proper smooth curve over
    Z[1/30] with a universal QMAbSchemeP; its generic fibre is Y3 (proved:
    Y3RouteA.y3RepresentableQ_of_z30 gives Y3Audit.Y3RepresentableQ). Manuscript derivation:
    Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and Cor. 2.3 at V1(5) over Z[1/30] (L443-446); full
    five-marking (L447-449); the finite etale sheaf Isom_O(O/3O, A[3]), nonempty on geometric
    fibres since the Tate lattice is free of rank one over O_3 (L449-462); free action of G5 =
    (O/5O)^x by torsion-freeness of 1 + 3M4(Z3) (L465-472); quotient X35/G5 and descent of the
    universal abelian scheme with polarization, O-action and three-marking (L472-477). Weaker than
    the manuscript: proper for projective, locally noetherian universe-0 bases, no polarization
    (equivalent through the canonical principal polarization, relative Lemma P: ON THE SPOT, not
    proved in the tree). Implies Y3Fix.Y3FineModuliAbP (Y3RouteA.y3FineModuliAbP_of_z30). -/
  y3FullThreeRepZ30 : _root_.Y3RouteA.Y3FullThreeRepZ30
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
    CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
    Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
    (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi)
    with number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda})
    that is irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius
    of trace a_p and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim
    V^{I_p} + integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A +
    conductor of local Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved
    from the Frobenius determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element).
    Carayol's own form (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form
    (no pi_{f,p}, Weil-Deligne representations or local Langlands in Lean). Replaces
    carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- y3-x6 (glue, open): sgr-direct's `HeckeSqrtBranchAny` (for a triple with R1fp, R1hecke, R2fp
    and a Galois `E/ℚ(X)` with the normalization chart, `E ∋ √(c(27X + 16))`, `c ∈ ℚ^×`), formerly
    derived from Elkies' model of `X₆`; on the `Y₃` route it is the quadratic subcover of `Y₃ →
    P¹_j` ramified over `−16/27` and `∞` (the branch indices `4, 6, 2` at L421-422;
    docs/research/y3-x6.md §4). The step from the branch data to a global square root is the
    on-the-spot argument of y3-x6 §4 (not in the manuscript, which gives only the local equation
    at L521-526). -/
  heckeSqrtBranchAny : _root_.SGRDirect.HeckeSqrtBranchAny
end HDec.HSyn
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:688
--   (HDec.HSyn.OpenResearchLeaves54SFU_y3x6NOSDS)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.all false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
/-- `OpenResearchLeaves54SFU` without `gonzalezRotgerThm512X6RCF` (fold-cm). -/
structure OpenResearchLeaves54SFU_y3x6NOSDS_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- dict-models, printed form under either reading of 'semistable': Raynaud's criterion, SGA 7 I
    Exp. IX Prop. 4.7 (number UNVERIFIED) over a strictly henselian DVR, with the conclusion the
    disjunction of semistability over k(s) (general torus) and on the geometric special fibre.
    With geomConnOfRationalPoint (the k(s) -> kbar ascent is proved) replaces raynaudSemistableSH.
    -/
  raynaudSemistableSHOr : _root_.DictModels.RaynaudOr.RaynaudSemistableSHOr
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), p. 514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1 that
    is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- Carayol 1986, Theoreme (A), at F = Q, weight 2, packaged printed form over K_{f,lambda},
    with Ribet's irreducibility and oddness (r17-print, r17-rebase): for a printed newform f (Tau
    Ceti Newform N 2) with number field K_f and a place lambda | l of K_f, there is a continuous
    rho : G_Q -> GL_2(K_{f,lambda}) (Mathlib adicCompletion), irreducible (no stable subspace
    other than 0 and K_{f,lambda}^2), odd (some involution c in G_Q has det rho(c) = -1),
    unramified at p not dividing N l with arithmetic-Frobenius trace a_p(f), whose Serre-Tate
    conductor exponent at every prime p != l is v_p(N). The passage to r17 (Burnside's form from
    irreducible + odd; IsNewform = printed newform; extension of scalars to Qbar_l; absolute
    irreducibility gives semisimplicity; conductor invariance under scalar extension and
    isomorphism; Brauer-Nesbitt with Chebotarev) is proved in Lean. Replaces r17-print's
    carayolThmA (CarayolPrinted.carayolThmA_of_irr), which replaced r17. -/
  carayolThmAIrr : _root_.CarayolPrinted.CarayolThmAIrr
  /-- R12 (pb-p1, fold-b105). Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 (=
    arXiv:1901.07166v2 Thm 1.0.4 p. 5 with Conj. 1.0.1 p. 2; the manuscript cites this arXiv
    version), p >= 5, printed form with "potentially semi-stable in the sense of Fontaine" over
    Fontaine's B_st = B_cris[log p~] inside B_dR (Berger, arXiv:math/0210184v1, II.3.1 and
    II.3.3), basis form, on a model V = E^n; otherwise as pb-fix3's PanPrintedP. Replaces
    panPrintedP (with bergerSurveyF: r11r12 by HDec.PkgI4.PanDict.panBerger_of_F). -/
  panPrintedF : _root_.HDec.PkgI4.PanDict.PanPrintedF
  /-- aftate-fix2 (r16-det fold): the Hecke operators on J_1(N) over Q. For N >= 2, every model X
    of Diamond-Shurman's X_1(N)_alg with chosen generators (j_X, t_X) of K(X) = Q(j, f_1)
    (IsX1Gen: the integer relations of (j_X, t_X) are those of (j(tau), f_1(tau)), f_1 =
    T5Glue.weber <1,tau> (1/N)), every rational point P0 and every Jacobian (J, aj) (Albanese
    property): there are endomorphisms T_p (every prime p) and <d> (d in (Z/N)^*) of J over Q
    acting on degree-0 divisor classes of the points x_tau (AtTau: the complex point where every g
    in K(X) whose meromorphic function on H has a limit c at tau is regular with value c) by DS's
    double-coset formulas: T_p[x_tau] = sum_{j<p} [x_{(tau+j)/p}] + [x_{g(p tau)}] (last term for
    p not dividing N; g in SL_2(Z), N | c, d = p mod N), <d>[x_tau] = [x_{g tau}]. -/
  heckeJ1DS : _root_.AfTateLam.HeckeJ1DS
  /-- aftate-fix2 (r16-det fold): Shimura's A_f over Q. For a newform f in S_2(Gamma_1(N)) with
    nebentypus chi, N >= 2, X, (j_X, t_X), P0, (J, aj) as in heckeJ1DS and any T_p, <d> with DS's
    divisor action: K_f is a number field, and there are A, pi : J -> A and theta : K_f ->
    End^0(A) with IsAfQuotient (pi surjective, kills I_f J, universal among homomorphisms to
    abelian varieties killing I_f J; I_f = image of the kernel of T_p -> a_p(f), <d> -> chi(d) on
    the free algebra) and IsAfAction (theta(a_p) is the endomorphism induced by T_p, theta(chi(d))
    the one induced by <d>). -/
  afShimura : _root_.AfTateLam.AfShimura
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
    K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
    characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS),
    every prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic
    Frobenius sigma at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda},
    DS Exercise 9.5.2(a)) has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda.
    Statement = aftate-fix2's AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff,
    Iff.rfl); it implies r16-close's glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- y3-fix, printed form (representability, one object: the fine moduli scheme Y3 with its
    universal family): the moduli problem of abelian surfaces with an action of the maximal order
    O of B = (2,-3|Q) and full level-3 structure in Mumford's form (GIT Def. 7.1, O-linear: at
    every geometric point s the sections eta(a), a in O/3O, are exactly the points of A_s(k)[3])
    is represented over Q by a proper smooth curve (some (Y, Phi) satisfies R1fpPropsAbP; no
    Qbar-point clause). Buzzard, Duke Math. J. 87 (1997) section 1; Boutot-Carayol, Asterisque
    196-197 (1991) ch. III; Milne 1979; Mumford GIT Def. 7.1, Thm 7.9; locators UNVERIFIED.
    Consequence form: universal property used on proper smooth curve bases and read on field
    points; base Q. Equivalent to the kernel's level form over Q-schemes (Y3Fix.toKer, Y3Fix.ofKer
    from mumfordTorsionAlgClosed). -/
  y3FineModuliAbP : _root_.Y3Fix.Y3FineModuliAbP
  /-- Fontaine, as printed by Berger, An introduction to the theory of p-adic representations
    (Geometric aspects of Dwork theory, de Gruyter 2004; arXiv math/0210184v1) section II.5.1, p.
    19: the Tate modules of abelian varieties are de Rham, i.e. dim_K D_dR(V_p(A)) = dim_{Q_p}
    V_p(A) with D_dR(V) = (B_dR (x)_{Q_p} V)^{G_K} a K-space through K -> Kbar -> B_dR^+. Lean
    form: A over a finite F/Q_p, G_F acting through gfToGqp (image G_{F'}, F' the image of F in
    Qbar_p, so the print's K is F'), D_dR = DeRhamPrint.Direct.ddrF an F'-space through iotaF : F'
    -> Qbar_p -> B_dR^+ -> B_dR, the unique theta-compatible lift (iotaPlusF_unique),
    G_F-invariant (bdrAct_iotaF). Equivalent to the old field deRhamVpAbVarPrinted by the tower
    law (deRhamVpAbVarPrinted_of_direct and its converse, proved). Berger's B_dR = B_dR^+[1/t]
    matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarDirect : _root_.DeRhamPrint.Direct.DeRhamVpAbVarDirect
  /-- Hodge-Tate decomposition of V_p(A), tensor form OR Hom form, bases chosen, dimensions
    unnamed: C_p (x) V_p(A) = C_p(1)^a + C_p^b (Fontaine, Invent. Math. 65 (1982), Theoreme
    principal, if printed in tensor form) or Hom_{Q_p}(V_p(A), C_p) = C_p^a + C_p(-1)^b (Tate 1967
    4, corollary on Hom(T(G), C), good reduction; Fontaine 1982, if printed in Hom form); the Hom
    form implies the tensor form by C_p-dualization proved in Lean (htdecomp-or); locators
    UNVERIFIED -/
  hodgeTateDecompOr : _root_.ZInQ.Contrib.HodgeTateOr.HodgeTateDecompOr
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
    embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level,
    l | N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda}
    / Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l,
    with either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight
    +1) or (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1),
    the multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product,
    the print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor
    C_l(w))^G = htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual
    and the coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- ss-faltings: Faltings 1983, invariance of the height of a semistable Néron model under
    finite extension (`ZInQ.SSFaltings.FaltingsSemistableHeightBC`); replaces the SGA 7 IX Cor.
    3.3 fields. -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- Grothendieck, SGA 7 I, Exp. IX, Prop. 3.5, p. 350, (i) => (iv) at sigma = tau over a
    strictly henselian DVR with K^s (as r6u), with semistable reduction in the form of Def. 3.4
    read through Def. 2.1.5: a Neron model whose geometric special fibre has no G_a in its
    identity component (GaRigidity.SGA7.HasSemistableReductionDef34). Replaces r6u: the dictionary
    (extension of an abelian variety by a split torus => no G_a) is proved by rigidity for G_a
    (GaRigidity.noGaSubgroup_of_semiAbelian) -/
  r6u : _root_.HDec.D2A6.R6U
  /-- R11 (pb-p1, fold-b105). Berger's theorem (Invent. Math. 148 (2002), Theoreme 0.7 = Cor.
    5.22 in the author copy (Theoreme 0.8 there is Sen's theorem) = Theoreme 0.6 = Theoreme 5.19
    of arXiv:math/0102179v3; journal locator UNVERIFIED) in the printed form of
    Berger, An introduction to the theory of p-adic representations (arXiv:math/0210184v1, IV.5.1
    p. 30, IV.5.3 p. 31): a de Rham p-adic representation V = E^n of G_Qp is potentially
    semistable over Fontaine's B_st = B_cris[log p~] (II.3.1, II.3.3), basis form (I.2.3).
    Replaces bergerPrintedVT. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5; Milne,
    Introduction to Shimura varieties, sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B =
    (2,-3|Q), stated as the print states it, for every witness (Y, Phi) of the printed fine-moduli
    clause list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly
    the print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for
    every g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*,
    h_A) = (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab
    for the classical topology, O acting by functoriality, the complex structure of Lie A through
    a holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's
    reciprocity law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), printed form over the printed semistability: Gaudron-Remond,
    Polarisations et isogenies, Duke Math. J. 163 (2014), 2057-2108, section 9, proof of Lemme
    9.1, p. 2098 (read by the locator audit, locators R21; cited by the manuscript at
    diophantine_zq.tex L894-895, step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a
    number field, Faltings' original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS
    (semistable reduction as printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS
    (strictly stronger: -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
    BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
    BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
    BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- Gaudron-Remond, Duke Math. J. 163 (2014) Thm 1.4 (p. 2060; kappa p. 2058; read by the
    audit), over the stable height with the metric on A_tau(C)^an (r3-residual) and semistable
    reduction as printed (identity component of the special fibre semi-abelian over k(p) and over
    k(p)bar; semistab-assembly). GaudronRemondThm14An verbatim with IsSemistableRes replaced by
    IsSemistablePrinted; it implies GaudronRemondThm14An (gaudronRemondThm14An_of_ss). -/
  gaudronRemondThm14AnSS : _root_.ZInQ.SemistabAssembly.GaudronRemondThm14AnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- y3-x6 (glue, open): sgr-direct's `HeckeSqrtBranchAny` (for a triple with R1fp, R1hecke, R2fp
    and a Galois `E/ℚ(X)` with the normalization chart, `E ∋ √(c(27X + 16))`, `c ∈ ℚ^×`), formerly
    derived from Elkies' model of `X₆`; on the `Y₃` route it is the quadratic subcover of `Y₃ →
    P¹_j` ramified over `−16/27` and `∞` (the branch indices `4, 6, 2` at L421-422;
    docs/research/y3-x6.md §4). The step from the branch data to a global square root is the
    on-the-spot argument of y3-x6 §4 (not in the manuscript, which gives only the local equation
    at L521-526). -/
  heckeSqrtBranchAny : _root_.SGRDirect.HeckeSqrtBranchAny
end HDec.HSyn
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:899
--   (HDec.HSyn.GR9.OpenResearchLeaves36EBCFSFU_y3x6NOSDS)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.all false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
/-- `GR9.OpenResearchLeaves36EBCFSFU` without `gonzalezRotgerThm512X6` (fold-cm). -/
structure OpenResearchLeaves36EBCFSFU_y3x6NOSDS_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  r11r12 : PkgI4.PanBerger
  eigenformHTNew : _root_.ZInQ.Contrib.HodgeSplit.EigenformHTNew
  /-- height-split, H-17: Bost's lower bound `h_D(A) ≥ −(g/2) log 2π` (Sém. Bourbaki 795),
    replaces `r21`. -/
  bostLowerBound : _root_.ZInQ.HeightSplit.GRBostBound
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- height-split, H-15: Gaudron–Rémond 2014 Thm 1.4 over the published stable height, replaces
    `r19`. -/
  gaudronRemondThm14 : _root_.ZInQ.HeightSplit.GaudronRemondThm14
  /-- fold34-eichler (eichler-bound): the upper bound `card CM(R) ≤ 2^{b(R)} h(R)`
    (`GR56.R5fpCountLe`), the only
  half of González–Rotger's count that the chain reads (`FS5NoCM.nocm_on_witness_le`); replaces
  this generation's
  count field of the same name. -/
  gonzalezRotgerProp56X6 : _root_.GR56.R5fpCountLe
  /-- gt-unip, printed form, strictly henselian base: SGA 7 I Exp. IX Prop. 3.5, direction
    semistable => (sigma-1)^2 = 0 on T_l = lim A(K^s)[l^n] for sigma in inertia, one sigma at a
    time (the print gives (sigma-1)(tau-1) = 0 and the converse); number UNVERIFIED. Semistability
    read on the geometric special fibre; reading risk: if the print reads it over k(s), this form
    exceeds the print by UnipotentForward.SemiAbelianDescendsSepClosed for imperfect residue
    fields only (the reading-robust variant is UnipotentForward.semistableUnipotent_of_forward).
    Replaces r6u; StrictHenselizationInside and the K^s axis are proved. -/
  r6u : _root_.HDec.D2A6.R6U
  /-- gt-rayclass (shimura-cft, rayclass-cft), composite of printed theorems: Shimura's Main
    Theorem I for the level-3 group K3 of B = (2,-3|Q) in Deligne's adelic form on the fine moduli
    scheme Y3 of QM abelian surfaces (R1fpPropsAb): the uniformization B^x_+ \ (H x (B (x) A_f)^x)
    / K3 = Y3(C), holomorphy in tau, the moduli clause at every u in O-hat^x (the object at
    Psi(tau,u) is C^2/iota(O)(tau,1)^T) and Shimura's reciprocity law at CM points. Replaces
    rayClassCMAb and shimuraFamilyAb. -/
  shimuraMainThmIDeligneY3AbU : _root_.RayClassCFT.ShimuraMainThmIDeligneY3AbU
  /-- r16-split: R16_EichlerShimuraJ1' with its rank-two clause deleted (a consequence of r16;
    R16Split.coreY_of_r16). For a newform f in S_2(Gamma_1(N)) with nebentypus chi and J = J_1(N):
    [K_f:Q] < infinity, and one Q-quotient pi : J ->> A with theta : K_f -> End^0(A), dim A =
    [K_f:Q], and arithmetic Frobenius at p not dividing N*l acting on every iota-component of
    V_l(A) with trace iota(a_p) and determinant iota(chi(p)) p. The rank-two clause is proved from
    dim A = [K_f:Q], mumfordTorsionAlgClosed and charPolyIndepOfEllAlgClosed (Mumford 19 Thm 4):
    R16Split.r16_of_printed. Still a composite of two printed theorems about Shimura's A_f, which
    has no Lean definition (no Hecke correspondences on X_1(N), no S_2 <-> H^0(X_1(N), Omega^1)
    comparison). -/
  r16CoreY : _root_.R16Split.R16CoreY
  /-- ss-faltings: Faltings 1983, invariance of the height of a semistable Néron model under
    finite extension (`ZInQ.SSFaltings.FaltingsSemistableHeightBC`); replaces the SGA 7 IX Cor.
    3.3 fields. -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- dict-models, printed form under either reading of 'semistable': Raynaud's criterion, SGA 7 I
    Exp. IX Prop. 4.7 (number UNVERIFIED) over a strictly henselian DVR, with the conclusion the
    disjunction of semistability over k(s) (general torus) and on the geometric special fibre.
    With geomConnOfRationalPoint (the k(s) -> kbar ascent is proved) replaces raynaudSemistableSH.
    -/
  raynaudSemistableSHOr : _root_.DictModels.RaynaudOr.RaynaudSemistableSHOr
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- ds965-reroute: R14 without its determinant, from the live rows `modularHTCoeff` (weight `k ≥
    2`) and `dsThm966Printed` (weight `1`) (`DS965Reroute.eigenformRepExistsG9_of_modularHT`);
    replaces the Diamond–Shurman 9.6.5 field. -/
  repExists : _root_.ZInQ.Contrib.G9.PkgI4.EigenformRepExists
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), p. 514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1 that
    is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- Carayol 1986, Theoreme (A), at F = Q, weight 2, packaged printed form over K_{f,lambda}
    (r17-print): for a printed newform f (Tau Ceti Newform N 2) with number field K_f and a place
    lambda | l of K_f, there is a continuous, absolutely irreducible (Burnside form) rho : G_Q ->
    GL_2(K_{f,lambda}) (Mathlib adicCompletion), unramified at p not dividing N l with
    arithmetic-Frobenius trace a_p(f), whose Serre-Tate conductor exponent at every prime p != l
    is v_p(N). The passage to r17 (IsNewform = printed newform, extension of scalars to Qbar_l,
    absolute irreducibility gives semisimplicity, conductor invariance under scalar extension and
    isomorphism, Brauer-Nesbitt with Chebotarev) is proved in Lean. Replaces r17. -/
  carayolThmA : _root_.CarayolPrinted.CarayolThmA
  /-- Fontaine: the Tate module V_p(A) of an abelian variety over a finite extension of Q_p is de
    Rham, D_dR(V) = (B_dR (x) V)^{G_F} (printed form; Berger 2004 I.3 records it, wording read by
    h-leaves; Fontaine Ann. of Math. 115 (1982) / LNM 1016 (1983) numbers UNVERIFIED); Berger's
    B_dR = B_dR^+[1/t] matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarPrinted : _root_.DeRhamPrint.DeRhamVpAbVarPrinted
  /-- Fontaine: B_dR^{G_K} = K (Asterisque 223 (1994) Exp. II; Brinon-Conrad CMI notes 4.3-4.4),
    read as dim_{Q_p} B_dR^{G_F} = [F:Q_p] (printed form, dimension; locator UNVERIFIED) -/
  bdRInvariantsPrinted : _root_.DeRhamPrint.BdRInvariantsPrinted
  /-- Fontaine, Invent. Math. 65 (1982), Theoreme principal: C_p (x) V_p(A) = (C_p(1) (x)_F t_A) +
    (C_p (x)_F t*_{A'}), G_F-equivariant; bases of the two finite-dimensional F-spaces chosen,
    both dimensions left unnamed (C_p(1)^a + C_p^b for some a, b); locator UNVERIFIED -/
  hodgeTateDecompExists : _root_.ZInQ.Contrib.HodgeTateFromPairing.HodgeTateDecompExists
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- y3-x6 (glue, open): sgr-direct's `HeckeSqrtBranchAny` (for a triple with R1fp, R1hecke, R2fp
    and a Galois `E/ℚ(X)` with the normalization chart, `E ∋ √(c(27X + 16))`, `c ∈ ℚ^×`), formerly
    derived from Elkies' model of `X₆`; on the `Y₃` route it is the quadratic subcover of `Y₃ →
    P¹_j` ramified over `−16/27` and `∞` (the branch indices `4, 6, 2` at L421-422;
    docs/research/y3-x6.md §4). The step from the branch data to a global square root is the
    on-the-spot argument of y3-x6 §4 (not in the manuscript, which gives only the local equation
    at L521-526). -/
  heckeSqrtBranchAny : _root_.SGRDirect.HeckeSqrtBranchAny
end HDec.HSyn.GR9
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:1030
--   (HDec.HSyn.GR9.OpenResearchLeaves35EBCFSFU_y3x6NOSDS)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.all false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
/-- `GR9.OpenResearchLeaves35EBCFSFU` without `gonzalezRotgerThm512X6` (fold-cm). -/
structure OpenResearchLeaves35EBCFSFU_y3x6NOSDS_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  hodgeTateDecompAbVar : _root_.ZInQ.Contrib.HodgeSplit.HodgeTateDecompAbVar
  r11r12 : PkgI4.PanBerger
  eigenformHTNew : _root_.ZInQ.Contrib.HodgeSplit.EigenformHTNew
  /-- height-split, H-17: Bost's lower bound `h_D(A) ≥ −(g/2) log 2π` (Sém. Bourbaki 795),
    replaces `r21`. -/
  bostLowerBound : _root_.ZInQ.HeightSplit.GRBostBound
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- height-split, H-15: Gaudron–Rémond 2014 Thm 1.4 over the published stable height, replaces
    `r19`. -/
  gaudronRemondThm14 : _root_.ZInQ.HeightSplit.GaudronRemondThm14
  /-- fold34-eichler (eichler-bound): the upper bound `card CM(R) ≤ 2^{b(R)} h(R)`
    (`GR56.R5fpCountLe`), the only
  half of González–Rotger's count that the chain reads (`FS5NoCM.nocm_on_witness_le`); replaces
  this generation's
  count field of the same name. -/
  gonzalezRotgerProp56X6 : _root_.GR56.R5fpCountLe
  /-- gt-unip, printed form, strictly henselian base: SGA 7 I Exp. IX Prop. 3.5, direction
    semistable => (sigma-1)^2 = 0 on T_l = lim A(K^s)[l^n] for sigma in inertia, one sigma at a
    time (the print gives (sigma-1)(tau-1) = 0 and the converse); number UNVERIFIED. Semistability
    read on the geometric special fibre; reading risk: if the print reads it over k(s), this form
    exceeds the print by UnipotentForward.SemiAbelianDescendsSepClosed for imperfect residue
    fields only (the reading-robust variant is UnipotentForward.semistableUnipotent_of_forward).
    Replaces r6u; StrictHenselizationInside and the K^s axis are proved. -/
  r6u : _root_.HDec.D2A6.R6U
  /-- gt-rayclass (shimura-cft, rayclass-cft), composite of printed theorems: Shimura's Main
    Theorem I for the level-3 group K3 of B = (2,-3|Q) in Deligne's adelic form on the fine moduli
    scheme Y3 of QM abelian surfaces (R1fpPropsAb): the uniformization B^x_+ \ (H x (B (x) A_f)^x)
    / K3 = Y3(C), holomorphy in tau, the moduli clause at every u in O-hat^x (the object at
    Psi(tau,u) is C^2/iota(O)(tau,1)^T) and Shimura's reciprocity law at CM points. Replaces
    rayClassCMAb and shimuraFamilyAb. -/
  shimuraMainThmIDeligneY3AbU : _root_.RayClassCFT.ShimuraMainThmIDeligneY3AbU
  /-- r16-split: R16_EichlerShimuraJ1' with its rank-two clause deleted (a consequence of r16;
    R16Split.coreY_of_r16). For a newform f in S_2(Gamma_1(N)) with nebentypus chi and J = J_1(N):
    [K_f:Q] < infinity, and one Q-quotient pi : J ->> A with theta : K_f -> End^0(A), dim A =
    [K_f:Q], and arithmetic Frobenius at p not dividing N*l acting on every iota-component of
    V_l(A) with trace iota(a_p) and determinant iota(chi(p)) p. The rank-two clause is proved from
    dim A = [K_f:Q], mumfordTorsionAlgClosed and charPolyIndepOfEllAlgClosed (Mumford 19 Thm 4):
    R16Split.r16_of_printed. Still a composite of two printed theorems about Shimura's A_f, which
    has no Lean definition (no Hecke correspondences on X_1(N), no S_2 <-> H^0(X_1(N), Omega^1)
    comparison). -/
  r16CoreY : _root_.R16Split.R16CoreY
  /-- ss-faltings: Faltings 1983, invariance of the height of a semistable Néron model under
    finite extension (`ZInQ.SSFaltings.FaltingsSemistableHeightBC`); replaces the SGA 7 IX Cor.
    3.3 fields. -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- dict-models, printed form under either reading of 'semistable': Raynaud's criterion, SGA 7 I
    Exp. IX Prop. 4.7 (number UNVERIFIED) over a strictly henselian DVR, with the conclusion the
    disjunction of semistability over k(s) (general torus) and on the geometric special fibre.
    With geomConnOfRationalPoint (the k(s) -> kbar ascent is proved) replaces raynaudSemistableSH.
    -/
  raynaudSemistableSHOr : _root_.DictModels.RaynaudOr.RaynaudSemistableSHOr
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- ds965-reroute: R14 without its determinant, from the live rows `modularHTCoeff` (weight `k ≥
    2`) and `dsThm966Printed` (weight `1`) (`DS965Reroute.eigenformRepExistsG9_of_modularHT`);
    replaces the Diamond–Shurman 9.6.5 field. -/
  repExists : _root_.ZInQ.Contrib.G9.PkgI4.EigenformRepExists
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), p. 514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1 that
    is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- Carayol 1986, Theoreme (A), at F = Q, weight 2, packaged printed form over K_{f,lambda}
    (r17-print): for a printed newform f (Tau Ceti Newform N 2) with number field K_f and a place
    lambda | l of K_f, there is a continuous, absolutely irreducible (Burnside form) rho : G_Q ->
    GL_2(K_{f,lambda}) (Mathlib adicCompletion), unramified at p not dividing N l with
    arithmetic-Frobenius trace a_p(f), whose Serre-Tate conductor exponent at every prime p != l
    is v_p(N). The passage to r17 (IsNewform = printed newform, extension of scalars to Qbar_l,
    absolute irreducibility gives semisimplicity, conductor invariance under scalar extension and
    isomorphism, Brauer-Nesbitt with Chebotarev) is proved in Lean. Replaces r17. -/
  carayolThmA : _root_.CarayolPrinted.CarayolThmA
  /-- Fontaine: the Tate module V_p(A) of an abelian variety over a finite extension of Q_p is de
    Rham, D_dR(V) = (B_dR (x) V)^{G_F} (printed form; Berger 2004 I.3 records it, wording read by
    h-leaves; Fontaine Ann. of Math. 115 (1982) / LNM 1016 (1983) numbers UNVERIFIED); Berger's
    B_dR = B_dR^+[1/t] matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarPrinted : _root_.DeRhamPrint.DeRhamVpAbVarPrinted
  /-- Fontaine: B_dR^{G_K} = K (Asterisque 223 (1994) Exp. II; Brinon-Conrad CMI notes 4.3-4.4),
    read as dim_{Q_p} B_dR^{G_F} = [F:Q_p] (printed form, dimension; locator UNVERIFIED) -/
  bdRInvariantsPrinted : _root_.DeRhamPrint.BdRInvariantsPrinted
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- y3-x6 (glue, open): sgr-direct's `HeckeSqrtBranchAny` (for a triple with R1fp, R1hecke, R2fp
    and a Galois `E/ℚ(X)` with the normalization chart, `E ∋ √(c(27X + 16))`, `c ∈ ℚ^×`), formerly
    derived from Elkies' model of `X₆`; on the `Y₃` route it is the quadratic subcover of `Y₃ →
    P¹_j` ramified over `−16/27` and `∞` (the branch indices `4, 6, 2` at L421-422;
    docs/research/y3-x6.md §4). The step from the branch data to a global square root is the
    on-the-spot argument of y3-x6 §4 (not in the manuscript, which gives only the local equation
    at L521-526). -/
  heckeSqrtBranchAny : _root_.SGRDirect.HeckeSqrtBranchAny
end HDec.HSyn.GR9
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:1150
--   (HDec.HSyn.openResearchLeaves59_y3x6_of_60_y3x6_nos_ds)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn
/-- `openResearchLeaves59_of_OpenResearchLeaves60` without the Gonzalez-Rotger and X6 fields
  (fold-cm). -/
theorem openResearchLeaves59_y3x6_of_60_y3x6_nos_ds_vk (n : OpenResearchLeaves60_y3x6NOSDS_vk) :
    OpenResearchLeaves59_y3x6NOSDS_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  heckeJ1DS := _root_.R16Thm1.heckeJ1DS_of_bSh n.bShStandardModel
  afShimura := _root_.AfTateLam.afShimura_proof
  afCharpolyDS965 := n.afCharpolyDS965
  deRhamVpAbVarDirect := n.deRhamVpAbVarDirect
  hodgeTateDecompOr := n.hodgeTateDecompOr
  modularHTCoeff := n.modularHTCoeff
  faltingsSemistableHeightBC := n.faltingsSemistableHeightBC
  elliotWildInertiaTrivial := n.elliotWildInertiaTrivial
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  y3ToP1j := n.y3ToP1j
  heckeSqrtBranchAny := n.heckeSqrtBranchAny
end HDec.HSyn
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:1188
--   (HDec.HSyn.openResearchLeaves54SFU_y3x6_of_59_y3x6_nos_ds)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn
/-- `openResearchLeaves54SFU_of_OpenResearchLeaves59` without the Gonzalez-Rotger and X6 fields
  (fold-cm). -/
theorem openResearchLeaves54SFU_y3x6_of_59_y3x6_nos_ds_vk (n : OpenResearchLeaves59_y3x6NOSDS_vk) :
    OpenResearchLeaves54SFU_y3x6NOSDS_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  raynaudSemistableSHOr := _root_.SZRaynaud.raynaudSemistableSHOr_of_sz35 n.silverbergZarhinThm35
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  carayolThmAIrr := _root_.CarayolRefold.carayolThmAIrr_of_frob n.carayolThmAFrob
  panPrintedF := n.panPrintedF
  heckeJ1DS := n.heckeJ1DS
  afShimura := n.afShimura
  afCharpolyDS965 := n.afCharpolyDS965
  y3FineModuliAbP := _root_.Y3RouteA.y3FineModuliAbP_of_z30 n.y3FullThreeRepZ30
  deRhamVpAbVarDirect := n.deRhamVpAbVarDirect
  hodgeTateDecompOr := n.hodgeTateDecompOr
  modularHTCoeff := n.modularHTCoeff
  faltingsSemistableHeightBC := n.faltingsSemistableHeightBC
  r6u := ⟨_root_.SZRaynaud.raynaudWildNF_of_leaves n.silverbergZarhinThm35
      n.elliotWildInertiaTrivial
      (_root_.GapNeron.neronSchemeModelExistsNF
        (_root_.ZInQ.Contrib.GroupLawNeron.neronSchemeExtensionExists_of_dedekind
            n.neronSchemeExtensionDedekind)),
    n.y3FullThreeRepZ30⟩
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  y3ToP1j := n.y3ToP1j
  heckeSqrtBranchAny := n.heckeSqrtBranchAny
end HDec.HSyn
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:1239
--   (HDec.HSyn.GR9.openResearchLeaves36EBCFSFU_y3x6_of_54SFU_y3x6_nos_ds)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.all false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
/-- `GR9.openResearchLeaves36EBCF_of_OpenResearchLeaves53_sf_u` without the Gonzalez-Rotger and X6
  fields (fold-cm). -/
theorem openResearchLeaves36EBCFSFU_y3x6_of_54SFU_y3x6_nos_ds_vk (n :
    _root_.HDec.HSyn.OpenResearchLeaves54SFU_y3x6NOSDS_vk) (t : OpenTextbookLeaves18) :
    OpenResearchLeaves36EBCFSFU_y3x6NOSDS_vk where
  r9a := n.r9a
  r9b := n.r9b
  r11r12 := (_root_.HDec.PkgI4.PanDict.panBerger_of_F_mht n.panPrintedF n.bergerSurveyF
      n.modularHTCoeff n.dsThm966Printed)
  eigenformHTNew := (_root_.EigenformHTPrinted.eigenformHTNew_of_printed
      (_root_.HTNewAssembly.modularHTPrinted_of_coeff n.modularHTCoeff)
      (_root_.eigenformCoeffFieldFinite_proof))
  bostLowerBound := (_root_.ZInQ.BostGR9.grBostBound_of_sec9Printed
      (_root_.ZInQ.BostGR9.sec9Printed_of_an (_root_.ZInQ.BostGR9.gaudronRemondSec9LowerAn_of_ss
      n.gaudronRemondSec9LowerAnSS)
      _root_.ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof)
      _root_.uniformizationLeafAll_proof (openTextbookLeaves16_of_OpenTextbookLeaves17
      (openTextbookLeaves17_of_OpenTextbookLeaves18 t)).mumfordTorsionAlgClosed
      _root_.ZInQ.ChevFree.semiAbelianDescendsPerfect_proof)
  vonKanelLemma41Print := n.vonKanelLemma41Print
  pazukiCor13Upper := n.pazukiCor13Upper
  gaudronRemondThm14 := _root_.ZInQ.ChevFree.gaudronRemondThm14_of_printed_free
      (_root_.ZInQ.R3Residual.gaudronRemondThm14Printed_of_an
      (_root_.ZInQ.SemistabAssembly.gaudronRemondThm14An_of_ss n.gaudronRemondThm14AnSS)
      _root_.ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof)
      _root_.uniformizationLeafAll_proof (openTextbookLeaves16_of_OpenTextbookLeaves17
      (openTextbookLeaves17_of_OpenTextbookLeaves18 t)).mumfordTorsionAlgClosed
  gonzalezRotgerProp56X6 := (_root_.EichlerBound.r5fpCountLe_of_two
      (openTextbookLeaves16_of_OpenTextbookLeaves17 (openTextbookLeaves17_of_OpenTextbookLeaves18
      t)).gagaMorphism (openTextbookLeaves16_of_OpenTextbookLeaves17
      (openTextbookLeaves17_of_OpenTextbookLeaves18 t)).mumfordTorsionAlgClosed)
  r6u := n.r6u
  shimuraMainThmIDeligneY3AbU := (_root_.Y3Fix.shimuraMainThmIDeligneY3AbU_of_print
      _root_.ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof n.y3FineModuliAbP
      (_root_.Y3Hodge.deligneH_of_print n.deligneCanonicalModelY3EveryPrint))
  r16CoreY := (_root_.AfTateLam.r16CoreY_of_ds965_x0 n.heckeJ1DS n.afShimura n.afCharpolyDS965
      _root_.ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof)
  faltingsSemistableHeightBC := n.faltingsSemistableHeightBC
  raynaudSemistableSHOr := n.raynaudSemistableSHOr
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  repExists := _root_.DS965Reroute.eigenformRepExistsG9_of_modularHT n.modularHTCoeff
      n.dsThm966Printed
  dsThm966Printed := n.dsThm966Printed
  carayolThmA := (_root_.CarayolPrinted.carayolThmA_of_irr n.carayolThmAIrr)
  deRhamVpAbVarPrinted := (_root_.DeRhamPrint.Direct.deRhamVpAbVarPrinted_of_direct
      n.deRhamVpAbVarDirect)
  bdRInvariantsPrinted := _root_.BdRInv.bdRInvariantsPrinted_proof
  hodgeTateDecompExists := (_root_.ZInQ.Contrib.HodgeTateOr.hodgeTateDecompExists_of_or
      n.hodgeTateDecompOr)
  y3ToP1j := n.y3ToP1j
  heckeSqrtBranchAny := n.heckeSqrtBranchAny
end HDec.HSyn.GR9
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:1313
--   (HDec.HSyn.GR9.openResearchLeaves35EBCFSFU_y3x6_of_36_y3x6_nos_ds)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- fold-c8's `openResearchLeaves35_of_OpenResearchLeaves36_eb_k954_cf_sf_u_hm` without the
  Gonzalez-Rotger and X6 fields (fold-cm). -/
theorem openResearchLeaves35EBCFSFU_y3x6_of_36_y3x6_nos_ds_vk (n :
    OpenResearchLeaves36EBCFSFU_y3x6NOSDS_vk)
    (hHT : _root_.ZInQ.Contrib.HodgeSplit.HodgeTateDecompAbVar) :
        OpenResearchLeaves35EBCFSFU_y3x6NOSDS_vk where
  r9a := n.r9a
  r9b := n.r9b
  hodgeTateDecompAbVar := hHT
  r11r12 := n.r11r12
  eigenformHTNew := n.eigenformHTNew
  bostLowerBound := n.bostLowerBound
  vonKanelLemma41Print := n.vonKanelLemma41Print
  pazukiCor13Upper := n.pazukiCor13Upper
  gaudronRemondThm14 := n.gaudronRemondThm14
  gonzalezRotgerProp56X6 := n.gonzalezRotgerProp56X6
  r6u := n.r6u
  shimuraMainThmIDeligneY3AbU := n.shimuraMainThmIDeligneY3AbU
  r16CoreY := n.r16CoreY
  faltingsSemistableHeightBC := n.faltingsSemistableHeightBC
  raynaudSemistableSHOr := n.raynaudSemistableSHOr
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  repExists := n.repExists
  dsThm966Printed := n.dsThm966Printed
  carayolThmA := n.carayolThmA
  deRhamVpAbVarPrinted := n.deRhamVpAbVarPrinted
  bdRInvariantsPrinted := n.bdRInvariantsPrinted
  y3ToP1j := n.y3ToP1j
  heckeSqrtBranchAny := n.heckeSqrtBranchAny
end HDec.HSyn.GR9
end
end
end

-- copied from ZInQKernel/Contrib/OneProof/DS965Reroute/Chain3.lean:1361
--   (HDec.HSyn.GR9.openResearchLeaves34_y3c_of_35EBCFSFU_y3x6_nos_ds)
section
set_option linter.style.haveILetI false
noncomputable section
section
namespace HDec.HSyn.GR9
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.all false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
/-- The weak-row conversion (`OneProof/H/CMR5*.lean`, patched: `gonzalezRotgerX6Ab` from
  `x6CoarseModuli`) on the `_y3x6` bundle (fold-cm). -/
theorem _root_.HDec.HSyn.GR9.openResearchLeaves34_y3c_of_35EBCFSFU_y3x6_nos_ds_vk (n :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves35EBCFSFU_y3x6NOSDS_vk) (t : OpenTextbookLeaves16) :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves34EBCFSFU_y3cNOSDS_vk where
  r9a := n.r9a
  r9b := n.r9b
  hodgeTateDecompAbVar := n.hodgeTateDecompAbVar
  r11r12 := n.r11r12
  eigenformHTNew := n.eigenformHTNew
  bostLowerBound := n.bostLowerBound
  vonKanelLemma41Print := n.vonKanelLemma41Print
  pazukiCor13Upper := n.pazukiCor13Upper
  gaudronRemondThm14 := n.gaudronRemondThm14
  gonzalezRotgerProp56X6 := n.gonzalezRotgerProp56X6
  r6u := n.r6u
  shimuraMainThmIDeligneY3AbU := n.shimuraMainThmIDeligneY3AbU
  r16CoreY := n.r16CoreY
  faltingsSemistableHeightBC := n.faltingsSemistableHeightBC
  raynaudSemistableSHOr := n.raynaudSemistableSHOr
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  repExists := n.repExists
  dsThm966Printed := n.dsThm966Printed
  carayolThmA := n.carayolThmA
  deRhamVpAbVarPrinted := n.deRhamVpAbVarPrinted
  bdRInvariantsPrinted := n.bdRInvariantsPrinted
  y3row := n.y3ToP1j
  heckeSqrtY3 := n.heckeSqrtBranchAny
end HDec.HSyn.GR9
end
end
end

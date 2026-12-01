import ZInQKernel.Contrib.OneProof.VonKanelReroute.Chain5
import ZInQKernel.Contrib.OneProof.CMjReroute.Chain2

/-! # The live chain with von Känel's Lemma 4.1 (part 6 of 9)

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

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:24
--   (HDec.HSyn.OpenResearchLeaves67DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves66DSCMJ` without `faltingsSemistableHeightBC`, with the leaves
  `faltingsLemma1DVRPrint` (faltings-fold). -/
structure OpenResearchLeaves67DSCMJ_vk : Prop where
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
  /-- cm-branch (leaf, printed form, pending review): Fowler, Math. Proc. Cambridge Philos. Soc.
    180 (2026), Prop. 2.7 (L588-590). -/
  fowlerProp27 : _root_.HDec.CMBranch.FowlerProp27
  /-- cm-branch (leaf, ELLIOT-literature, pending review): CM elliptic curves have potentially
    good reduction (L596-597). -/
  cmPotentialGood : _root_.HDec.CMBranch.CMPotentialGood
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- Faltings 1983, p. 350, Lemma 1 (page read by the reading desk): a generic-fibre homomorphism
    of semiabelian schemes with abelian generic fibres extends uniquely as a morphism. S = Spec O
    is normal and U is its dense generic open. The model hypotheses give extensions by actual
    torus group schemes on both residue-field fibres, by
    isSemiabelianModelO_imp_faltingsDefScheme. The specialization is
    faltingsLemma1DVRPrint_of_printed; faltingsLemma1DVR_iff_print proves equivalence to the
    homomorphism form. -/
  faltingsLemma1DVRPrint : _root_.ZInQ.FaltingsRestate.FaltingsLemma1DVRPrint
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:230
--   (HDec.HSyn.openResearchLeaves66_of_OpenResearchLeaves67_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves66DSCMJ` from `OpenResearchLeaves67DSCMJ`: `faltingsSemistableHeightBC` by
  the
  contributions. -/
theorem openResearchLeaves66_of_OpenResearchLeaves67_ds_cmj_vk (n : OpenResearchLeaves67DSCMJ_vk) :
    OpenResearchLeaves66DSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  faltingsSemistableHeightBC :=
      _root_.ZInQ.FaltingsRestate.faltingsSemistableHeightBC_of_faltingsLemma1Print
      n.faltingsLemma1DVRPrint n.silverbergZarhinThm35 n.neronSchemeExtensionDedekind
  elliotWildInertiaTrivial := n.elliotWildInertiaTrivial
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  bShStandardModel := n.bShStandardModel
  fowlerProp27 := n.fowlerProp27
  cmPotentialGood := n.cmPotentialGood
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:272
--   (HDec.HSyn.OpenResearchLeaves68DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves67DSCMJ` without `fowlerProp27`, with the leaves
  `fowlerProp27PrintCanonical`
  (fowler-fold). -/
structure OpenResearchLeaves68DSCMJ_vk : Prop where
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
  /-- cm-branch (leaf, ELLIOT-literature, pending review): CM elliptic curves have potentially
    good reduction (L596-597). -/
  cmPotentialGood : _root_.HDec.CMBranch.CMPotentialGood
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- Faltings 1983, p. 350, Lemma 1 (page read by the reading desk): a generic-fibre homomorphism
    of semiabelian schemes with abelian generic fibres extends uniquely as a morphism. S = Spec O
    is normal and U is its dense generic open. The model hypotheses give extensions by actual
    torus group schemes on both residue-field fibres, by
    isSemiabelianModelO_imp_faltingsDefScheme. The specialization is
    faltingsLemma1DVRPrint_of_printed; faltingsLemma1DVR_iff_print proves equivalence to the
    homomorphism form. -/
  faltingsLemma1DVRPrint : _root_.ZInQ.FaltingsRestate.FaltingsLemma1DVRPrint
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:480
--   (HDec.HSyn.openResearchLeaves67_of_OpenResearchLeaves68_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves67DSCMJ` from `OpenResearchLeaves68DSCMJ`: `fowlerProp27` by the
  contributions. -/
theorem openResearchLeaves67_of_OpenResearchLeaves68_ds_cmj_vk (n : OpenResearchLeaves68DSCMJ_vk) :
    OpenResearchLeaves67DSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  elliotWildInertiaTrivial := n.elliotWildInertiaTrivial
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  bShStandardModel := n.bShStandardModel
  fowlerProp27 := HDec.CMBranch.FowlerBridges.fowlerProp27_of_canonical n.fowlerProp27PrintCanonical
  cmPotentialGood := n.cmPotentialGood
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
  faltingsLemma1DVRPrint := n.faltingsLemma1DVRPrint
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:519
--   (HDec.HSyn.OpenResearchLeaves69DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves68DSCMJ` without `bShStandardModel` (bsh-fold). -/
structure OpenResearchLeaves69DSCMJ_vk : Prop where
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
  /-- cm-branch (leaf, ELLIOT-literature, pending review): CM elliptic curves have potentially
    good reduction (L596-597). -/
  cmPotentialGood : _root_.HDec.CMBranch.CMPotentialGood
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- Faltings 1983, p. 350, Lemma 1 (page read by the reading desk): a generic-fibre homomorphism
    of semiabelian schemes with abelian generic fibres extends uniquely as a morphism. S = Spec O
    is normal and U is its dense generic open. The model hypotheses give extensions by actual
    torus group schemes on both residue-field fibres, by
    isSemiabelianModelO_imp_faltingsDefScheme. The specialization is
    faltingsLemma1DVRPrint_of_printed; faltingsLemma1DVR_iff_print proves equivalence to the
    homomorphism form. -/
  faltingsLemma1DVRPrint : _root_.ZInQ.FaltingsRestate.FaltingsLemma1DVRPrint
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:713
--   (HDec.HSyn.openResearchLeaves68_of_OpenResearchLeaves69_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves68DSCMJ` from `OpenResearchLeaves69DSCMJ`: `bShStandardModel` by the
  contributions. -/
theorem openResearchLeaves68_of_OpenResearchLeaves69_ds_cmj_vk (n : OpenResearchLeaves69DSCMJ_vk) :
    OpenResearchLeaves68DSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  elliotWildInertiaTrivial := n.elliotWildInertiaTrivial
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  bShStandardModel := _root_.BShFamily.bShStandardModel_proof
  cmPotentialGood := n.cmPotentialGood
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
  faltingsLemma1DVRPrint := n.faltingsLemma1DVRPrint
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:752
--   (HDec.HSyn.OpenResearchLeaves70DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves69DSCMJ` without `cmPotentialGood` (cm-serre-tate). -/
structure OpenResearchLeaves70DSCMJ_vk : Prop where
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
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- Faltings 1983, p. 350, Lemma 1 (page read by the reading desk): a generic-fibre homomorphism
    of semiabelian schemes with abelian generic fibres extends uniquely as a morphism. S = Spec O
    is normal and U is its dense generic open. The model hypotheses give extensions by actual
    torus group schemes on both residue-field fibres, by
    isSemiabelianModelO_imp_faltingsDefScheme. The specialization is
    faltingsLemma1DVRPrint_of_printed; faltingsLemma1DVR_iff_print proves equivalence to the
    homomorphism form. -/
  faltingsLemma1DVRPrint : _root_.ZInQ.FaltingsRestate.FaltingsLemma1DVRPrint
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:943
--   (HDec.HSyn.openResearchLeaves69_of_OpenResearchLeaves70_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves69DSCMJ` from `OpenResearchLeaves70DSCMJ`: `cmPotentialGood` by the
  contributions. -/
theorem openResearchLeaves69_of_OpenResearchLeaves70_ds_cmj_vk (n : OpenResearchLeaves70DSCMJ_vk) :
    OpenResearchLeaves69DSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  elliotWildInertiaTrivial := n.elliotWildInertiaTrivial
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmPotentialGood := _root_.HDec.CMSerreTate.cmPotentialGood_of_neronSchemeExtensionDedekind
      n.neronSchemeExtensionDedekind
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
  faltingsLemma1DVRPrint := n.faltingsLemma1DVRPrint
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:982
--   (HDec.HSyn.OpenResearchLeaves71DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves70DSCMJ` without `elliotWildInertiaTrivial`, with the leaves
  `silverbergZarhinThm33` (elliot-wild). -/
structure OpenResearchLeaves71DSCMJ_vk : Prop where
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
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- Faltings 1983, p. 350, Lemma 1 (page read by the reading desk): a generic-fibre homomorphism
    of semiabelian schemes with abelian generic fibres extends uniquely as a morphism. S = Spec O
    is normal and U is its dense generic open. The model hypotheses give extensions by actual
    torus group schemes on both residue-field fibres, by
    isSemiabelianModelO_imp_faltingsDefScheme. The specialization is
    faltingsLemma1DVRPrint_of_printed; faltingsLemma1DVR_iff_print proves equivalence to the
    homomorphism form. -/
  faltingsLemma1DVRPrint : _root_.ZInQ.FaltingsRestate.FaltingsLemma1DVRPrint
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Silverberg–Zarhin, Theorem 3.3, p. 405 (AI page read 11-17; provenance (b)). Both directions
    at the separable closure: semistability at a finite subextension (possibly the base) implies
    the criterion relating semistability at the base to triviality of inertia on the rational Tate
    module modulo its inertia invariants. Replaces the uncited L817–818 sentence through
    elliot_of_sz33 and the proved wild period. -/
  silverbergZarhinThm33 : _root_.SZRaynaud.SilverbergZarhinThm33
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:1172
--   (HDec.HSyn.openResearchLeaves70_of_OpenResearchLeaves71_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves70DSCMJ` from `OpenResearchLeaves71DSCMJ`: `elliotWildInertiaTrivial` by the
  contributions. -/
theorem openResearchLeaves70_of_OpenResearchLeaves71_ds_cmj_vk (n : OpenResearchLeaves71DSCMJ_vk) :
    OpenResearchLeaves70DSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  elliotWildInertiaTrivial := _root_.SZRaynaud.elliot_of_sz33 n.silverbergZarhinThm33
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
  faltingsLemma1DVRPrint := n.faltingsLemma1DVRPrint
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:1209
--   (HDec.HSyn.OpenResearchLeaves72DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves71DSCMJ` without `cmjDegree`, with the leaves
  `cmjDegreePrint` (Fowler
  singular modulus degree (CM degree row closed)). -/
structure OpenResearchLeaves72DSCMJ_vk : Prop where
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
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- Faltings 1983, p. 350, Lemma 1 (page read by the reading desk): a generic-fibre homomorphism
    of semiabelian schemes with abelian generic fibres extends uniquely as a morphism. S = Spec O
    is normal and U is its dense generic open. The model hypotheses give extensions by actual
    torus group schemes on both residue-field fibres, by
    isSemiabelianModelO_imp_faltingsDefScheme. The specialization is
    faltingsLemma1DVRPrint_of_printed; faltingsLemma1DVR_iff_print proves equivalence to the
    homomorphism form. -/
  faltingsLemma1DVRPrint : _root_.ZInQ.FaltingsRestate.FaltingsLemma1DVRPrint
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Silverberg–Zarhin, Theorem 3.3, p. 405 (AI page read 11-17; provenance (b)). Both directions
    at the separable closure: semistability at a finite subextension (possibly the base) implies
    the criterion relating semistability at the base to triviality of inertia on the rational Tate
    module modulo its inertia invariants. Replaces the uncited L817–818 sentence through
    elliot_of_sz33 and the proved wild period. -/
  silverbergZarhinThm33 : _root_.SZRaynaud.SilverbergZarhinThm33
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:1400
--   (HDec.HSyn.openResearchLeaves71_of_OpenResearchLeaves72_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves71DSCMJ` from `OpenResearchLeaves72DSCMJ`: `cmjDegree` by the
  contributions. -/
theorem openResearchLeaves71_of_OpenResearchLeaves72_ds_cmj_vk (n : OpenResearchLeaves72DSCMJ_vk) :
    OpenResearchLeaves71DSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
  faltingsLemma1DVRPrint := n.faltingsLemma1DVRPrint
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm33 := n.silverbergZarhinThm33
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:1437
--   (HDec.HSyn.OpenResearchLeaves73DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves72DSCMJ` without `neronSchemeExtensionDedekind`,
  `faltingsLemma1DVRPrint`,
  `r9a`, `r9b`, `y3ToP1j` (outside-fold-1120). -/
structure OpenResearchLeaves73DSCMJ_vk : Prop where
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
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
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Silverberg–Zarhin, Theorem 3.3, p. 405 (AI page read 11-17; provenance (b)). Both directions
    at the separable closure: semistability at a finite subextension (possibly the base) implies
    the criterion relating semistability at the base to triviality of inertia on the rational Tate
    module modulo its inertia invariants. Replaces the uncited L817–818 sentence through
    elliot_of_sz33 and the proved wild period. -/
  silverbergZarhinThm33 : _root_.SZRaynaud.SilverbergZarhinThm33
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:1606
--   (HDec.HSyn.openResearchLeaves72_of_OpenResearchLeaves73_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves72DSCMJ` from `OpenResearchLeaves73DSCMJ`: `neronSchemeExtensionDedekind`,
  `faltingsLemma1DVRPrint`, `r9a`, `r9b`, `y3ToP1j` by the contributions. -/
theorem openResearchLeaves72_of_OpenResearchLeaves73_ds_cmj_vk (n : OpenResearchLeaves73DSCMJ_vk) :
    OpenResearchLeaves72DSCMJ_vk where
  r9a := _root_.ZInQ.Contrib.TateFiniteApproximation.faltingsSemisimple_of_existing_leaves
      n.gaudronRemondThm14AnSS _root_.NeronDVR.neronSchemeExtensionDedekind_proof
      n.silverbergZarhinThm35
  r9b := _root_.ZInQ.Contrib.TateFiniteApproximation.faltingsTate_of_existing_leaves
      n.gaudronRemondThm14AnSS _root_.NeronDVR.neronSchemeExtensionDedekind_proof
      n.silverbergZarhinThm35
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := _root_.NeronDVR.neronSchemeExtensionDedekind_proof
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  y3ToP1j := _root_.Y3P1j.y3ToP1j_of_printed_moduli n.y3FullThreeRepZ30
      n.deligneCanonicalModelY3EveryPrint
  faltingsLemma1DVRPrint := _root_.ZInQ.FaltingsRestate.faltingsLemma1DVRPrint_proof
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm33 := n.silverbergZarhinThm33
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:1648
--   (HDec.HSyn.OpenResearchLeaves74DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves73DSCMJ` without `silverbergZarhinThm33` (outside-fold-1121).
  -/
structure OpenResearchLeaves74DSCMJ_vk : Prop where
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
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
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain2.lean:1810
--   (HDec.HSyn.openResearchLeaves73_of_OpenResearchLeaves74_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves73DSCMJ` from `OpenResearchLeaves74DSCMJ`: `silverbergZarhinThm33` by the
  contributions. -/
theorem openResearchLeaves73_of_OpenResearchLeaves74_ds_cmj_vk (n : OpenResearchLeaves74DSCMJ_vk) :
    OpenResearchLeaves73DSCMJ_vk where
  pazukiCor13Upper := n.pazukiCor13Upper
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm33 := _root_.SZRaynaud.silverbergZarhinThm33_proof
end HSyn
end HDec
end

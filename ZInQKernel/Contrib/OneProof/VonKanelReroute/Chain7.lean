import ZInQKernel.Contrib.OneProof.VonKanelReroute.Chain6
import ZInQKernel.Contrib.OneProof.CMjReroute.Chain3

/-! # The live chain with von Känel's Lemma 4.1 (part 7 of 9)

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

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:24
--   (HDec.HSyn.OpenResearchLeaves75DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. The preceding research bundle with the prime-ideal form of Theorem 9.6.5. -/
structure OpenResearchLeaves75DSCMJ_vk : Prop where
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

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:185
--   (HDec.HSyn.openResearchLeaves74_of_OpenResearchLeaves75_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- Supply the old valuation-subring interface by the proved prime-ideal comparison. -/
theorem openResearchLeaves74_of_OpenResearchLeaves75_ds_cmj_vk (n : OpenResearchLeaves75DSCMJ_vk) :
    OpenResearchLeaves74DSCMJ_vk where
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
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:215
--   (HDec.HSyn.OpenResearchLeaves76DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves75DSCMJ` without `silverbergZarhinThm35`, with the leaves
  `silverbergZarhinThm34` (sz35-swap-1121). -/
structure OpenResearchLeaves76DSCMJ_vk : Prop where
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
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5, a seminar
    report: under Jack's 11-23 ruling (D2) it is a source only if it proves the statement, which
    is not checked; background reading only, not a source: Milne, Introduction to Shimura
    varieties (2005), sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B = (2,-3|Q) (locators
    unverified; composite (GLUE)), for every witness (Y, Phi) of the printed fine-moduli clause
    list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly the
    print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for every
    g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*, h_A) =
    (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab for
    the classical topology, O acting by functoriality, the complex structure of Lie A through a
    holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's reciprocity
    law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), over the printed semistability: the weaker form of Gaudron-Remond,
  Theoreme des periodes et degres minimaux d'isogenies, Comment. Math. Helv. 89 (2014), Cor. 8.4,
  p. 400 (GR1; attribution: Bost), h(A) >= -(g/2) log(2 pi), with the normalization
  h_F(A) = h(A) - (g/2) log pi on p. 352 (two-lens statement check 2026-11-24). Duke 163 p. 2098:
  citation only (Gaudron-Remond, Polarisations et isogenies, Duke Math. J. 163 (2014), section 9,
  proof of Lemme 9.1, citing GR1 Cor. 8.4; cited by the manuscript at diophantine_zq.tex L894-895,
  step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a number field, Faltings'
  original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS (semistable reduction as
  printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS (strictly stronger:
  -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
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
  /-- cm-branch (leaf, consequence form; GLUE: rating refuted 11-17, reported formula):
  Barquero-Sanchez et al., Res. Number Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Grothendieck's semistable reduction theorem as stated in Silverberg-Zarhin, Ann. Inst.
    Fourier 45 (1995), Theorem 3.4, pp. 405-406 (proof: SGA 7 I, Exp. IX, Th. 3.6, p. 351): for an
    abelian variety A over a field K with a discrete valuation ring O, one finite Galois extension
    E of K inside an algebraic closure such that A_E has semistable reduction
    (HasSemistableReductionSZ, which also asserts a Neron model) at every prolongation of O to E.
    Replaces silverbergZarhinThm35 (Raynaud's criterion), which
    SZRaynaud.silverbergZarhinThm35_of_sz34 proves from it with the proved Theorem 3.3. -/
  silverbergZarhinThm34 : _root_.SZRaynaud.SilverbergZarhinThm34
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:377
--   (HDec.HSyn.openResearchLeaves75_of_OpenResearchLeaves76_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves75DSCMJ` from `OpenResearchLeaves76DSCMJ`: `silverbergZarhinThm35` by the
  contributions. -/
theorem openResearchLeaves75_of_OpenResearchLeaves76_ds_cmj_vk (n : OpenResearchLeaves76DSCMJ_vk) :
    OpenResearchLeaves75DSCMJ_vk where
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
  silverbergZarhinThm35 := _root_.SZRaynaud.silverbergZarhinThm35_of_sz34 n.silverbergZarhinThm34
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:408
--   (HDec.HSyn.OpenResearchLeaves77DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves76DSCMJ` without `panPrintedF`, with the leaf `panThm104F`
  (pb-refereed-fold;
  `bergerSurveyF` keeps its dimension form, berger-restore). -/
structure OpenResearchLeaves77DSCMJ_vk : Prop where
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
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5, a seminar
    report: under Jack's 11-23 ruling (D2) it is a source only if it proves the statement, which
    is not checked; background reading only, not a source: Milne, Introduction to Shimura
    varieties (2005), sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B = (2,-3|Q) (locators
    unverified; composite (GLUE)), for every witness (Y, Phi) of the printed fine-moduli clause
    list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly the
    print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for every
    g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*, h_A) =
    (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab for
    the classical topology, O acting by functoriality, the complex structure of Lie A through a
    holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's reciprocity
    law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), over the printed semistability: the weaker form of Gaudron-Remond,
  Theoreme des periodes et degres minimaux d'isogenies, Comment. Math. Helv. 89 (2014), Cor. 8.4,
  p. 400 (GR1; attribution: Bost), h(A) >= -(g/2) log(2 pi), with the normalization
  h_F(A) = h(A) - (g/2) log pi on p. 352 (two-lens statement check 2026-11-24). Duke 163 p. 2098:
  citation only (Gaudron-Remond, Polarisations et isogenies, Duke Math. J. 163 (2014), section 9,
  proof of Lemme 9.1, citing GR1 Cor. 8.4; cited by the manuscript at diophantine_zq.tex L894-895,
  step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a number field, Faltings'
  original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS (semistable reduction as
  printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS (strictly stronger:
  -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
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
  /-- cm-branch (leaf, consequence form; GLUE: rating refuted 11-17, reported formula):
  Barquero-Sanchez et al., Res. Number Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Grothendieck's semistable reduction theorem as stated in Silverberg-Zarhin, Ann. Inst.
    Fourier 45 (1995), Theorem 3.4, pp. 405-406 (proof: SGA 7 I, Exp. IX, Th. 3.6, p. 351): for an
    abelian variety A over a field K with a discrete valuation ring O, one finite Galois extension
    E of K inside an algebraic closure such that A_E has semistable reduction
    (HasSemistableReductionSZ, which also asserts a Neron model) at every prolongation of O to E.
    Replaces silverbergZarhinThm35 (Raynaud's criterion), which
    SZRaynaud.silverbergZarhinThm35_of_sz34 proves from it with the proved Theorem 3.3. -/
  silverbergZarhinThm34 : _root_.SZRaynaud.SilverbergZarhinThm34
  /-- Berger's p-adic monodromy theorem, Invent. Math. 148 (2002), 219-284, as cited by the
    manuscript
    (bibitem berger2002; Théorème 0.7 = Corollaire 5.22 in the author copy, Théorème 0.6 = Théorème
    5.19 of arXiv:math/0102179v3; journal locator UNVERIFIED): every de Rham representation of
    G_{Q_p} is potentially semistable, here in Fontaine's dimension form over BstFOf (Astérisque 223
    (1994), Exp. III, 1.8.5 and 5.6.1; Exp. II, 4.2.4-4.2.5). Colmez, Astérisque 319 (2008),
    Théorème 0.1, prints the basis form, which implies this field
    (PanBergerRefereed.bergerSurveyF_of_colmez); the converse needs the G_K-regularity of B_st,
    which is not proved, so ColmezThm01 is not a replacement at the same count. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 with Conjecture 1.0.1 (arXiv:1901.07166v2
    pp. 5 and 2), p >= 5, with potential semistability in Fontaine's sense (Astérisque 223 (1994),
    Exp. III, 5.6.1, in the equivalent form of 1.8.5). Same statement as the replaced panPrintedF;
    only the source of the definitions changes from Brinon-Conrad's notes to Fontaine's exposés;
    panPrintedF_of_thm104F. -/
  panThm104F : _root_.HDec.PkgI4.PanBergerRefereed.PanThm104F
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:570
--   (HDec.HSyn.openResearchLeaves76_of_OpenResearchLeaves77_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves76DSCMJ` from `OpenResearchLeaves77DSCMJ`: `panPrintedF` by the
  contribution. -/
theorem openResearchLeaves76_of_OpenResearchLeaves77_ds_cmj_vk (n : OpenResearchLeaves77DSCMJ_vk) :
    OpenResearchLeaves76DSCMJ_vk where
  pazukiCor13Upper := n.pazukiCor13Upper
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := _root_.HDec.PkgI4.PanBergerRefereed.panPrintedF_of_thm104F n.panThm104F
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm34 := n.silverbergZarhinThm34
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:601
--   (HDec.HSyn.OpenResearchLeaves78CMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves77` without `dsThm965AtPrimes` (ds965-reroute-fold) and
  `shimuraThm1Af` (m1-afshimura),
with `bergerSurveyF` in place of `colmezThm01` (berger-restore). -/
structure OpenResearchLeaves78CMJ_vk : Prop where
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
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5, a seminar
    report: under Jack's 11-23 ruling (D2) it is a source only if it proves the statement, which
    is not checked; background reading only, not a source: Milne, Introduction to Shimura
    varieties (2005), sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B = (2,-3|Q) (locators
    unverified; composite (GLUE)), for every witness (Y, Phi) of the printed fine-moduli clause
    list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly the
    print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for every
    g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*, h_A) =
    (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab for
    the classical topology, O acting by functoriality, the complex structure of Lie A through a
    holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's reciprocity
    law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), over the printed semistability: the weaker form of Gaudron-Remond,
  Theoreme des periodes et degres minimaux d'isogenies, Comment. Math. Helv. 89 (2014), Cor. 8.4,
  p. 400 (GR1; attribution: Bost), h(A) >= -(g/2) log(2 pi), with the normalization
  h_F(A) = h(A) - (g/2) log pi on p. 352 (two-lens statement check 2026-11-24). Duke 163 p. 2098:
  citation only (Gaudron-Remond, Polarisations et isogenies, Duke Math. J. 163 (2014), section 9,
  proof of Lemme 9.1, citing GR1 Cor. 8.4; cited by the manuscript at diophantine_zq.tex L894-895,
  step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a number field, Faltings'
  original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS (semistable reduction as
  printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS (strictly stronger:
  -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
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
  /-- cm-branch (leaf, consequence form; GLUE: rating refuted 11-17, reported formula):
  Barquero-Sanchez et al., Res. Number Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Grothendieck's semistable reduction theorem as stated in Silverberg-Zarhin, Ann. Inst.
    Fourier 45 (1995), Theorem 3.4, pp. 405-406 (proof: SGA 7 I, Exp. IX, Th. 3.6, p. 351): for an
    abelian variety A over a field K with a discrete valuation ring O, one finite Galois extension
    E of K inside an algebraic closure such that A_E has semistable reduction
    (HasSemistableReductionSZ, which also asserts a Neron model) at every prolongation of O to E.
    Replaces silverbergZarhinThm35 (Raynaud's criterion), which
    SZRaynaud.silverbergZarhinThm35_of_sz34 proves from it with the proved Theorem 3.3. -/
  silverbergZarhinThm34 : _root_.SZRaynaud.SilverbergZarhinThm34
  /-- Berger's p-adic monodromy theorem, Invent. Math. 148 (2002), 219-284, as cited by the
    manuscript (bibitem berger2002; Théorème 0.7 = Corollaire 5.22 in the author copy, Théorème
    0.6 = Théorème 5.19 of arXiv:math/0102179v3; journal locator UNVERIFIED): every de Rham
    representation of G_{Q_p} is potentially semistable, here in Fontaine's dimension form over
    BstFOf (Astérisque 223 (1994), Exp. III, 1.8.5 and 5.6.1; Exp. II, 4.2.4-4.2.5). Colmez,
    Astérisque 319 (2008), Théorème 0.1, prints the basis form, which implies this field
    (PanBergerRefereed.bergerSurveyF_of_colmez); the converse needs the G_K-regularity of B_st,
    which is not proved, so ColmezThm01 is not a replacement at the same count. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Pan, The Fontaine-Mazur conjecture in the residually reducible case, Theorem 1.0.4 with
    Conjecture 1.0.1, read in arXiv:1901.07166v2 (pp. 5 and 2), the version the manuscript cites;
    published in J. Amer. Math. Soc. 35 (2022), whose numbering is unchecked. Here p >= 5, with
    potential semistability in Fontaine's sense (Astérisque 223 (1994), Exp. III, 5.6.1, in the
    equivalent form of 1.8.5). Same statement as the replaced panPrintedF, token for token; only
    the source of the definitions changes from Brinon-Conrad's notes to Fontaine's exposés;
    panPrintedF_of_thm104F. -/
  panThm104F : _root_.HDec.PkgI4.PanBergerRefereed.PanThm104F
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:764
--   (HDec.HSyn.openResearchLeaves77DS_of_OpenResearchLeaves78_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves77DSCMJ` (the bundle of the copy chain of #197) from
  `OpenResearchLeaves78CMJ`, field by field. -/
theorem openResearchLeaves77DS_of_OpenResearchLeaves78_cmj_vk (n : OpenResearchLeaves78CMJ_vk) :
    OpenResearchLeaves77DSCMJ_vk where
  pazukiCor13Upper := n.pazukiCor13Upper
  dsThm966Printed := n.dsThm966Printed
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm34 := n.silverbergZarhinThm34
  bergerSurveyF := n.bergerSurveyF
  panThm104F := n.panThm104F
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:796
--   (HDec.HSyn.openResearchLeaves60_y3x6_of_OpenResearchLeaves63_nos_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves60_y3x6NOSDS` from the new generation (fold-c8's conversion without the
  Gonzalez-Rotger field). -/
theorem openResearchLeaves60_y3x6_of_OpenResearchLeaves63_nos_ds_vp_cmj_vk (n :
    OpenResearchLeaves63NOSDSCMJ_vk)
    (l : OpenAddedLeaves28VP) : OpenResearchLeaves60_y3x6NOSDS_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  deRhamVpAbVarDirect := n.deRhamVpAbVarDirect
  hodgeTateDecompOr := _root_.DeRhamScholze.HTMerge.hodgeTateDecompOr_of_vpDual
      l.vpDual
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
  bShStandardModel := n.bShStandardModel
  y3ToP1j := n.y3ToP1j
  heckeSqrtBranchAny := n.heckeSqrtBranchAny
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:834
--   (HDec.HSyn.sixContactMin_of_open82_nos_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (fold-cm, the CM-branch package with
  y3-x6b): the manuscript's CM
branch (L581-631) in place of NoCM and the moduli row over `Y₃` (L411-526) in place of `X₆`; no
González–Rotger
statement and no `X₆` clause is read. -/
theorem sixContactMin_of_open82_nos_ds_vp_cmj_vk (r : OpenResearchLeaves63NOSDSCMJ_vk) (t :
    OpenTextbookLeaves18)
    (l : OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  let t16 := openTextbookLeaves16_of_OpenTextbookLeaves17
      (openTextbookLeaves17_of_OpenTextbookLeaves18 t)
  _root_.HDec.HSyn.GR9.sixContactMin_of_open45_pz_eb_sf_u_hm_cm_y3c_nos_ds_cmj_vk
    (c := ⟨r.cmFibreSplit, r.fowlerProp27, r.cmPotentialGood, r.cmHeight62⟩)
    (_root_.HDec.HSyn.GR9.openResearchLeaves31_of_OpenResearchLeaves32_eb_cf_sf_u_y3c_nos_ds_vk
      (_root_.HDec.HSyn.GR9.openResearchLeaves32_of_OpenResearchLeaves33_eb_cf_sf_u_y3c_nos_ds_vk
        (_root_.HDec.HSyn.GR9.openResearchLeaves33_of_OpenResearchLeaves34_eb_cf_sf_u_y3c_nos_ds_vk
          (_root_.HDec.HSyn.GR9.openResearchLeaves34_y3c_of_35EBCFSFU_y3x6_nos_ds_vk
            (GR9.openResearchLeaves35EBCFSFU_y3x6_of_36_y3x6_nos_ds_vk
              (GR9.openResearchLeaves36EBCFSFU_y3x6_of_54SFU_y3x6_nos_ds_vk
                (openResearchLeaves54SFU_y3x6_of_59_y3x6_nos_ds_vk
                    (openResearchLeaves59_y3x6_of_60_y3x6_nos_ds_vk
                  (openResearchLeaves60_y3x6_of_OpenResearchLeaves63_nos_ds_vp_cmj_vk r l))) t)
              (_root_.DeRhamScholze.HTMerge.hodgeTateDecompAbVar_of_vpDual l.vpDual)) t16) t16)))
    t16 _root_.ZInQ.Contrib.CloudR2Poincare.poincareComplement_proof
    (_root_.HDec.G0Galois.C8Conrad.c8Inputs_of_leaves (c8Leaves_of_OpenAddedLeaves28_vp l))
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:867
--   (HDec.HSyn.sixContactMin_of_open83_nos_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (hecke-sqrt; generated). -/
theorem sixContactMin_of_open83_nos_ds_vp_cmj_vk (r : OpenResearchLeaves64NOSDSCMJ_vk) (t :
    OpenTextbookLeaves18)
    (l : OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open82_nos_ds_vp_cmj_vk
      (openResearchLeaves63_of_OpenResearchLeaves64_nos_ds_cmj_vk
      r) t l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:881
--   (HDec.HSyn.sixContactMin_of_open84_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- The H chain with the NOS row removed. -/
theorem sixContactMin_of_open84_ds_vp_cmj_vk (r : OpenResearchLeaves65DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open83_nos_ds_vp_cmj_vk
      (openResearchLeaves64NOS_of_OpenResearchLeaves65_ds_cmj_vk r)
      t l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:898
--   (HDec.HSyn.openResearchLeaves65_of_OpenResearchLeaves66_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves65DSCMJ` from `OpenResearchLeaves66DSCMJ`: `deRhamVpAbVarDirect`,
  `cmFibreSplit`
  by the contributions. -/
theorem openResearchLeaves65_of_OpenResearchLeaves66_ds_vp_cmj_vk (n :
    OpenResearchLeaves66DSCMJ_vk) (l :
    OpenAddedLeaves28VP) : OpenResearchLeaves65DSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  deRhamVpAbVarDirect := _root_.DeRhamScholze.HTMerge.deRhamVpAbVarDirect_of_vpDual
      l.vpDual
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
  bShStandardModel := n.bShStandardModel
  cmFibreSplit := _root_.HDec.CMBranch.CMjReroute.cmFibreSplitBL_of_liveInputs_nos
      n.neronSchemeExtensionDedekind n.silverbergZarhinThm35 n.elliotWildInertiaTrivial
      n.y3FullThreeRepZ30 n.deligneCanonicalModelY3EveryPrint n.y3ToP1j
  fowlerProp27 := n.fowlerProp27
  cmPotentialGood := n.cmPotentialGood
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:939
--   (HDec.HSyn.sixContactMin_of_open85_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (pr106 + cm-port2; generated). -/
theorem sixContactMin_of_open85_ds_vp_cmj_vk (r : OpenResearchLeaves66DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open84_ds_vp_cmj_vk (openResearchLeaves65_of_OpenResearchLeaves66_ds_vp_cmj_vk r
      l) t l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:952
--   (HDec.HSyn.sixContactMin_of_open86_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (faltings-fold; generated). -/
theorem sixContactMin_of_open86_ds_vp_cmj_vk (r : OpenResearchLeaves67DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open85_ds_vp_cmj_vk (openResearchLeaves66_of_OpenResearchLeaves67_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:966
--   (HDec.HSyn.sixContactMin_of_open87_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (fowler-fold; generated). -/
theorem sixContactMin_of_open87_ds_vp_cmj_vk (r : OpenResearchLeaves68DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open86_ds_vp_cmj_vk (openResearchLeaves67_of_OpenResearchLeaves68_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:980
--   (HDec.HSyn.sixContactMin_of_open88_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (bsh-fold; generated). -/
theorem sixContactMin_of_open88_ds_vp_cmj_vk (r : OpenResearchLeaves69DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open87_ds_vp_cmj_vk (openResearchLeaves68_of_OpenResearchLeaves69_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:994
--   (HDec.HSyn.sixContactMin_of_open89_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (cm-serre-tate; generated). -/
theorem sixContactMin_of_open89_ds_vp_cmj_vk (r : OpenResearchLeaves70DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open88_ds_vp_cmj_vk (openResearchLeaves69_of_OpenResearchLeaves70_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1008
--   (HDec.HSyn.sixContactMin_of_open90_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (elliot-wild; generated). -/
theorem sixContactMin_of_open90_ds_vp_cmj_vk (r : OpenResearchLeaves71DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open89_ds_vp_cmj_vk (openResearchLeaves70_of_OpenResearchLeaves71_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1021
--   (HDec.HSyn.sixContactMin_of_open91_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (Fowler singular modulus degree (CM degree
  row closed); generated). -/
theorem sixContactMin_of_open91_ds_vp_cmj_vk (r : OpenResearchLeaves72DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open90_ds_vp_cmj_vk (openResearchLeaves71_of_OpenResearchLeaves72_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1035
--   (HDec.HSyn.sixContactMin_of_open92_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (outside-fold-1120; generated). -/
theorem sixContactMin_of_open92_ds_vp_cmj_vk (r : OpenResearchLeaves73DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open91_ds_vp_cmj_vk (openResearchLeaves72_of_OpenResearchLeaves73_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1048
--   (HDec.HSyn.sixContactMin_of_open93_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (outside-fold-1121; generated). -/
theorem sixContactMin_of_open93_ds_vp_cmj_vk (r : OpenResearchLeaves74DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open92_ds_vp_cmj_vk (openResearchLeaves73_of_OpenResearchLeaves74_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1061
--   (HDec.HSyn.sixContactMin_of_open94_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- The same height estimate from the updated research hypotheses. -/
theorem sixContactMin_of_open94_ds_vp_cmj_vk (r : OpenResearchLeaves75DSCMJ_vk) (t :
    OpenTextbookLeaves18)
    (l : OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open93_ds_vp_cmj_vk (openResearchLeaves74_of_OpenResearchLeaves75_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1074
--   (HDec.HSyn.sixContactMin_of_open95_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (sz35-swap-1121; generated). -/
theorem sixContactMin_of_open95_ds_vp_cmj_vk (r : OpenResearchLeaves76DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open94_ds_vp_cmj_vk (openResearchLeaves75_of_OpenResearchLeaves76_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1088
--   (HDec.HSyn.sixContactMin_of_open96_ds_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (pb-refereed-fold; generated). -/
theorem sixContactMin_of_open96_ds_vp_cmj_vk (r : OpenResearchLeaves77DSCMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves28VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open95_ds_vp_cmj_vk (openResearchLeaves76_of_OpenResearchLeaves77_ds_cmj_vk r) t
      l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1101
--   (HDec.HSyn.sixContactMin_of_open98_vp_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue**, with the field `vpDual` in place of the pair
`scholzeH1AbVar`, `t10TateDuality` (vpdual-merge; the copy of `sixContactMin_of_open98`). -/
theorem sixContactMin_of_open98_vp_cmj_vk (r : OpenResearchLeaves78CMJ_vk) (t :
    OpenTextbookLeaves18) (l :
    OpenAddedLeaves29VP) : ZInQ.SixContactMin :=
  sixContactMin_of_open96_ds_vp_cmj_vk (openResearchLeaves77DS_of_OpenResearchLeaves78_cmj_vk r) t
      (openAddedLeaves28_of_OpenAddedLeaves29_vp l)
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1117
--   (HDec.HSyn.sixContactMin_of_open99_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (tate-prints-fold). -/
theorem sixContactMin_of_open99_cmj_vk (r : OpenResearchLeaves78CMJ_vk) (t : OpenTextbookLeaves18)
    (l :
    OpenAddedLeaves30) :
    ZInQ.SixContactMin :=
  sixContactMin_of_open98_vp_cmj_vk r t (openAddedLeaves29VP_of_OpenAddedLeaves30 l)
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1134
--   (HDec.HSyn.OpenResearchLeaves79CMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves78CMJ` without `gaudronRemondThm14AnSS`, with the leaves
  `gaudronRemondThm14Printed` (gr14-printed). -/
structure OpenResearchLeaves79CMJ_vk : Prop where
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
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5, a seminar
    report: under Jack's 11-23 ruling (D2) it is a source only if it proves the statement, which
    is not checked; background reading only, not a source: Milne, Introduction to Shimura
    varieties (2005), sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B = (2,-3|Q) (locators
    unverified; composite (GLUE)), for every witness (Y, Phi) of the printed fine-moduli clause
    list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly the
    print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for every
    g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*, h_A) =
    (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab for
    the classical topology, O acting by functoriality, the complex structure of Lie A through a
    holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's reciprocity
    law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), over the printed semistability: the weaker form of Gaudron-Remond,
  Theoreme des periodes et degres minimaux d'isogenies, Comment. Math. Helv. 89 (2014), Cor. 8.4,
  p. 400 (GR1; attribution: Bost), h(A) >= -(g/2) log(2 pi), with the normalization
  h_F(A) = h(A) - (g/2) log pi on p. 352 (two-lens statement check 2026-11-24). Duke 163 p. 2098:
  citation only (Gaudron-Remond, Polarisations et isogenies, Duke Math. J. 163 (2014), section 9,
  proof of Lemme 9.1, citing GR1 Cor. 8.4; cited by the manuscript at diophantine_zq.tex L894-895,
  step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a number field, Faltings'
  original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS (semistable reduction as
  printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS (strictly stronger:
  -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
  BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
  BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
  BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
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
  /-- cm-branch (leaf, consequence form; GLUE: rating refuted 11-17, reported formula):
  Barquero-Sanchez et al., Res. Number Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0
    or 1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper
    ideal class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Grothendieck's semistable reduction theorem as stated in Silverberg-Zarhin, Ann. Inst.
    Fourier 45 (1995), Theorem 3.4, pp. 405-406 (proof: SGA 7 I, Exp. IX, Th. 3.6, p. 351): for an
    abelian variety A over a field K with a discrete valuation ring O, one finite Galois extension
    E of K inside an algebraic closure such that A_E has semistable reduction
    (HasSemistableReductionSZ, which also asserts a Neron model) at every prolongation of O to E.
    Replaces silverbergZarhinThm35 (Raynaud's criterion), which
    SZRaynaud.silverbergZarhinThm35_of_sz34 proves from it with the proved Theorem 3.3. -/
  silverbergZarhinThm34 : _root_.SZRaynaud.SilverbergZarhinThm34
  /-- Berger's p-adic monodromy theorem, Invent. Math. 148 (2002), 219-284, as cited by the
    manuscript (bibitem berger2002; Théorème 0.7 = Corollaire 5.22 in the author copy, Théorème
    0.6 = Théorème 5.19 of arXiv:math/0102179v3; journal locator UNVERIFIED): every de Rham
    representation of G_{Q_p} is potentially semistable, here in Fontaine's dimension form over
    BstFOf (Astérisque 223 (1994), Exp. III, 1.8.5 and 5.6.1; Exp. II, 4.2.4-4.2.5). Colmez,
    Astérisque 319 (2008), Théorème 0.1, prints the basis form, which implies this field
    (PanBergerRefereed.bergerSurveyF_of_colmez); the converse needs the G_K-regularity of B_st,
    which is not proved, so ColmezThm01 is not a replacement at the same count. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Pan, The Fontaine-Mazur conjecture in the residually reducible case, Theorem 1.0.4 with
    Conjecture 1.0.1, read in arXiv:1901.07166v2 (pp. 5 and 2), the version the manuscript cites;
    published in J. Amer. Math. Soc. 35 (2022), whose numbering is unchecked. Here p >= 5, with
    potential semistability in Fontaine's sense (Astérisque 223 (1994), Exp. III, 5.6.1, in the
    equivalent form of 1.8.5). Same statement as the replaced panPrintedF, token for token; only
    the source of the definitions changes from Brinon-Conrad's notes to Fontaine's exposés;
    panPrintedF_of_thm104F. -/
  panThm104F : _root_.HDec.PkgI4.PanBergerRefereed.PanThm104F
  /-- Gaudron–Rémond, Duke Math. J. 163 (2014), Thm 1.4 (p. 2060), with the printed hypotheses:
    `A` of dimension `g ≥ 1` (p. 2058), with κ(A) as on p. 2058, and isogenies "surjectif de noyau
    fini", the degree being the order of the kernel (§2, p. 2062; locator UNVERIFIED: no reading
    covers it). Two departures from the print stay, as in the replaced field
    (GR14Printed/README.md): the specialization `K′ = k` (one number field `K` carries `A`, `B`
    and the isogenies), and the split of the printed couple into two separate isogenies `A → B`
    and `B → A`, each of degree at most κ, which is weaker than the couple. The height is the
    field's `IsAnStableHeightSS`. The form implies the replaced field
    (`ZInQ.GR14Printed.gaudronRemondThm14AnSS_of_printed`, with the proved `g = 0` case and
    `isIsogenyPrinted_iff`), and the converse holds (`gaudronRemondThm14Printed_iff`). -/
  gaudronRemondThm14Printed : _root_.ZInQ.GR14Printed.GaudronRemondThm14Printed
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1301
--   (HDec.HSyn.openResearchLeaves78_of_OpenResearchLeaves79_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves78CMJ` from `OpenResearchLeaves79CMJ`: `gaudronRemondThm14AnSS` by the
  contributions. -/
theorem openResearchLeaves78_of_OpenResearchLeaves79_cmj_vk (n : OpenResearchLeaves79CMJ_vk) :
    OpenResearchLeaves78CMJ_vk where
  pazukiCor13Upper := n.pazukiCor13Upper
  dsThm966Printed := n.dsThm966Printed
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := _root_.ZInQ.GR14Printed.gaudronRemondThm14AnSS_of_printed
      n.gaudronRemondThm14Printed
  vonKanelLemma41Print := n.vonKanelLemma41Print
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm34 := n.silverbergZarhinThm34
  bergerSurveyF := n.bergerSurveyF
  panThm104F := n.panThm104F
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1333
--   (HDec.HSyn.sixContactMin_of_open100_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (gr14-printed; generated). -/
theorem sixContactMin_of_open100_cmj_vk (r : OpenResearchLeaves79CMJ_vk) (t : OpenTextbookLeaves18)
    (l :
    OpenAddedLeaves30) : ZInQ.SixContactMin :=
  sixContactMin_of_open99_cmj_vk (openResearchLeaves78_of_OpenResearchLeaves79_cmj_vk r) t l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1349
--   (HDec.HSyn.OpenResearchLeaves80CMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves79CMJ` without `gaudronRemondSec9LowerAnSS`,
  `gaudronRemondThm14Printed`, with
the leaves `gaudronRemondSec9LowerGR1Weak`, `gaudronRemondThm14GR1`, `egaIV_9_7_7_OL`
(item-m-fold). -/
structure OpenResearchLeaves80CMJ_vk : Prop where
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with (4.1.1),
  pp. 513-514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1 that is an
  eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti EigenformAwayFromLevel N
  1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with finite image, unramified
  outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue p) and det rho(Frob_p) =
  eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and eps(-1) = -1 (parity lemma,
  TauCeti Parity.lean:113) are glue in DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
  K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
  characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS), every
  prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic Frobenius sigma
  at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda}, DS Exercise 9.5.2(a))
  has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda. Statement = aftate-fix2's
  AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff, Iff.rfl); it implies r16-close's
  glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
  embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level, l |
  N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda} /
  Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l, with
  either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight +1) or
  (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1), the
  multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product, the
  print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor C_l(w))^G =
  htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual and the
  coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5, a seminar
  report: under Jack's 11-23 ruling (D2) it is a source only if it proves the statement, which is
  not checked; background reading only, not a source: Milne, Introduction to Shimura varieties
  (2005), sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B = (2,-3|Q) (locators unverified;
  composite (GLUE)), for every witness (Y, Phi) of the printed fine-moduli clause list
  Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly the print's double
  cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for every g; at [tau, u], u
  in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*, h_A) = (O, left
  multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab for the classical
  topology, O acting by functoriality, the complex structure of Lie A through a holomorphic
  homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's reciprocity law at CM points
  of H (conventions existential). Equivalent to the old field deligneCanonicalModelY3EveryH
  (Y3Hodge.print_iff_deligneH, both directions proved: restriction to H by exists_upper and
  dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary print_iff_hodge). Consequence form:
  bijective and holomorphic in place of the biholomorphism, moduli clause at O-hat^x without
  polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma P on the genuine H_1) and level
  structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- y3-route-a, the manuscript's own conclusion (diophantine_zq.tex L473-477; one object: the
  integral model X35/G5 of Y3 with its universal family): the moduli problem of abelian surfaces
  with an action of the maximal order O of B = (2,-3|Q) and full O-linear level-3 structure
  (QMAbSchemeP: at every geometric point eta : O/3O = A_s[3], i.e. a section of Isom_O(O/3O, A[3]))
  is represented on locally noetherian Z[1/30]-schemes by a proper smooth curve over Z[1/30] with a
  universal QMAbSchemeP; its generic fibre is Y3 (proved: Y3RouteA.y3RepresentableQ_of_z30 gives
  Y3Audit.Y3RepresentableQ). Manuscript derivation: Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and
  Cor. 2.3 at V1(5) over Z[1/30] (L443-446); full five-marking (L447-449); the finite etale sheaf
  Isom_O(O/3O, A[3]), nonempty on geometric fibres since the Tate lattice is free of rank one over
  O_3 (L449-462); free action of G5 = (O/5O)^x by torsion-freeness of 1 + 3M4(Z3) (L465-472);
  quotient X35/G5 and descent of the universal abelian scheme with polarization, O-action and
  three-marking (L472-477). Weaker than the manuscript: proper for projective, locally noetherian
  universe-0 bases, no polarization (equivalent through the canonical principal polarization,
  relative Lemma P: ON THE SPOT, not proved in the tree). Implies Y3Fix.Y3FineModuliAbP
  (Y3RouteA.y3FineModuliAbP_of_z30). -/
  y3FullThreeRepZ30 : _root_.Y3RouteA.Y3FullThreeRepZ30
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
  CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
  Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
  (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi) with
  number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda}) that is
  irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius of trace a_p
  and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim V^{I_p} +
  integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A + conductor of local
  Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved from the Frobenius
  determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element). Carayol's own form
  (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form (no pi_{f,p},
  Weil-Deligne representations or local Langlands in Lean). Replaces carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- cm-branch (leaf, consequence form; GLUE: rating refuted 11-17, reported formula):
  Barquero-Sanchez et al., Res. Number Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0 or
  1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper ideal
  class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Grothendieck's semistable reduction theorem as stated in Silverberg-Zarhin, Ann. Inst. Fourier
  45 (1995), Theorem 3.4, pp. 405-406 (proof: SGA 7 I, Exp. IX, Th. 3.6, p. 351): for an abelian
  variety A over a field K with a discrete valuation ring O, one finite Galois extension E of K
  inside an algebraic closure such that A_E has semistable reduction (HasSemistableReductionSZ,
  which also asserts a Neron model) at every prolongation of O to E. Replaces silverbergZarhinThm35
  (Raynaud's criterion), which SZRaynaud.silverbergZarhinThm35_of_sz34 proves from it with the
  proved Theorem 3.3. -/
  silverbergZarhinThm34 : _root_.SZRaynaud.SilverbergZarhinThm34
  /-- Berger's p-adic monodromy theorem, Invent. Math. 148 (2002), 219-284, as cited by the
  manuscript (bibitem berger2002; Théorème 0.7 = Corollaire 5.22 in the author copy, Théorème 0.6 =
  Théorème 5.19 of arXiv:math/0102179v3; journal locator UNVERIFIED): every de Rham representation
  of G_{Q_p} is potentially semistable, here in Fontaine's dimension form over BstFOf (Astérisque
  223 (1994), Exp. III, 1.8.5 and 5.6.1; Exp. II, 4.2.4-4.2.5). Colmez, Astérisque 319 (2008),
  Théorème 0.1, prints the basis form, which implies this field
  (PanBergerRefereed.bergerSurveyF_of_colmez); the converse needs the G_K-regularity of B_st, which
  is not proved, so ColmezThm01 is not a replacement at the same count. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Pan, The Fontaine-Mazur conjecture in the residually reducible case, Theorem 1.0.4 with
  Conjecture 1.0.1, read in arXiv:1901.07166v2 (pp. 5 and 2), the version the manuscript cites;
  published in J. Amer. Math. Soc. 35 (2022), whose numbering is unchecked. Here p >= 5, with
  potential semistability in Fontaine's sense (Astérisque 223 (1994), Exp. III, 5.6.1, in the
  equivalent form of 1.8.5). Same statement as the replaced panPrintedF, token for token; only the
  source of the definitions changes from Brinon-Conrad's notes to Fontaine's exposés;
  panPrintedF_of_thm104F. -/
  panThm104F : _root_.HDec.PkgI4.PanBergerRefereed.PanThm104F
  /-- item-m-fold: Gaudron-Rémond (GR1), Théorème des périodes et degrés minimaux d'isogénies,
  Comment. Math. Helv. 89 (2014), 343-403, Cor. 8.4, p. 400 (attribution: Bost), h(A) >= -(1/2)(dim
  A) log(2 pi), read in Faltings' original normalization h_F(A) = h(A) - (g/2) log pi (p. 352) and
  weakened to h_F(A) >= -(3/2) dim A, the weakening Gaudron and Rémond make on p. 352; Lean proves
  the weak form from the print (ZInQ.HeightModelM.gaudronRemondSec9LowerGR1Weak_of_GR1). The height
  is that of a semi-abelian model (GR1 section 2.3, p. 351;
  ZInQ.HeightModelM.IsGR1StableHeightOriginal). Replaces gaudronRemondSec9LowerAnSS, which
  ZInQ.HeightModelM.gaudronRemondSec9LowerAnSS_of_GR1Weak proves from it and egaIV_9_7_7_OL; the
  converse (from the GR1 height to the Néron-model height) is not proved in the tree. -/
  gaudronRemondSec9LowerGR1Weak : _root_.ZInQ.HeightModelM.GaudronRemondSec9LowerGR1Weak
  /-- item-m-fold: Gaudron-Rémond, Polarisations et isogénies, Duke Math. J. 163 (2014), 2057-2108,
  Thm 1.4, p. 2060, with g >= 1 and κ(A) as on p. 2058 and isogenies "surjectif de noyau fini", the
  degree being the order of the kernel (p. 2062); read in Duke's version of record (the footer of
  p. 2057 gives Vol. 163, No. 11, DOI 10.1215/00127094-2782528, and the pages run 2057-2108; see
  docs/research/duke163-version-of-record.md). The height is the h_F
  of a semi-abelian model of GR1 section 2.3, to which Duke p. 2058 refers
  (ZInQ.HeightModelM.IsGR1StableHeightOriginal). As in the replaced field, one number field K
  carries A, B and the isogenies (K = k), and the printed couple is split into two isogenies of
  degree at most κ. Replaces gaudronRemondThm14Printed, which
  ZInQ.HeightModelM.gaudronRemondThm14Printed_of_GR1 proves from it and egaIV_9_7_7_OL; the converse
  (from the GR1 height to the Néron-model height) is not proved in the tree. -/
  gaudronRemondThm14GR1 : _root_.ZInQ.HeightModelM.GaudronRemondThm14GR1
  /-- item-m-fold: EGA IV₃, Publ. Math. IHÉS 28 (1966), Théorème (9.7.7)(ii), p. 79: for a morphism
  X → S of finite presentation, the set of points of S over which the fibre is geometrically
  connected is locally constructible in S. Here S = Spec 𝓞_L for a number field L and the morphism
  is smooth, quasi-compact and quasi-separated (finite presentation in the sense of EGA IV₁ (1.6.1),
  p. 234); geometric connectedness is preconnectedness of every base change of the fibre to a field
  (EGA IV₂ (4.5.1)-(4.5.2), p. 61, empty fibres included), and local constructibility is that of EGA
  0_III (9.1.1), (9.1.2) and (9.1.11), pp. 12-14. The proof uses it only through
  ZInQ.HeightModelM.isGR1StableHeightOriginal_of_isAnStableHeightSS: a height of a semistable Néron
  model is a GR1 height. -/
  egaIV_9_7_7_OL : _root_.ZInQ.HeightModelM.EGAIV_9_7_7_OL
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1522
--   (HDec.HSyn.openResearchLeaves79_of_OpenResearchLeaves80_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves79CMJ` from `OpenResearchLeaves80CMJ`: `gaudronRemondSec9LowerAnSS`,
`gaudronRemondThm14Printed` by the contributions. -/
theorem openResearchLeaves79_of_OpenResearchLeaves80_cmj_vk (n : OpenResearchLeaves80CMJ_vk) :
    OpenResearchLeaves79CMJ_vk where
  pazukiCor13Upper := n.pazukiCor13Upper
  dsThm966Printed := n.dsThm966Printed
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS :=
    _root_.ZInQ.HeightModelM.gaudronRemondSec9LowerAnSS_of_GR1Weak n.egaIV_9_7_7_OL
      n.gaudronRemondSec9LowerGR1Weak
  vonKanelLemma41Print := n.vonKanelLemma41Print
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm34 := n.silverbergZarhinThm34
  bergerSurveyF := n.bergerSurveyF
  panThm104F := n.panThm104F
  gaudronRemondThm14Printed :=
    _root_.ZInQ.HeightModelM.gaudronRemondThm14Printed_of_GR1 n.egaIV_9_7_7_OL
      n.gaudronRemondThm14GR1
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1557
--   (HDec.HSyn.sixContactMin_of_open101_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (item-m-fold). -/
theorem sixContactMin_of_open101_cmj_vk (r : OpenResearchLeaves80CMJ_vk) (t : OpenTextbookLeaves18)
    (l : OpenAddedLeaves30) : ZInQ.SixContactMin :=
  sixContactMin_of_open100_cmj_vk (openResearchLeaves79_of_OpenResearchLeaves80_cmj_vk r) t l
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1573
--   (HDec.HSyn.OpenResearchLeaves83CMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves80CMJ` without `y3FullThreeRepZ30`, with the leaves
  `buzzardXDV15Lit`, `milneProp207At3`, `milneTorsionCount`, `buzzardLemma22Full5`,
  `milneThm125Pts`, `milneZeroPreservingHomLN`, `egaIV1757SmoothNormal`, `raynaudLNM119Normal`,
  `milneProp207At5` (y3-f3-1127). -/
structure OpenResearchLeaves83CMJ_vk : Prop where
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with (4.1.1),
  pp. 513-514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1 that is an
  eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti EigenformAwayFromLevel N
  1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with finite image, unramified
  outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue p) and det rho(Frob_p) =
  eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and eps(-1) = -1 (parity lemma,
  TauCeti Parity.lean:113) are glue in DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
  K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
  characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS), every
  prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic Frobenius sigma
  at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda}, DS Exercise 9.5.2(a))
  has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda. Statement = aftate-fix2's
  AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff, Iff.rfl); it implies r16-close's
  glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
  embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level, l |
  N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda} /
  Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l, with
  either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight +1) or
  (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1), the
  multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product, the
  print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor C_l(w))^G =
  htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual and the
  coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5, a seminar
  report: under Jack's 11-23 ruling (D2) it is a source only if it proves the statement, which is
  not checked; background reading only, not a source: Milne, Introduction to Shimura varieties
  (2005), sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B = (2,-3|Q) (locators unverified;
  composite (GLUE)), for every witness (Y, Phi) of the printed fine-moduli clause list
  Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly the print's double
  cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for every g; at [tau, u], u
  in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*, h_A) = (O, left
  multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab for the classical
  topology, O acting by functoriality, the complex structure of Lie A through a holomorphic
  homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's reciprocity law at CM points
  of H (conventions existential). Equivalent to the old field deligneCanonicalModelY3EveryH
  (Y3Hodge.print_iff_deligneH, both directions proved: restriction to H by exists_upper and
  dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary print_iff_hodge). Consequence form:
  bijective and holomorphic in place of the biholomorphism, moduli clause at O-hat^x without
  polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma P on the genuine H_1) and level
  structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
  CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
  Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
  (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi) with
  number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda}) that is
  irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius of trace a_p
  and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim V^{I_p} +
  integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A + conductor of local
  Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved from the Frobenius
  determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element). Carayol's own form
  (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form (no pi_{f,p},
  Weil-Deligne representations or local Langlands in Lean). Replaces carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- cm-branch (leaf, consequence form; GLUE: rating refuted 11-17, reported formula):
  Barquero-Sanchez et al., Res. Number Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- Fowler, Proposition 2·7: for an imaginary quadratic order discriminant Δ < 0 congruent to 0 or
  1 modulo 4 and positive n, h(Δ) ≤ n implies √|Δ| ≤ 2n² exp(21000n²), with h(Δ) the proper ideal
  class number of the unique order of discriminant Δ. -/
  fowlerProp27PrintCanonical : HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical
  /-- Grothendieck's semistable reduction theorem as stated in Silverberg-Zarhin, Ann. Inst. Fourier
  45 (1995), Theorem 3.4, pp. 405-406 (proof: SGA 7 I, Exp. IX, Th. 3.6, p. 351): for an abelian
  variety A over a field K with a discrete valuation ring O, one finite Galois extension E of K
  inside an algebraic closure such that A_E has semistable reduction (HasSemistableReductionSZ,
  which also asserts a Neron model) at every prolongation of O to E. Replaces silverbergZarhinThm35
  (Raynaud's criterion), which SZRaynaud.silverbergZarhinThm35_of_sz34 proves from it with the
  proved Theorem 3.3. -/
  silverbergZarhinThm34 : _root_.SZRaynaud.SilverbergZarhinThm34
  /-- Berger's p-adic monodromy theorem, Invent. Math. 148 (2002), 219-284, as cited by the
  manuscript (bibitem berger2002; Théorème 0.7 = Corollaire 5.22 in the author copy, Théorème 0.6 =
  Théorème 5.19 of arXiv:math/0102179v3; journal locator UNVERIFIED): every de Rham representation
  of G_{Q_p} is potentially semistable, here in Fontaine's dimension form over BstFOf (Astérisque
  223 (1994), Exp. III, 1.8.5 and 5.6.1; Exp. II, 4.2.4-4.2.5). Colmez, Astérisque 319 (2008),
  Théorème 0.1, prints the basis form, which implies this field
  (PanBergerRefereed.bergerSurveyF_of_colmez); the converse needs the G_K-regularity of B_st, which
  is not proved, so ColmezThm01 is not a replacement at the same count. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Pan, The Fontaine-Mazur conjecture in the residually reducible case, Theorem 1.0.4 with
  Conjecture 1.0.1, read in arXiv:1901.07166v2 (pp. 5 and 2), the version the manuscript cites;
  published in J. Amer. Math. Soc. 35 (2022), whose numbering is unchecked. Here p >= 5, with
  potential semistability in Fontaine's sense (Astérisque 223 (1994), Exp. III, 5.6.1, in the
  equivalent form of 1.8.5). Same statement as the replaced panPrintedF, token for token; only the
  source of the definitions changes from Brinon-Conrad's notes to Fontaine's exposés;
  panPrintedF_of_thm104F. -/
  panThm104F : _root_.HDec.PkgI4.PanBergerRefereed.PanThm104F
  /-- item-m-fold: Gaudron-Rémond (GR1), Théorème des périodes et degrés minimaux d'isogénies,
  Comment. Math. Helv. 89 (2014), 343-403, Cor. 8.4, p. 400 (attribution: Bost), h(A) >= -(1/2)(dim
  A) log(2 pi), read in Faltings' original normalization h_F(A) = h(A) - (g/2) log pi (p. 352) and
  weakened to h_F(A) >= -(3/2) dim A, the weakening Gaudron and Rémond make on p. 352; Lean proves
  the weak form from the print (ZInQ.HeightModelM.gaudronRemondSec9LowerGR1Weak_of_GR1). The height
  is that of a semi-abelian model (GR1 section 2.3, p. 351;
  ZInQ.HeightModelM.IsGR1StableHeightOriginal). Replaces gaudronRemondSec9LowerAnSS, which
  ZInQ.HeightModelM.gaudronRemondSec9LowerAnSS_of_GR1Weak proves from it and egaIV_9_7_7_OL; the
  converse (from the GR1 height to the Néron-model height) is not proved in the tree. -/
  gaudronRemondSec9LowerGR1Weak : _root_.ZInQ.HeightModelM.GaudronRemondSec9LowerGR1Weak
  /-- item-m-fold: Gaudron-Rémond, Polarisations et isogénies, Duke Math. J. 163 (2014), 2057-2108,
  Thm 1.4, p. 2060, with g >= 1 and κ(A) as on p. 2058 and isogenies "surjectif de noyau fini", the
  degree being the order of the kernel (p. 2062); read in Duke's version of record (the footer of
  p. 2057 gives Vol. 163, No. 11, DOI 10.1215/00127094-2782528, and the pages run 2057-2108; see
  docs/research/duke163-version-of-record.md). The height is the h_F
  of a semi-abelian model of GR1 section 2.3, to which Duke p. 2058 refers
  (ZInQ.HeightModelM.IsGR1StableHeightOriginal). As in the replaced field, one number field K
  carries A, B and the isogenies (K = k), and the printed couple is split into two isogenies of
  degree at most κ. Replaces gaudronRemondThm14Printed, which
  ZInQ.HeightModelM.gaudronRemondThm14Printed_of_GR1 proves from it and egaIV_9_7_7_OL; the converse
  (from the GR1 height to the Néron-model height) is not proved in the tree. -/
  gaudronRemondThm14GR1 : _root_.ZInQ.HeightModelM.GaudronRemondThm14GR1
  /-- item-m-fold: EGA IV₃, Publ. Math. IHÉS 28 (1966), Théorème (9.7.7)(ii), p. 79: for a morphism
  X → S of finite presentation, the set of points of S over which the fibre is geometrically
  connected is locally constructible in S. Here S = Spec 𝓞_L for a number field L and the morphism
  is smooth, quasi-compact and quasi-separated (finite presentation in the sense of EGA IV₁ (1.6.1),
  p. 234); geometric connectedness is preconnectedness of every base change of the fibre to a field
  (EGA IV₂ (4.5.1)-(4.5.2), p. 61, empty fibres included), and local constructibility is that of EGA
  0_III (9.1.1), (9.1.2) and (9.1.11), pp. 12-14. The proof uses it only through
  ZInQ.HeightModelM.isGR1StableHeightOriginal_of_isAnStableHeightSS: a height of a semistable Néron
  model is a GR1 height. -/
  egaIV_9_7_7_OL : _root_.ZInQ.HeightModelM.EGAIV_9_7_7_OL
  /-- y3-printed, Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and Cor. 2.3 at U = V1(5), where M_U d
    = 30 (author's preprint: Thm 2.1 p. 5, Cor. 2.3 p. 7), with Buzzard's own definitions: full
    level-5 structures as O-linear isomorphisms (O/5O)_T -> A[5]_T of T-schemes (Def. 1.1, p. 3),
    the left action alpha -> alpha o r_delta, H = kappa^-1{(a b; 0 1)} in (O/5O)^x for a fixed
    kappa (Y3Buzzard.XDV15.kappa5), level structures as sections over S of the etale
    sheafification on S-schemes of T -> H\F_{A/S,5}(T) (p. 4, Def. 1.2), and the morphisms of
    X^D(U) (p. 5): a proper smooth curve X over Z[1/30] with a closed immersion into some P^N over
    Z[1/30], and an FEC (Buzzard's false elliptic curve: an abelian scheme of relative dimension 2
    with a ring homomorphism iota : O -> End) over X with a level-V1(5) structure, universal over
    every Z[1/30]-scheme S (exactly one g : S -> X admits a morphism, and that morphism is
    unique). 'Algebraic stack' and 'regular' dropped; projective over the affine base as the
    closed immersion (EGA II (5.5.4)(ii)); comparison maps are homomorphisms by Milne 1986 Cor.
    20.2(a). Gives buzzardThm21Cor23V15 (proved: Y3Buzzard.b1Prime_of_literal, with
    milneProp207At5 and Y3Buzzard.geomCard5_of_rem84). One of the eight rows that replace
    y3FullThreeRepZ30 (Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15). -/
  buzzardXDV15Lit : _root_.Y3Buzzard.XDV15.BuzzardXDV15Lit
  /-- y3-printed, Milne, Abelian varieties, in Cornell-Silverman (eds.), Arithmetic Geometry
    (Springer 1986), Prop. 20.7 at g = 2, n = 3 (p. 44 of the author's retyped edition): for an
    FEC (Buzzard's false elliptic curve: an abelian scheme of relative dimension 2 with a ring
    homomorphism iota : O -> End; injectivity of iota is automatic over a nonempty base, README
    B-1) over a Z[1/30]-scheme S, iota(3), which is multiplication by 3 (proved: iotaHom_natCast),
    is finite and etale. On a Z[1/30]-scheme no residue characteristic divides 3. One of the seven
    rows that replace y3FullThreeRepZ30 (Y3Buzzard.y3FullThreeRepZ30_of_printed_rem84); prints
    quoted and unprinted steps written out in
    ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/README.md. -/
  milneProp207At3 : _root_.Y3Buzzard.MilneProp207 3
  /-- y3-printed, Milne, Abelian varieties, in Cornell-Silverman (eds.), Arithmetic Geometry
    (Springer 1986), Rem. 8.4 at g = 2 (p. 14 of the author's retyped edition), with Thm 8.2 (p.
    13) and section 20 (p. 42): for an FEC (an abelian scheme of relative dimension 2 with a ring
    homomorphism iota : O -> End) over a Z[1/30]-scheme S, a geometric point s : Spec k -> S and
    every n with (n : k) != 0, exactly n^4 points of A_s(k) are killed by n. Gives GeomCard3 (n =
    3; proved: Y3Buzzard.geomCard3_of_rem84) and, with MilneProp207 5, BuzzardFrameRepTorsor 5
    (proved: Y3Buzzard.buzzardFrameRepTorsor5_of_milne with Y3Buzzard.geomCard5_of_rem84), so
    Buzzard's representability sentence, printed without proof, is not an input. One of the seven
    rows that replace y3FullThreeRepZ30 (Y3Buzzard.y3FullThreeRepZ30_of_printed_rem84). -/
  milneTorsionCount : _root_.Y3Buzzard.MilneRem84
  /-- y3-printed, Buzzard, Duke Math. J. 87 (1997) Lemma 2.2 at N = 5 (author's preprint p. 6):
    over an algebraically closed field k with (30 : k) != 0, an automorphism of an FEC over Spec k
    with iota injective, commuting with iota(O), that fixes a point P with a |-> iota(a)P a
    bijection O/5O -> A[5](k), is the identity. P gives a full level-5 structure (Def. 1.1; A[5]
    finite etale by Milne 1986 Prop. 20.7, hence constant) whose H-orbit is a V1(5)-structure for
    every kappa. With milneThm125Pts and the 3-adic argument it proves the fibre rigidity at level
    3 (Y3Buzzard.serreRigidityFibreZ30_of_leaves), so serreRigidityLevel3 and Buzzard's
    polarization (README B-2, B-3) are no longer inputs. One of the eight rows that replace
    y3FullThreeRepZ30 (Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15). -/
  buzzardLemma22Full5 : _root_.Y3Buzzard.BuzzardLemma22Full5
  /-- y3-printed, Milne, Abelian varieties, in Cornell-Silverman (eds.), Arithmetic Geometry
    (Springer 1986), Thm 12.5 (p. 21 of the author's retyped edition), with Rem. 8.4 (p. 14) and
    Cor. 2.4 (p. 3): over an algebraically closed field k, two endomorphisms of an FEC over Spec k
    that agree on every point of l-power order, l a prime with (l : k) != 0, are equal. Uses only
    the printed injectivity of Z_l (x) End(A) -> End(T_l A) and the freeness of End(A). With
    buzzardLemma22Full5 it proves the fibre rigidity at level 3
    (Y3Buzzard.serreRigidityFibreZ30_of_leaves). One of the eight rows that replace
    y3FullThreeRepZ30 (Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15). -/
  milneThm125Pts : _root_.Y3Buzzard.MilneThm125Pts
  /-- y3-printed, Milne, Abelian varieties (1986) Cor. 20.2(a) (p. 43 of the author's retyped
    edition), restricted to locally noetherian bases: a morphism over S of FECs (abelian schemes
    of relative dimension 2 with a ring homomorphism from O) carrying the unit section to the unit
    section is a homomorphism. The printed proof applies Prop. 20.1, stated for a connected base;
    Lan, Harvard thesis (2008) Cor. 1.3.1.6 states it over any base, citing GIT Cor. 6.4. One of
    the seven rows that replace y3FullThreeRepZ30 (Y3Buzzard.y3FullThreeRepZ30_of_printed_rem84);
    prints quoted and unprinted steps written out in
    ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/README.md. -/
  milneZeroPreservingHomLN : _root_.Y3Buzzard.ZeroPreservingIsHomLN
  /-- y3-printed, EGA IV4, Publ. Math. IHES 32 (1967), Prop. (17.5.7), p. 70, the 'integralement
    clos' case, in the direction from the base to the source, for a morphism smooth at every
    point: if the local ring of Y at f(x) is an integrally closed domain, so is the local ring of
    X at x. Mathlib's Smooth gives EGA's hypotheses (locally of finite presentation; formally
    smooth through the lifting criterion, EGA IV4 (17.1.1), (17.1.2)(i), (17.1.6), (17.3.1),
    (17.3.7)); 'integralement clos' for a local ring includes 'integre' in EGA's usage (EGA 0_I
    (4.1.4), IV2 (5.8.6), (5.13.5)). With the regularity-free smoothness of the level-V1(5) moduli
    curve over Z[1/30], it gives that the rings of its affine opens are noetherian and normal
    (Y3Buzzard.SmoothNormal.isNormalNoeth_of_B1). One of the nine rows that replace
    y3FullThreeRepZ30 (Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud). -/
  egaIV1757SmoothNormal : _root_.Y3Buzzard.SmoothNormal.EGAIV17_5_7
  /-- y3-printed, Raynaud, Faisceaux amples sur les schemas en groupes et les espaces homogenes,
    LNM 119 (Springer 1970), Ch. XI, p. 159 (Grothendieck's theorem, cf. XI 1.4): for every
    noetherian ring R whose localizations at primes are integrally closed domains
    (Y3Buzzard.SmoothNormal.IsNormalNoeth) and an FEC (Buzzard's false elliptic curve: an abelian
    scheme of relative dimension 2 with a ring homomorphism iota : O -> End) over Spec R, there is
    a closed immersion of A into some P^N_R over R (PNR). 'Projectif' read in EGA II's sense
    ((5.5.1)-(5.5.2)), turned into P^N over the affine base by (5.1.2) c'), (5.5.4)(ii) and
    (4.1.1); the alternative readings give the same through (5.5.3)(ii) or (5.5.4)(i). Gives
    LocProjNormal (proved: Y3Buzzard.SmoothNormal.locProjNormal_of_raynaud), so
    projectiveFalseEllipticCurve is no longer an input. One of the nine rows that replace
    y3FullThreeRepZ30 (Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud). -/
  raynaudLNM119Normal : _root_.Y3Buzzard.SmoothNormal.RaynaudLNM119Normal
  /-- y3-printed, Milne, Abelian varieties, in Cornell-Silverman (eds.), Arithmetic Geometry
    (Springer 1986), Prop. 20.7 at g = 2, n = 5 (p. 44 of the author's retyped edition): for an
    FEC (Buzzard's false elliptic curve: an abelian scheme of relative dimension 2 with a ring
    homomorphism iota : O -> End; injectivity of iota is automatic over a nonempty base, README
    B-1) over a Z[1/30]-scheme S, iota(5), which is multiplication by 5 (proved: iotaHom_natCast),
    is finite and etale. On a Z[1/30]-scheme no residue characteristic divides 5. One of the seven
    rows that replace y3FullThreeRepZ30 (Y3Buzzard.y3FullThreeRepZ30_of_printed_rem84); prints
    quoted and unprinted steps written out in
    ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/README.md. -/
  milneProp207At5 : _root_.Y3Buzzard.MilneProp207 5
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1827
--   (HDec.HSyn.openResearchLeaves80_of_OpenResearchLeaves83_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves80CMJ` from `OpenResearchLeaves83CMJ`: `y3FullThreeRepZ30` by the
  contributions. -/
theorem openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk (n : OpenResearchLeaves83CMJ_vk) :
    OpenResearchLeaves80CMJ_vk where
  pazukiCor13Upper := n.pazukiCor13Upper
  dsThm966Printed := n.dsThm966Printed
  afCharpolyDS965 := n.afCharpolyDS965
  modularHTCoeff := n.modularHTCoeff
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  vonKanelLemma41Print := n.vonKanelLemma41Print
  y3FullThreeRepZ30 := _root_.Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud
      n.buzzardXDV15Lit n.milneProp207At3 n.milneTorsionCount n.buzzardLemma22Full5
      n.milneThm125Pts n.milneZeroPreservingHomLN n.egaIV1757SmoothNormal n.raynaudLNM119Normal
      n.milneProp207At5
  carayolThmAFrob := n.carayolThmAFrob
  cmHeight62 := n.cmHeight62
  fowlerProp27PrintCanonical := n.fowlerProp27PrintCanonical
  silverbergZarhinThm34 := n.silverbergZarhinThm34
  bergerSurveyF := n.bergerSurveyF
  panThm104F := n.panThm104F
  gaudronRemondSec9LowerGR1Weak := n.gaudronRemondSec9LowerGR1Weak
  gaudronRemondThm14GR1 := n.gaudronRemondThm14GR1
  egaIV_9_7_7_OL := n.egaIV_9_7_7_OL
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain3.lean:1862
--   (HDec.HSyn.sixContactMin_of_open104_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- **G0 with only the open leaves and the open glue** (y3-f3-1127; skip-generation). -/
theorem sixContactMin_of_open104_cmj_vk (r : OpenResearchLeaves83CMJ_vk) (t : OpenTextbookLeaves18)
    (l :
    OpenAddedLeaves30) : ZInQ.SixContactMin :=
  sixContactMin_of_open101_cmj_vk (openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk r) t l
end HSyn
end HDec
end

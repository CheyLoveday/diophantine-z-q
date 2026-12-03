import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSkeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEEllKatoConstituent

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSkeleton` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

universe u v w
open scoped TensorProduct
noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- **The per-constituent data without `z`, `b`, `hb`, `hE1`**: the fields of `EllKatoConstituentNC`
other than those four, with the same statements. -/
structure EllKatoCoreNC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) [(ellE ℓ (fam.h x)).IsElliptic]
    (invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS)
    (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
    (C : CentralLengthGalois)
    (eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L) where
  /-- Kato's native data node of the family (lane (b)'s `KatoZetaDataLoc`); the node of the family is
  `Z := Zl.toZetaDataWith zl` (a definition); its smoothing integers are those of (K5) -/
  Zl₀ : KatoZetaDataLocPre K.W K.Mk K.Pd
  /-- the per-coordinate local classes (free data; read only through `Z := Zl.toZetaDataWith zl`) -/
  zl : (katoNodeOfNC K Zl₀).ZlocCoord
  /-- Kato §6.3, pp. 161–162 (PRINTED, with TRANSCRIPTION steps) -/
  hDR2 : ZD.KatoDeRhamFacts2 ((katoNodeOfNC K Zl₀).toZetaDataWith zl)
  /-- Kato, Theorem 9.7, p. 189, at the level `m = 4D′` for the combination `ξ`, on lane (b)'s native
  level-`0` class `Zl.zlocLvlAt D′` (PRINTED, `ξ`-summed instance; lane (e)'s `ZD.KatoThm9_7Lvl`), about
  Kato's `exp*_f`; it reaches `dexp` only through `hT` and part (e) of `hE1` -/
  h97 : ZD.KatoThm9_7Lvl (katoNodeOfNC K Zl₀)
  /-- Kato, Theorem 6.6, p. 163 (PRINTED, verbatim) -/
  h66 : ZD.KatoThm6_6 ((katoNodeOfNC K Zl₀).toZetaDataWith zl)
  /-- (K5) for `Z.c`, `Z.ds` (CHOICE conjunct, dischargeable from a (K5) choice: `k5_fields`) -/
  hcd6 : Int.gcd ((((katoNodeOfNC K Zl₀).toZetaDataWith zl).c : ℤ) * (((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds : ℤ)) 6 = 1
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hdN : Int.gcd (((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds : ℤ) K.W.N = 1
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hcN : (((katoNodeOfNC K Zl₀).toZetaDataWith zl).c : ℤ) ≡ 1 [ZMOD K.W.N]
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hdN' : (((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds : ℤ) ≡ 1 [ZMOD K.W.N]
  /-- `c² ≠ 1` ((K5): `c > 1`; CHOICE conjunct: `k5_fields`) -/
  hc2 : (((katoNodeOfNC K Zl₀).toZetaDataWith zl).c : ℤ) ^ 2 ≠ 1
  /-- `d² ≠ 1` ((K5): `d_s > 1`; CHOICE conjunct: `k5_fields`) -/
  hd2 : (((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds : ℤ) ^ 2 ≠ 1
  /-- the smoothing valuations are bounded uniformly (CHOICE conjunct, dischargeable from a (K5)
  choice: `smoothBound_of_K5` gives `2e + 2` for every family, with `e` fixed once; `k5_fields`) -/
  hBs : smoothBound ((katoNodeOfNC K Zl₀).toZetaDataWith zl).c ((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds ≤ K.Bs
  /-- the period comparison with the uniform factors at the sign of `h` (TRANSCRIPTION, tex 7137–7146, at the
  sign of `h`; derived by Route A, `EllKatoUniformNC.routeA_compatAt`) -/
  hcompat : ZD.KatoPeriodCompatAt ((katoNodeOfNC K Zl₀).toZetaDataWith zl) L.Ωp L.Ωm K.rp K.rm (fam.h x)
  /-- the period of `f₀` in the sign-`h` part (TRANSCRIPTION, tex 7128–7146) -/
  hper : ZD.pmPart ((katoNodeOfNC K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1) (((katoNodeOfNC K Zl₀).toZetaDataWith zl).perf ((katoNodeOfNC K Zl₀).toZetaDataWith zl).f₀) =
    ((katoNodeOfNC K Zl₀).toZetaDataWith zl).Ωper (decide (0 < fam.h x)) • ((1 : ℂ) ⊗ₜ[ℚ] ((katoNodeOfNC K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)))
  /-- the coordinate of `δ(f, 1, ξ)` in the sign-`h` part (TRANSCRIPTION, tex 7128–7146) -/
  hδ : ZD.pmPart ((katoNodeOfNC K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD ((katoNodeOfNC K Zl₀).toZetaDataWith zl)) =
    (K.bε (decide (0 < fam.h x)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ((katoNodeOfNC K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)))
  /-- the rational basis vector of the sign-`h` part is nonzero (TRANSCRIPTION) -/
  heB : ((katoNodeOfNC K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)) ≠ 0
  /-- `√h ∈ ℚ(ζ_D)`, `D = 4|h|` (CHOICE; satisfiable: lane (b)'s `gaussSqrt_exists_cyclotomicField`,
  module `ZInQKernel.Contrib.OneProof.RC.Even.GaussSqrtCyc`, not imported here) -/
  s : CyclotomicField (4 * (fam.h x).natAbs) ℚ
  /-- `s ≠ 0` -/
  hs : s ≠ 0
  /-- `s² = h` -/
  hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField (4 * (fam.h x).natAbs) ℚ) ((fam.h x : ℤ) : ℚ)
  /-- the complex embedding of `ℚ(ζ_D)` -/
  ι : CyclotomicField (4 * (fam.h x).natAbs) ℚ →ₐ[ℚ] ℂ
  /-- `ι(ζ_D) = e^{2πi/D}` (the convention of Kato §6.3) -/
  hι : ι (cycZeta (4 * (fam.h x).natAbs)) = Complex.exp (2 * Real.pi * Complex.I / ((4 * (fam.h x).natAbs : ℕ) : ℂ))
  /-- CHOICE: (K5) disjointness from the place set `S = prime(2DN)` at which Kato's statements are
  instantiated -/
  hcdS : Disjoint ((((katoNodeOfNC K Zl₀).toZetaDataWith zl).c : ℤ) * (((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds : ℤ)).natAbs.primeFactors (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors
  /-- an entire continuation of `L(E^h, s)` -/
  F : ℂ → ℂ
  /-- `F` continues `L(E^h, s)` (the receivers' anchor applies to it) -/
  hF : IsLContinuation (qtwist (Ecurve ℓ) (fam.h x)) F
  /-- the squarefree part of `ℓh` -/
  csq : ℤ
  /-- `ℓh = csq · m²` -/
  m : ℤ
  /-- `csq` is squarefree (the minimal model) -/
  hcsq : Squarefree csq
  /-- `m ≠ 0` -/
  hm : m ≠ 0
  /-- `ℓh = csq · m²` -/
  hℓh : (ℓ : ℤ) * fam.h x = csq * m ^ 2
  /-- **Kato's `L_S(f, χ, 1)`** (TRANSCRIPTION, Kato, Astérisque 295 (2004), §6.2, p. 161, verbatim: "For m ⩾ 1
  and for a finite set S of prime numbers such that prime(m) ⊂ S, and for a character χ : (ℤ/m)^× → ℂ^×, let
  L_S(f, χ, s) = Σ_{(n,S)=1} a_nχ(n)n^{−s} = ∏_{ℓ∉S} (1 − a_ℓχ(ℓ)ℓ^{−s} + ε(ℓ)χ²(ℓ)ℓ^{k−1−2s})^{−1}. These zeta
  functions converge absolutely when Re(s) > (k + 1)/2, and are extended as holomorphic functions to the whole
  s-plane."), read at `m = D = 4|h|`, `S = prime(2DN)`, `χ` the quadratic character of `√h`
  (`KatoLS.KatoLSReading`); the `L`-function identity `hLfun` is PROVED from it -/
  hread : ZInQ.Manuscript.RC.Even.KatoLS.KatoLSReading ((katoNodeOfNC K Zl₀).toZetaDataWith zl)
    (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors (4 * (fam.h x).natAbs)
    (cycQuadDirichlet (4 * (fam.h x).natAbs) s hs ((fam.h x : ℤ) : ℚ) hs2)
  /-- the coordinate of the level-`D` specialization -/
  κ : ℚ_[2]
  /-- the shared twist link at the native level-`0` class `Zl.zlocLvlAt |h|` (TRANSCRIPTION, tex
  7211–7212) -/
  hT : katoTwistLinkOf ((katoNodeOfNC K Zl₀).toZetaDataWith zl) (4 * (fam.h x).natAbs)
    ((katoNodeOfNC K Zl₀).zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
      (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    (algebraMap ℚ (AlgebraicClosure ℚ_[2])) (cycQuadChar (4 * (fam.h x).natAbs) s hs ((fam.h x : ℤ) : ℚ) hs2)
    ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ)
  /-- `F_E(0)` -/
  FE0 : ℚ_[2]
  /-- `F_E(0) ≠ 0` (tex 6868) -/
  hFE0 : FE0 ≠ 0
  /-- the uniform bound of `|v₂ F_E(0)|` -/
  hBF : |FE0.valuation| ≤ K.BF
  /-- Milne's Proposition 8.1, constrained form, at the six-term place set (six-term input) -/
  hM : MilneEC2Prop81C (ellE ℓ (fam.h x)) (famS N fam x)
  /-- a generator of `T⁺` (manuscript text, tex 7737) -/
  t₀ : C.Tp
  /-- `T⁺ = ℤ₂ t₀` -/
  ht₀ : Submodule.span ℤ_[2] {t₀} = ⊤
  /-- a basis of `P/P_tors` (manuscript text, tex 7645) -/
  e₁ : C.P
  /-- a basis of `P/P_tors` -/
  e₂ : C.P
  /-- `(e₁, e₂)` spans `P` modulo torsion -/
  hbasis : ∀ v : C.P, ∃ c₁ c₂ : ℤ_[2], v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P
  /-- the determinant form of `P/P_tors` in the basis `(e₁, e₂)` (a choice) -/
  Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2]
  /-- alternating -/
  hDalt : ∀ v, Dv v v = 0
  /-- kills torsion -/
  hDtors : ∀ v w, v ∈ Submodule.torsion ℤ_[2] C.P → Dv v w = 0
  /-- normalized -/
  hDe : Dv e₁ e₂ = 1
  /-- `H¹_glob/tors` is cyclic at corank zero (discharged at the six-term witness by `ellKato_hcyc`) -/
  hcyc : ∃ g : C.M, ∀ y : C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] C.M

/-- **The node of the structure**: `Zl₀` with Kato's native `exp*_f` (`katoNodeOfNC`). -/
abbrev EllKatoCoreNC.Zl {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : KatoZetaDataLoc K.W K.Mk K.Pd :=
  katoNodeOfNC K Kx.Zl₀

section Control

variable {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
/-- **Kato's data node of the family** (a definition): `Zl.toZetaDataWith zl`. -/
abbrev EllKatoCoreNC.Z (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : KatoZetaData K.W K.Mk :=
  P.Zl.toZetaDataWith P.zl

/-- **The `L`-function identity at the minimal model** (PROVED from Kato's `L_S` reading `hread`, the
admissibility `K.hAdm` and the level support `K.hLev`: `KatoLS.katoLFunIdentitySq_of_reading`; the statement of
the former field). -/
theorem EllKatoCoreNC.hLfun (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    ZD.KatoLFunIdentitySq (P.Zl.toZetaDataWith P.zl) (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors
      (4 * (fam.h x).natAbs)
      (cycQuadDirichlet (4 * (fam.h x).natAbs) P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2) (P.F 1) P.csq :=
  ZInQ.Manuscript.RC.Even.KatoLS.katoLFunIdentitySq_of_reading K.hAdm K.hLev (P.Zl.toZetaDataWith P.zl)
    (fam.odd x) (fam.sqfree x) P.s P.hs P.hs2 P.hF P.hcsq P.hm P.hℓh P.hread

/-- **The level of the character**, `D = 4|h|` (a definition). -/
abbrev EllKatoCoreNC.D (_P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : ℕ :=
  4 * (fam.h x).natAbs

/-- `D ∣ 4|h|` (PROVED; `D = 4|h|`). -/
theorem EllKatoCoreNC.hDdvd (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    P.D ∣ 4 * (fam.h x).natAbs :=
  dvd_rfl

/-- **The specialization data of a constituent** (module docstring). -/
structure EllControlDataNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) where
  /-- the module of specialized Kato classes -/
  Y : Type
  /-- its additive structure -/
  [instY : AddCommGroup Y]
  /-- its `ℤ₂`-structure -/
  [modY : Module ℤ_[2] Y]
  /-- the comparison with the six-term global module -/
  sp : Y →ₗ[ℤ_[2]] C.M
  /-- the specialized local class at `2`, read in the six-term local module -/
  locK : Y →ₗ[ℤ_[2]] (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
  /-- part (d1): the global–local square -/
  hd1 : ∀ y : Y, (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
    (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
      (eM (sp y)) = locK y
  /-- the specialized class of the family level -/
  yF : Y
  /-- the specialized class at the conductor -/
  yD : Y
  /-- the specialization of `F_E` -/
  FE : ℤ_[2]
  /-- it is `F_E(0)` -/
  hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0
  /-- the specialized Euler factors -/
  u : ℕ → ℤ_[2]
  /-- their values at the unused primes -/
  hu : ∀ q ∈ unusedPrimes fam.support (fam.h x), ((u q : ℤ_[2]) : ℚ_[2]) =
    (((ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q : ℚ) / q : ℚ) : ℚ_[2])
  /-- the specialized (E.1) -/
  hspec : yF = (∏ q ∈ unusedPrimes fam.support (fam.h x), u q) • yD
  /-- the remaining TRANSCRIPTION (parts (c) and (e)) -/
  hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM (locK yD) = P.κ

attribute [local instance] EllControlDataNC.instY EllControlDataNC.modY
/-- **The constructor** (PROVED): `z := sp (FE • yF)`, `b` a lift of `2z`, `hE1` from the control
data. `h2` (the real `H¹` killed by `2`) holds at the six-term witness (`sixTermHyp_HR1_two_smul`). -/
def EllKatoCoreNC.toConstituent (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (Q : EllControlDataNC P) (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituentNC K fam x invv invR h1 hloc C eM where
  Zl₀ := P.Zl₀
  zl := P.zl
  hDR2 := P.hDR2
  h97 := P.h97
  h66 := P.h66
  hcd6 := P.hcd6
  hdN := P.hdN
  hcN := P.hcN
  hdN' := P.hdN'
  hc2 := P.hc2
  hd2 := P.hd2
  hBs := P.hBs
  hcompat := P.hcompat
  hper := P.hper
  hδ := P.hδ
  heB := P.heB
  s := P.s
  hs := P.hs
  hs2 := P.hs2
  ι := P.ι
  hι := P.hι
  hcdS := P.hcdS
  F := P.F
  hF := P.hF
  csq := P.csq
  m := P.m
  hcsq := P.hcsq
  hm := P.hm
  hℓh := P.hℓh
  hLfun := P.hLfun
  κ := P.κ
  hT := P.hT
  FE0 := P.FE0
  hFE0 := P.hFE0
  hBF := P.hBF
  hM := P.hM
  t₀ := P.t₀
  ht₀ := P.ht₀
  e₁ := P.e₁
  e₂ := P.e₂
  hbasis := P.hbasis
  Dv := P.Dv
  hDalt := P.hDalt
  hDtors := P.hDtors
  hDe := P.hDe
  hcyc := P.hcyc

  z := Q.sp (Q.FE • Q.yF)
  b := Classical.choose (exists_lift_two_of_killed C h2 (Q.sp (Q.FE • Q.yF)))
  hb := Classical.choose_spec (exists_lift_two_of_killed C h2 (Q.sp (Q.FE • Q.yF)))
  hE1 := by
    rw [Q.hd1, Q.hspec, smul_smul, map_smul, map_smul, Algebra.smul_def, PadicInt.algebraMap_apply,
      PadicInt.coe_mul, ← Q.hFE, ← Q.hTr]
    have hprod : (((∏ q ∈ unusedPrimes fam.support (fam.h x), Q.u q : ℤ_[2])) : ℚ_[2]) =
        ∏ q ∈ unusedPrimes fam.support (fam.h x),
          (((ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q : ℚ) / q : ℚ) : ℚ_[2]) := by
      rw [← Finset.prod_congr rfl Q.hu]
      exact map_prod PadicInt.Coe.ringHom _ _
    rw [hprod]
    ring

end Control

end ZInQ.Manuscript.RC.Even.ExpStar

import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteATwist
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituentNT

/-!
# App E: the constituent core from Route A (the v2.10 builder for the period comparison)

The headline's per-constituent core `EllKatoCoreNT` carries two fields that are now derived:

* `hcompat` (the period comparison at the sign of `h`), from Route A at the constituent's own node
  (`EllKatoUniform.routeA_compatAt`), with the uniform factors `K.routeRat`;
* `hread` (Kato's `L_S` reading at `D = 4|h|`), from the universal reading `K.KatoLSReadingAll`
  (`EllKatoUniform.katoLSReading_of_all`).

* `EllKatoCoreNTR`: the fields of `EllKatoCoreNT` other than `hcompat`, `hread`, with the same statements.
* **`EllKatoCoreNTR.toNT`** (a definition): the core, from the reduced data, the leaves `EllFunctionalEquation`,
  `BFHTwistNonvanishing`, `AtkinLiTwistSign`, lane (a)'s `KatoLevelMult`, the universal reading, and the field
  equations `K.rp = K.routeRat true`, `K.rm = K.routeRat false`.
* `EllKatoCoreNTR.toNT_Zl`, `toNT_zl`, `toNT_FE0` (PROVED, by definition): the other fields are the reduced
  data's.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The per-constituent core without `hcompat`, `hread`** (the fields of `EllKatoCoreNT` other than these two,
with the same statements). -/
structure EllKatoCoreNTR (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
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
  zl : (katoNodeOf K Zl₀).ZlocCoord
  /-- Kato §6.3, pp. 161–162 (PRINTED, with TRANSCRIPTION steps) -/
  hDR2 : ZD.KatoDeRhamFacts2 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- Kato, Theorem 9.7, p. 189, at the level `m = 4D′` for the combination `ξ`, on lane (b)'s native
  level-`0` class `Zl.zlocLvlAt D′` (PRINTED, `ξ`-summed instance; lane (e)'s `ZD.KatoThm9_7Lvl`), about
  Kato's `exp*_f`; it reaches `dexp` only through `hT` and part (e) of `hE1` -/
  h97 : ZD.KatoThm9_7Lvl (katoNodeOf K Zl₀)
  /-- Kato, Theorem 6.6, p. 163 (PRINTED, verbatim) -/
  h66 : ZD.KatoThm6_6 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- (K5) for `Z.c`, `Z.ds` (CHOICE conjunct, dischargeable from a (K5) choice: `k5_fields`) -/
  hcd6 : Int.gcd ((((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) * (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ)) 6 = 1
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hdN : Int.gcd (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ) K.W.N = 1
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hcN : (((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) ≡ 1 [ZMOD K.W.N]
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hdN' : (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ) ≡ 1 [ZMOD K.W.N]
  /-- `c² ≠ 1` ((K5): `c > 1`; CHOICE conjunct: `k5_fields`) -/
  hc2 : (((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) ^ 2 ≠ 1
  /-- `d² ≠ 1` ((K5): `d_s > 1`; CHOICE conjunct: `k5_fields`) -/
  hd2 : (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ) ^ 2 ≠ 1
  /-- the smoothing valuations are bounded uniformly (CHOICE conjunct, dischargeable from a (K5)
  choice: `smoothBound_of_K5` gives `2e + 2` for every family, with `e` fixed once; `k5_fields`) -/
  hBs : smoothBound ((katoNodeOf K Zl₀).toZetaDataWith zl).c ((katoNodeOf K Zl₀).toZetaDataWith zl).ds ≤ K.Bs
  /-- the period of `f₀` in the sign-`h` part (TRANSCRIPTION, tex 7128–7146) -/
  hper : ZD.pmPart ((katoNodeOf K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1) (((katoNodeOf K Zl₀).toZetaDataWith zl).perf ((katoNodeOf K Zl₀).toZetaDataWith zl).f₀) =
    ((katoNodeOf K Zl₀).toZetaDataWith zl).Ωper (decide (0 < fam.h x)) • ((1 : ℂ) ⊗ₜ[ℚ] ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)))
  /-- the coordinate of `δ(f, 1, ξ)` in the sign-`h` part (TRANSCRIPTION, tex 7128–7146) -/
  hδ : ZD.pmPart ((katoNodeOf K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD ((katoNodeOf K Zl₀).toZetaDataWith zl)) =
    (K.bε (decide (0 < fam.h x)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)))
  /-- the rational basis vector of the sign-`h` part is nonzero (TRANSCRIPTION) -/
  heB : ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)) ≠ 0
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
  hcdS : Disjoint ((((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) * (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ)).natAbs.primeFactors (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors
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

/-- **The node of the structure**: `Zl₀` with Kato's native `exp*_f` (`katoNodeOf`). -/
abbrev EllKatoCoreNTR.Zl {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoCoreNTR K fam x invv invR h1 hloc C eM) : KatoZetaDataLoc K.W K.Mk K.Pd :=
  katoNodeOf K Kx.Zl₀


section Build

variable {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- **The period comparison at the constituent's sign, from Route A** (PROVED): with the field equations
`K.rp = K.routeRat true`, `K.rm = K.routeRat false`. -/
theorem EllKatoCoreNTR.hcompat (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    ZD.KatoPeriodCompatAt (P.Zl.toZetaDataWith P.zl) L.Ωp L.Ωm K.rp K.rm (fam.h x) := by
  have h := K.routeA_compatAt hFE hBFH hAL hMult hLSA P.Zl P.zl P.hDR2 P.h66 P.hcd6 P.hdN P.hcN P.hdN'
    P.hc2 P.hd2 (fam.h x) (fam.sqfree x).ne_zero P.hper P.hδ P.heB
  rw [hrp, hrm]
  exact h

/-- **Kato's `L_S` reading at the constituent, from the universal reading** (PROVED). -/
theorem EllKatoCoreNTR.hread (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hLSA : K.KatoLSReadingAll) :
    ZInQ.Manuscript.RC.Even.KatoLS.KatoLSReading (P.Zl.toZetaDataWith P.zl)
      (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors (4 * (fam.h x).natAbs)
      (cycQuadDirichlet (4 * (fam.h x).natAbs) P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2) :=
  K.katoLSReading_of_all hLSA P.Zl P.zl (4 * (fam.h x).natAbs) _

/-- **The constituent core from the reduced data and the Route A leaves** (a definition). -/
def EllKatoCoreNTR.toNT (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    EllKatoCoreNT K fam x invv invR h1 hloc C eM where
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
  hcompat := P.hcompat hFE hBFH hAL hMult hLSA hrp hrm
  hread := P.hread hLSA

theorem EllKatoCoreNTR.toNT_Zl (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    (P.toNT hFE hBFH hAL hMult hLSA hrp hrm).Zl = P.Zl :=
  rfl

theorem EllKatoCoreNTR.toNT_zl (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    (P.toNT hFE hBFH hAL hMult hLSA hrp hrm).zl = P.zl :=
  rfl

theorem EllKatoCoreNTR.toNT_FE0 (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    (P.toNT hFE hBFH hAL hMult hLSA hrp hrm).FE0 = P.FE0 :=
  rfl

end Build

end ZInQ.Manuscript.RC.Even.ExpStar

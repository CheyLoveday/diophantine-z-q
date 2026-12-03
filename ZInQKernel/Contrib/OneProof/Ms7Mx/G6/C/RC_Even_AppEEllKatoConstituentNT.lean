import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituentNT
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlSkeleton

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituentNT` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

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
/-- **The per-constituent data without `z`, `b`, `hb`, `hE1`, `κ`, `hT`**: the fields of `EllKatoCoreNC` other
than `κ`, `hT`, with the same statements. -/
structure EllKatoCoreNTNC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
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
abbrev EllKatoCoreNTNC.Zl {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoCoreNTNC K fam x invv invR h1 hloc C eM) : KatoZetaDataLoc K.W K.Mk K.Pd :=
  katoNodeOfNC K Kx.Zl₀

section Full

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
namespace EllKatoCoreNTNC

/-- **The coordinate** (a definition): lane (b)'s `katoHTCoord` at the node, `D = 4|h|`, the native class
`Zl.zlocLvlAt |h|` and `√h = s`. -/
abbrev κCoord (Pn : EllKatoCoreNTNC K fam x invv invR h1 hloc C eM) : ℚ_[2] :=
  katoHTCoord (Pn.Zl.toZetaDataWith Pn.zl) Pn.hDR2 (4 * (fam.h x).natAbs)
    (Pn.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
      (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    Pn.s Pn.hs ((fam.h x : ℤ) : ℚ) Pn.hs2

/-- **The twist link at the coordinate** (PROVED, lane (b)'s `katoHT_of_coord`): the former field `hT`. -/
theorem hT_coord (Pn : EllKatoCoreNTNC K fam x invv invR h1 hloc C eM) :
    katoTwistLinkOf (Pn.Zl.toZetaDataWith Pn.zl) (4 * (fam.h x).natAbs)
      (Pn.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
        (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
      (algebraMap ℚ (AlgebraicClosure ℚ_[2]))
      (cycQuadChar (4 * (fam.h x).natAbs) Pn.s Pn.hs ((fam.h x : ℤ) : ℚ) Pn.hs2)
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] Pn.s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) Pn.κCoord) :=
  katoHT_of_coord _ Pn.hDR2 _ _ Pn.s Pn.hs _ Pn.hs2

/-- **The full core** (a definition): `κ := κCoord`, `hT := hT_coord`. -/
def toFull (Pn : EllKatoCoreNTNC K fam x invv invR h1 hloc C eM) :
    EllKatoCoreNC K fam x invv invR h1 hloc C eM where
  Zl₀ := Pn.Zl₀
  zl := Pn.zl
  hDR2 := Pn.hDR2
  h97 := Pn.h97
  h66 := Pn.h66
  hcd6 := Pn.hcd6
  hdN := Pn.hdN
  hcN := Pn.hcN
  hdN' := Pn.hdN'
  hc2 := Pn.hc2
  hd2 := Pn.hd2
  hBs := Pn.hBs
  hcompat := Pn.hcompat
  hper := Pn.hper
  hδ := Pn.hδ
  heB := Pn.heB
  s := Pn.s
  hs := Pn.hs
  hs2 := Pn.hs2
  ι := Pn.ι
  hι := Pn.hι
  hcdS := Pn.hcdS
  F := Pn.F
  hF := Pn.hF
  csq := Pn.csq
  m := Pn.m
  hcsq := Pn.hcsq
  hm := Pn.hm
  hℓh := Pn.hℓh
  hread := Pn.hread
  FE0 := Pn.FE0
  hFE0 := Pn.hFE0
  hBF := Pn.hBF
  hM := Pn.hM
  t₀ := Pn.t₀
  ht₀ := Pn.ht₀
  e₁ := Pn.e₁
  e₂ := Pn.e₂
  hbasis := Pn.hbasis
  Dv := Pn.Dv
  hDalt := Pn.hDalt
  hDtors := Pn.hDtors
  hDe := Pn.hDe
  hcyc := Pn.hcyc
  κ := Pn.κCoord
  hT := Pn.hT_coord

/-- **Forgetting `κ`, `hT`** (a definition). -/
def ofFull (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    EllKatoCoreNTNC K fam x invv invR h1 hloc C eM where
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
  hread := P.hread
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

/-- `κ` of a full core is the coordinate of its other fields (PROVED, lane (b)'s `katoHTCoord_unique`). -/
theorem κ_eq_κCoord (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    P.κ = (ofFull P).κCoord :=
  katoHTCoord_unique _ P.hDR2 _ _ P.s P.hs _ P.hs2 P.κ P.hT

/-- `toFull ∘ ofFull = id` (PROVED: `κ` is determined, `κ_eq_κCoord`). -/
theorem toFull_ofFull (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    (ofFull P).toFull = P := by
  have hκ : P.κ = (ofFull P).κCoord := κ_eq_κCoord P
  cases P
  dsimp only [toFull, ofFull, κCoord] at hκ ⊢
  congr 1
  exact hκ.symm

end EllKatoCoreNTNC

end Full

end ZInQ.Manuscript.RC.Even.ExpStar

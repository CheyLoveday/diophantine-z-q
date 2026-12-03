import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoChoices
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoRouteAWire

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoChoices` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

open scoped TensorProduct
noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

section Reduced

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- The per-constituent Kato data without the elementary witnesses constructed in this file. The
smoothing integers of the node have the shape `K5Shape` with exponent `e`, the uniform bound `Bs`
equals `2 (e + 1)`, and the continuation of the twisted `L`-function is stated as an existence
statement. All other fields are those of `EllKatoCoreNTRNC`, with the same statements. -/
structure EllKatoCoreKatoNC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) [(ellE ℓ (fam.h x)).IsElliptic]
    (invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS)
    (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
    (C : CentralLengthGalois)
    (eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L) where
  /-- Kato's native data node of the family -/
  Zl₀ : KatoZetaDataLocPre K.W K.Mk K.Pd
  /-- the per-coordinate local classes -/
  zl : (katoNodeOfNC K Zl₀).ZlocCoord
  /-- Kato §6.3, pp. 161–162 -/
  hDR2 : ZD.KatoDeRhamFacts2 ((katoNodeOfNC K Zl₀).toZetaDataWith zl)
  /-- Kato, Theorem 9.7, p. 189, at the level `m = 4D′` -/
  h97 : ZD.KatoThm9_7Lvl (katoNodeOfNC K Zl₀)
  /-- Kato, Theorem 6.6, p. 163 -/
  h66 : ZD.KatoThm6_6 ((katoNodeOfNC K Zl₀).toZetaDataWith zl)
  /-- the exponent of the smoothing integers -/
  e : ℕ
  /-- the smoothing integers of the node have the shape `K5Shape` -/
  hK5 : K5Shape K.W.N (familyF fam) e ((katoNodeOfNC K Zl₀).toZetaDataWith zl).c
    ((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds
  /-- the uniform bound is `2 (e + 1)` -/
  hBsK : K.Bs = 2 * ((e : ℤ) + 1)
  /-- the period component (as in `EllKatoCoreNTRNC.hper`) -/
  hper : (ZD.pmPart ((katoNodeOfNC K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1))
      (((katoNodeOfNC K Zl₀).toZetaDataWith zl).perf ((katoNodeOfNC K Zl₀).toZetaDataWith zl).f₀) =
    ((katoNodeOfNC K Zl₀).toZetaDataWith zl).Ωper (decide (0 < fam.h x)) •
      1 ⊗ₜ[ℚ] ((katoNodeOfNC K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x))
  /-- the `δ` component (as in `EllKatoCoreNTRNC.hδ`) -/
  hδ : (ZD.pmPart ((katoNodeOfNC K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1))
      (1 ⊗ₜ[ℚ] deltaXiZD ((katoNodeOfNC K Zl₀).toZetaDataWith zl)) =
    ↑(K.bε (decide (0 < fam.h x))) •
      1 ⊗ₜ[ℚ] ((katoNodeOfNC K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x))
  /-- the eigenvector is nonzero -/
  heB : ((katoNodeOfNC K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)) ≠ 0
  /-- the twisted `L`-function has an entire continuation (an existence statement) -/
  hF : ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) ↑(fam.h x)) F
  /-- the constant term -/
  FE0 : ℚ_[2]
  /-- the constant term is nonzero -/
  hFE0 : FE0 ≠ 0
  /-- the constant term is bounded -/
  hBF : |FE0.valuation| ≤ K.BF
  /-- a generator of `C.Tp` -/
  t₀ : C.Tp
  /-- `t₀` generates -/
  ht₀ : ℤ_[2] ∙ t₀ = ⊤
  /-- first basis vector of `C.P` modulo torsion -/
  e₁ : C.P
  /-- second basis vector of `C.P` modulo torsion -/
  e₂ : C.P
  /-- `e₁, e₂` span modulo torsion -/
  hbasis : ∀ (v : C.P), ∃ (c₁ : ℤ_[2]) (c₂ : ℤ_[2]),
    v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P
  /-- the alternating form -/
  Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2]
  /-- `Dv` is alternating -/
  hDalt : ∀ (v : C.P), (Dv v) v = 0
  /-- `Dv` kills torsion in the first slot -/
  hDtors : ∀ (v w : C.P), v ∈ Submodule.torsion ℤ_[2] C.P → (Dv v) w = 0
  /-- `Dv e₁ e₂ = 1` -/
  hDe : (Dv e₁) e₂ = 1
  /-- `C.M` is cyclic modulo torsion -/
  hcyc : ∃ (g : C.M), ∀ (y : C.M), ∃ (c : ℤ_[2]), y - c • g ∈ Submodule.torsion ℤ_[2] C.M

variable {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal} {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
/-- The full constituent structure, from the reduced one and the leaf `MilneEC2Prop81All`. -/
def EllKatoCoreNTRNC.ofKato (P : EllKatoCoreKatoNC K fam x invv invR h1 hloc C eM)
    (hM81 : MilneEC2Prop81All) : EllKatoCoreNTRNC K fam x invv invR h1 hloc C eM :=
  let hcd := k5_fields (D := 4 * (fam.h x).natAbs) (hpar := fam.h x) P.hK5 P.hBsK
    (dvd_refl _) (natAbs_dvd_familyF fam x)
  let hS := gaussSqrt_exists_cyclotomicField (fam.odd x) (fam.sqfree x)
  let hI := ZD.routeA_exists_iota (4 * (fam.h x).natAbs)
  let hQ := exists_csq_m hℓ (fam.sqfree x).ne_zero
  { Zl₀ := P.Zl₀
    zl := P.zl
    hDR2 := P.hDR2
    h97 := P.h97
    h66 := P.h66
    hcd6 := hcd.1
    hdN := hcd.2.1
    hcN := hcd.2.2.1
    hdN' := hcd.2.2.2.1
    hc2 := hcd.2.2.2.2.1
    hd2 := hcd.2.2.2.2.2.1
    hBs := hcd.2.2.2.2.2.2.1
    hper := P.hper
    hδ := P.hδ
    heB := P.heB
    s := hS.choose
    hs := hS.choose_spec.1
    hs2 := hS.choose_spec.2
    ι := hI.choose
    hι := hI.choose_spec
    hcdS := hcd.2.2.2.2.2.2.2
    F := P.hF.choose
    hF := P.hF.choose_spec
    csq := hQ.choose
    m := hQ.choose_spec.choose
    hcsq := hQ.choose_spec.choose_spec.1
    hm := hQ.choose_spec.choose_spec.2.1
    hℓh := hQ.choose_spec.choose_spec.2.2
    FE0 := P.FE0
    hFE0 := P.hFE0
    hBF := P.hBF
    hM := hM81 _ _
    t₀ := P.t₀
    ht₀ := P.ht₀
    e₁ := P.e₁
    e₂ := P.e₂
    hbasis := P.hbasis
    Dv := P.Dv
    hDalt := P.hDalt
    hDtors := P.hDtors
    hDe := P.hDe
    hcyc := P.hcyc }

end Reduced

end ZInQ.Manuscript.RC.Even.ExpStar

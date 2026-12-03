import ZInQKernel.Contrib.OneProof.RC.Even.AppEP9bParts
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoChoices
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV25

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEP9bParts` (generated): its declarations over the central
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
section V214

/-- **The uniform Kato data of `E_ℓ`, version 2.14**, over a given newform representation `W`. The
fields of `EllKatoUniformNC` other than `W`, the level support `hLev` and the twist naturality `hres`,
except that the choice `hxi` is replaced by Kato's per-sign matrices `α^±` with
`δ(f, 1, α^±)^± ≠ 0` (Kato, Astérisque 295, proof of Prop. 13.7, p. 227: "for some α ∈ SL₂(ℤ) and some
integer j such that 1 ⩽ j ⩽ k − 1, we have δ(f, j, α)^± ≠ 0", here `k = 2`, `j = 1`) and the pin
`ξ = [α^+] + n [α^-]` of the period datum's `ξ`. -/
structure EllKatoUniformV214NC (ℓ N : ℕ) (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) [(Ecurve ℓ).IsElliptic]
    (L : CentralNormalizationNC (Ecurve ℓ)) (cE : ℕ) (W : KatoNewformRep (Ecurve ℓ)) where
  /-- the period and de Rham datum of the newform -/
  PdDR : KatoPeriodDatumDR W
  /-- the admissibility of `ℓ` -/
  hAdm : Adm ℓ
  /-- the tower level of Kato's data node -/
  Mk : ℕ
  [hMk : NeZero Mk]
  /-- the rational factor of `Ω^+` -/
  rp : ℚ
  /-- the rational factor of `Ω^-` -/
  rm : ℚ
  /-- the coordinates `b_ε` of `δ(f, 1, ξ)` -/
  bε : Bool → ℚ
  /-- Kato's matrix for the sign `+` -/
  αp : Matrix.SpecialLinearGroup (Fin 2) ℤ
  /-- Kato's matrix for the sign `-` -/
  αm : Matrix.SpecialLinearGroup (Fin 2) ℤ
  /-- `δ(f, 1, α^+)^+ ≠ 0` (Kato, proof of Prop. 13.7, p. 227) -/
  hαp : KatoPeriodDatum.pdPmPart PdDR.toKatoPeriodDatum 1 ((1 : ℂ) ⊗ₜ[ℚ] PdDR.δ αp) ≠ 0
  /-- `δ(f, 1, α^-)^- ≠ 0` (Kato, proof of Prop. 13.7, p. 227) -/
  hαm : KatoPeriodDatum.pdPmPart PdDR.toKatoPeriodDatum (-1) ((1 : ℂ) ⊗ₜ[ℚ] PdDR.δ αm) ≠ 0
  /-- the pin of `ξ` -/
  hξ : PdDR.ξ = KatoPeriodDatum.xiComb PdDR.toKatoPeriodDatum αp αm
    (KatoPeriodDatum.xiN PdDR.toKatoPeriodDatum αp αm)
  /-- a bound for `|v₂ F_E(0)|` -/
  BF : ℤ
  /-- a bound for the smoothing valuations -/
  Bs : ℤ
  /-- the local data at `2` of every odd twist -/
  loc2 : ∀ (h : ℤ) (hh : Odd h), EllLocalTwoII5 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh)

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- The uniform data of `EllKatoUniformNC` over `W`, with the nonvanishing of the sign parts of
`δ(f, 1, ξ)` derived from Kato's per-sign matrices (`KatoPeriodDatum.hxi_of_pin`), given the level
support of `W` and the twist naturality of the local data at `2`. -/
def EllKatoUniformV214NC.toUniform {W : KatoNewformRep (Ecurve ℓ)}
    (K₀ : EllKatoUniformV214NC ℓ N hℓ hNp L cE W) (hLev : ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W)
    (hres : ExpStarCurveIsoNaturalII5 (fun _ hh => ellE_isElliptic_of_odd hℓ hh) K₀.loc2) :
    EllKatoUniformNC ℓ N hℓ hNp L cE where
  W := W
  PdDR := K₀.PdDR
  hLev := hLev
  hAdm := K₀.hAdm
  Mk := K₀.Mk
  hMk := K₀.hMk
  rp := K₀.rp
  rm := K₀.rm
  bε := K₀.bε
  hxi := KatoPeriodDatum.hxi_of_pin K₀.PdDR.toKatoPeriodDatum K₀.αp K₀.αm K₀.hαp K₀.hαm K₀.hξ
  BF := K₀.BF
  Bs := K₀.Bs
  loc2 := K₀.loc2
  hres := hres

end V214

section CoreV214

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- **The per-constituent Kato data, version 2.14**: the fields of `EllKatoCoreKatoNC` that are
Kato's statements about the node (de Rham facts, Theorem 6.6) and the smoothing exponent. Theorem 9.7
at the level, the period components, the continuation of the twisted `L`-function, the constant term
and the central bases are supplied to `EllKatoCoreNTRNC.ofV214`. -/
structure EllKatoCoreV214NC (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) where
  /-- Kato's native data node of the family -/
  Zl₀ : KatoZetaDataLocPre K.W K.Mk K.Pd
  /-- the per-coordinate local classes -/
  zl : (katoNodeOfNC K Zl₀).ZlocCoord
  /-- Kato §6.3, pp. 161–162 -/
  hDR2 : ZD.KatoDeRhamFacts2 ((katoNodeOfNC K Zl₀).toZetaDataWith zl)
  /-- Kato, Theorem 6.6, p. 163 -/
  h66 : ZD.KatoThm6_6 ((katoNodeOfNC K Zl₀).toZetaDataWith zl)
  /-- the exponent of the smoothing integers -/
  e : ℕ
  /-- the smoothing integers of the node have the shape `K5Shape` -/
  hK5 : K5Shape K.W.N (familyF fam) e ((katoNodeOfNC K Zl₀).toZetaDataWith zl).c
    ((katoNodeOfNC K Zl₀).toZetaDataWith zl).ds
  /-- the uniform bound is `2 (e + 1)` -/
  hBsK : K.Bs = 2 * ((e : ℤ) + 1)

variable {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal} {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
/-- **The full constituent structure** from the version 2.14 data: the period components from the
pins of `e_B`, `Ω`, `b_ε` (`constituent_hper_hδ_heB`), the continuation of the twisted `L`-function,
Kato's Theorem 9.7 at the level, the constant term with its bound, and the central bases `hB` (the
conclusion of `centralLength_bases`), through `EllKatoCoreNTRNC.ofKato`. -/
def EllKatoCoreNTRNC.ofV214 (P : EllKatoCoreV214NC K fam x) (hM81 : MilneEC2Prop81All)
    (hF : ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) ↑(fam.h x)) F)
    (hEB : K.Pd.eB = KatoPeriodDatum.ebDef K.Pd) (hΩ : K.Pd.Ωper = KatoPeriodDatum.ΩperDef K.Pd)
    (hbε : K.bε = KatoPeriodDatum.bεDef K.Pd) (h97 : ZD.KatoThm9_7Lvl (katoNodeOfNC K P.Zl₀))
    (FE0 : ℚ_[2]) (hFE0 : FE0 ≠ 0) (hBF : |FE0.valuation| ≤ K.BF)
    (hB : (∃ t₀ : C.Tp, ℤ_[2] ∙ t₀ = ⊤) ∧
      (∃ e₁ e₂ : C.P, (∀ v : C.P, ∃ c₁ c₂ : ℤ_[2],
          v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P) ∧
        ∃ Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2], (∀ v, Dv v v = 0) ∧
          (∀ v w, v ∈ Submodule.torsion ℤ_[2] C.P → Dv v w = 0) ∧ Dv e₁ e₂ = 1) ∧
      (∃ g : C.M, ∀ y : C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] C.M)) :
    EllKatoCoreNTRNC K fam x invv invR h1 hloc C eM :=
  let hS := constituent_hper_hδ_heB (katoNodeOfNC K P.Zl₀) P.zl P.hDR2 hEB hΩ K.bε hbε (fam.h x)
  EllKatoCoreNTRNC.ofKato
    { Zl₀ := P.Zl₀
      zl := P.zl
      hDR2 := P.hDR2
      h97 := h97
      h66 := P.h66
      e := P.e
      hK5 := P.hK5
      hBsK := P.hBsK
      hper := hS.1
      hδ := hS.2.1
      heB := hS.2.2
      hF := hF
      FE0 := FE0
      hFE0 := hFE0
      hBF := hBF
      t₀ := hB.1.choose
      ht₀ := hB.1.choose_spec
      e₁ := hB.2.1.choose
      e₂ := hB.2.1.choose_spec.choose
      hbasis := hB.2.1.choose_spec.choose_spec.1
      Dv := hB.2.1.choose_spec.choose_spec.2.choose
      hDalt := hB.2.1.choose_spec.choose_spec.2.choose_spec.1
      hDtors := hB.2.1.choose_spec.choose_spec.2.choose_spec.2.1
      hDe := hB.2.1.choose_spec.choose_spec.2.choose_spec.2.2
      hcyc := hB.2.2 } hM81

end CoreV214

end ZInQ.Manuscript.RC.Even.ExpStar

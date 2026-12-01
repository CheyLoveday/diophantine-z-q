import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoChoices
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoXiComb
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Assembly
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoFieldConj
import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeLoc2
import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBad

/-!
# Appendix E, version 2.14: reduced Kato data and the cone series

Parts of the v2.14 headline that are independent of the assembly chain.

* `EllKatoUniformV214 ℓ N hℓ hNp L cE W`: the uniform Kato data over a given newform representation
  `W`, with the choice `hxi` of `EllKatoUniform` replaced by Kato's per-sign matrices `α^±`
  (Kato, Astérisque 295, proof of Prop. 13.7, p. 227, at `k = 2`, `j = 1`) and the definitional
  pin `hξ` of `ξ`, and without the level support and the twist naturality of the local data at `2`;
  `EllKatoUniformV214.toUniform` derives `hxi` (`KatoPeriodDatum.hxi_of_pin`) and takes the other two.
* `constituent_hper_hδ_heB`: the period, `δ` and eigenvector components of a node over the period
  datum, under the definitional pins of `e_B`, `Ω` and `b_ε` (`ebDef`, `ΩperDef`, `bεDef`).
* `EllKatoCoreV214`: the per-constituent Kato data without the components derived elsewhere (Kato's
  Theorem 9.7 at the level, the period components, the continuation of the twisted `L`-function, the
  constant term and the central bases), and `EllKatoCoreNTR.ofV214`, which builds the full structure
  from it.
* `EllKatoKd Z` and `ellKatoNorm_of_Kd`: Kato's element family at the generic point, its link with
  the world's elements and Kato's Prop. 8.12 for the field conjugation family (`katoFieldConj`),
  bundled; `KatoNorm812c Z` follows given the compatibility `KatoFrobCompat` of that family.
* `ellConeF₂`, `ellConeFbad`: the power series of the local bound at `2` and of the bad-prime bound
  (chosen from `ellCone_loc2_bound` and `ConeBad.ellCone_bad_bound`).
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

section V214

/-- **The uniform Kato data of `E_ℓ`, version 2.14**, over a given newform representation `W`. The
fields of `EllKatoUniform` other than `W`, the level support `hLev` and the twist naturality `hres`,
except that the choice `hxi` is replaced by Kato's per-sign matrices `α^±` with
`δ(f, 1, α^±)^± ≠ 0` (Kato, Astérisque 295, proof of Prop. 13.7, p. 227: "for some α ∈ SL₂(ℤ) and some
integer j such that 1 ⩽ j ⩽ k − 1, we have δ(f, j, α)^± ≠ 0", here `k = 2`, `j = 1`) and the pin
`ξ = [α^+] + n [α^-]` of the period datum's `ξ`. -/
structure EllKatoUniformV214 (ℓ N : ℕ) (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) [(Ecurve ℓ).IsElliptic]
    (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ) (W : KatoNewformRep (Ecurve ℓ)) where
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
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- The uniform data of `EllKatoUniform` over `W`, with the nonvanishing of the sign parts of
`δ(f, 1, ξ)` derived from Kato's per-sign matrices (`KatoPeriodDatum.hxi_of_pin`), given the level
support of `W` and the twist naturality of the local data at `2`. -/
def EllKatoUniformV214.toUniform {W : KatoNewformRep (Ecurve ℓ)}
    (K₀ : EllKatoUniformV214 ℓ N hℓ hNp L cE W) (hLev : ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W)
    (hres : ExpStarCurveIsoNaturalII5 (fun _ hh => ellE_isElliptic_of_odd hℓ hh) K₀.loc2) :
    EllKatoUniform ℓ N hℓ hNp L cE where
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

section Components

open ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatum in
/-- **The period, `δ` and eigenvector components of a node** over the period datum `Pd`, under the
pins `e_B = ebDef Pd`, `Ω = ΩperDef Pd` and `b_ε = bεDef Pd`, from Kato's de Rham facts of the node. -/
theorem constituent_hper_hδ_heB {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}
    {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W} (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord)
    (h2 : ZD.KatoDeRhamFacts2 (Zl.toZetaDataWith zl))
    (heB : Pd.eB = ebDef Pd) (hΩ : Pd.Ωper = ΩperDef Pd) (bε : Bool → ℚ) (hb : bε = bεDef Pd) (h : ℤ) :
    ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
        ((Zl.toZetaDataWith zl).perf (Zl.toZetaDataWith zl).f₀) =
      (Zl.toZetaDataWith zl).Ωper (decide (0 < h)) •
        ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))) ∧
    ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
        ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (Zl.toZetaDataWith zl)) =
      (bε (decide (0 < h)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))) ∧
    (Zl.toZetaDataWith zl).eB (decide (0 < h)) ≠ 0 := by
  have h2' := pdDeRhamFacts2_of_toZetaDataWith Zl zl h2
  have eΩ : (Zl.toZetaDataWith zl).Ωper = Pd.Ωper := rfl
  have eB : (Zl.toZetaDataWith zl).eB = Pd.eB := rfl
  rw [eΩ, eB, heB, hΩ, hb]
  exact ⟨hper_def_sign Pd h2' (0 < h), hδ_def_sign Pd h2' (0 < h), ebDef_ne_zero_sign Pd h2' (0 < h)⟩

end Components

section CoreV214

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The per-constituent Kato data, version 2.14**: the fields of `EllKatoCoreKato` that are
Kato's statements about the node (de Rham facts, Theorem 6.6) and the smoothing exponent. Theorem 9.7
at the level, the period components, the continuation of the twisted `L`-function, the constant term
and the central bases are supplied to `EllKatoCoreNTR.ofV214`. -/
structure EllKatoCoreV214 (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) where
  /-- Kato's native data node of the family -/
  Zl₀ : KatoZetaDataLocPre K.W K.Mk K.Pd
  /-- the per-coordinate local classes -/
  zl : (katoNodeOf K Zl₀).ZlocCoord
  /-- Kato §6.3, pp. 161–162 -/
  hDR2 : ZD.KatoDeRhamFacts2 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- Kato, Theorem 6.6, p. 163 -/
  h66 : ZD.KatoThm6_6 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- the exponent of the smoothing integers -/
  e : ℕ
  /-- the smoothing integers of the node have the shape `K5Shape` -/
  hK5 : K5Shape K.W.N (familyF fam) e ((katoNodeOf K Zl₀).toZetaDataWith zl).c
    ((katoNodeOf K Zl₀).toZetaDataWith zl).ds
  /-- the uniform bound is `2 (e + 1)` -/
  hBsK : K.Bs = 2 * ((e : ℤ) + 1)

variable {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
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
conclusion of `centralLength_bases`), through `EllKatoCoreNTR.ofKato`. -/
def EllKatoCoreNTR.ofV214 (P : EllKatoCoreV214 K fam x) (hM81 : MilneEC2Prop81All)
    (hF : ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) ↑(fam.h x)) F)
    (hEB : K.Pd.eB = KatoPeriodDatum.ebDef K.Pd) (hΩ : K.Pd.Ωper = KatoPeriodDatum.ΩperDef K.Pd)
    (hbε : K.bε = KatoPeriodDatum.bεDef K.Pd) (h97 : ZD.KatoThm9_7Lvl (katoNodeOf K P.Zl₀))
    (FE0 : ℚ_[2]) (hFE0 : FE0 ≠ 0) (hBF : |FE0.valuation| ≤ K.BF)
    (hB : (∃ t₀ : C.Tp, ℤ_[2] ∙ t₀ = ⊤) ∧
      (∃ e₁ e₂ : C.P, (∀ v : C.P, ∃ c₁ c₂ : ℤ_[2],
          v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P) ∧
        ∃ Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2], (∀ v, Dv v v = 0) ∧
          (∀ v w, v ∈ Submodule.torsion ℤ_[2] C.P → Dv v w = 0) ∧ Dv e₁ e₂ = 1) ∧
      (∃ g : C.M, ∀ y : C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] C.M)) :
    EllKatoCoreNTR K fam x invv invR h1 hloc C eM :=
  let hS := constituent_hper_hδ_heB (katoNodeOf K P.Zl₀) P.zl P.hDR2 hEB hΩ K.bε hbε (fam.h x)
  EllKatoCoreNTR.ofKato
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

/-- The node of `EllKatoCoreNTR.ofV214` is that of the version 2.14 data (by definition). -/
theorem EllKatoCoreNTR.ofV214_Zl₀ (P : EllKatoCoreV214 K fam x) (hM81 : MilneEC2Prop81All)
    (hF : ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) ↑(fam.h x)) F)
    (hEB : K.Pd.eB = KatoPeriodDatum.ebDef K.Pd) (hΩ : K.Pd.Ωper = KatoPeriodDatum.ΩperDef K.Pd)
    (hbε : K.bε = KatoPeriodDatum.bεDef K.Pd) (h97 : ZD.KatoThm9_7Lvl (katoNodeOf K P.Zl₀))
    (FE0 : ℚ_[2]) (hFE0 : FE0 ≠ 0) (hBF : |FE0.valuation| ≤ K.BF)
    (hB : (∃ t₀ : C.Tp, ℤ_[2] ∙ t₀ = ⊤) ∧
      (∃ e₁ e₂ : C.P, (∀ v : C.P, ∃ c₁ c₂ : ℤ_[2],
          v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P) ∧
        ∃ Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2], (∀ v, Dv v v = 0) ∧
          (∀ v w, v ∈ Submodule.torsion ℤ_[2] C.P → Dv v w = 0) ∧ Dv e₁ e₂ = 1) ∧
      (∃ g : C.M, ∀ y : C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] C.M)) :
    (EllKatoCoreNTR.ofV214 (invv := invv) (invR := invR) (h1 := h1) (hloc := hloc) (eM := eM)
      P hM81 hF hEB hΩ hbε h97 FE0 hFE0 hBF hB).Zl₀ = P.Zl₀ :=
  rfl

end CoreV214

end ZInQ.Manuscript.RC.Even.ExpStar

namespace ZInQ.Manuscript.RC.KatoSupport

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

section Kd

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E'}
  {M : ℕ} [NeZero M]

/-- **Kato's elements at the generic point** for a data node `Z`: the family `zK D n` in Kato's
ring-level cohomology, its link `hzK` with the world's elements, and Kato's Prop. 8.12 at the generic
point `hPK` for the field conjugation family `katoFieldConj`. -/
structure EllKatoKd (Z : KatoZetaData W M) where
  /-- Kato's element family -/
  zK : ∀ (D : ℕ+) (n : ℕ),
    katoH1Kato (katoCycF (2 ^ (n + 2) * (D : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L)
  /-- the link with the world's elements -/
  hzK : ∀ (D : ℕ+) (hodd : Odd (D : ℕ)) (n k : ℕ),
    katoWorldToKato (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) M D hodd n k
        (katoZSHComp (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) M (Z.z D) n k) =
      katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L)
        (zK D n) k
  /-- Kato's Prop. 8.12 at the generic point -/
  hPK : ∀ (D D' : ℕ+) (h : (D : ℕ) ∣ D'), Odd (D' : ℕ) → (D' : ℕ).Coprime (Z.c * Z.ds) →
    ∀ n k : ℕ,
      letI := katoCycAlg n h
      haveI := katoCycAlg_tower n h
      haveI : Normal (katoCycF (2 ^ (n + 2) * (D : ℕ))) (katoCycF (2 ^ (n + 2) * (D' : ℕ))) :=
        Normal.tower_top_of_normal ℚ _ _
      katoFieldCor (katoCycF (2 ^ (n + 2) * (D : ℕ))) (katoCycF (2 ^ (n + 2) * (D' : ℕ)))
          (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) k
          (katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D' : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L)
            (katoL1Cont Z.L) (zK D' n) k) =
        katoEulerFProd (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L)
          (katoFieldConj (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L)) D n k W.a
          (katoNewPrimes W D D')
          (katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L)
            (katoL1Cont Z.L) (zK D n) k)

/-- **`KatoNorm812c` from Kato's elements** (`katoNorm812c_of_kato` with the field conjugation family),
given the compatibility `KatoFrobCompat` of `katoFieldConj`. -/
theorem ellKatoNorm_of_Kd (Z : KatoZetaData W M) (hN : W.N ≠ 0)
    (hC4 : ∀ (D : ℕ+) (hodd : Odd (D : ℕ)),
      KatoFrobCompat (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) M D hodd
        (katoFieldConj (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L)))
    (Kd : EllKatoKd Z) : KatoNorm812c Z :=
  katoNorm812c_of_kato Z hN (katoFieldConj (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L)) hC4 Kd.zK
    Kd.hzK Kd.hPK

end Kd

end ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.Even.LocDual

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even.LocQuad

section Cone

attribute [local instance] katoGLTop katoGLDiscrete katoK16Ell_isElliptic katoK16EllM_neZero

/-- The power series of the local bound at `2` (chosen from `ellCone_loc2_bound`). -/
def ellConeF₂ (ℓ : ℕ) [NeZero ℓ] (N : ℕ) (hND : NSWDualQ2) (hM81 : MilneEC2Prop81All)
    (hM2 : MilneADT_I_3_3 2)
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n →
      WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n) : PowerSeries ℤ_[2] :=
  (ellCone_loc2_bound ℓ N hND hM81 hM2 hWP).choose

/-- The power series of the bad-prime bound (chosen from `ConeBad.ellCone_bad_bound`). -/
def ellConeFbad (ℓ : ℕ) [NeZero ℓ] (N : ℕ)
    (hpr : ∀ p : Nat.Primes, ZInQ.Contrib.GaloisPT.MilneADT_I_3_3_printed ↑p)
    (h83 : ZInQ.Manuscript.RC.Even.MilneEC2Prop83C (ZInQ.Manuscript.RC.Even.ecurveZ ℓ)
      (ZInQ.Manuscript.RC.Even.ellBadSet ℓ)) : PowerSeries ℤ_[2] :=
  (ZInQ.Manuscript.RC.Even.ConeBad.ellCone_bad_bound ℓ N hpr h83).choose

end Cone

end ZInQ.Manuscript.RC.Even.LocDual

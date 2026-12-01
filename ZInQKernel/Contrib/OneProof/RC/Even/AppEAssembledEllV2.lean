import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV11
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwoTermDetFree
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5V2
import ZInQKernel.Contrib.OneProof.RC.Even.EllE1NoCMPrinted

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 2.0)

`evenScalar32_Ecurve_v2` states (3.2) for `E_ℓ`. Compared with version 1.4:
* each family carries one native Kato node `(Zl, zl)` with `Z := Zl.toZetaDataWith zl`;
* at every corank-zero constituent, the Kato constituent is CONSTRUCTED by the control constructor from a Kato core
  `P` carrying the same node: the retained class `z` is DEFINED as the specialization of Kato's Iwasawa class, and the
  control square, the `z`/`b` identification and the Euler-factor evaluation are proved there. The lift `b` of `2z` is
  given (a consumer only reads it through `a ∧ b`), so it stays existential;
* the inputs of the control step are the étale–Galois exactness (per family level), the comparison bijections (per
  constituent) and the dual-exponential identification `hTr`;
* the square-class naturality of the uniform data is derived from the curve-isomorphism naturality of the dual
  exponential (the uniform structure's field), and the local data at `2` is Bloch–Kato leaf data;
* "`E₁` has no CM" is derived from the printed potentially-good-reduction statement at `3`;
* the conductor hypothesis `N.primeFactors ⊆ (6ℓ).primeFactors` is added (the consumer's pin `N = 3ℓ` satisfies it).
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc katoELAtPrimeAlgebra

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

/-- Kato's norm relation transported along an equality of native nodes (PROVED). -/
theorem norm812c_of_tie {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
    {Pd : KatoPeriodDatum W} {Zl Zl' : KatoZetaDataLoc W M Pd} {zl : Zl.ZlocCoord} {zl' : Zl'.ZlocCoord}
    (h : (⟨Zl', zl'⟩ : Σ Z' : KatoZetaDataLoc W M Pd, Z'.ZlocCoord) = ⟨Zl, zl⟩)
    (hP : KatoNorm812c (Zl.toZetaDataWith zl)) : KatoNorm812c (Zl'.toZetaDataWith zl') := by
  cases h
  exact hP

/-- The (K5) shape transported along an equality of native nodes (PROVED). -/
theorem k5Shape_of_tie {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
    {Pd : KatoPeriodDatum W} {Zl Zl' : KatoZetaDataLoc W M Pd} {zl : Zl.ZlocCoord} {zl' : Zl'.ZlocCoord}
    (h : (⟨Zl', zl'⟩ : Σ Z' : KatoZetaDataLoc W M Pd, Z'.ZlocCoord) = ⟨Zl, zl⟩) {n F e : ℕ}
    (hK5 : ExpStar.K5Shape n F e (Zl.toZetaDataWith zl).c (Zl.toZetaDataWith zl).ds) :
    ExpStar.K5Shape n F e (Zl'.toZetaDataWith zl').c (Zl'.toZetaDataWith zl').ds := by
  cases h
  exact hK5

/-- **Kato's characters bundle with its two derivable fields as antecedents**: `W.N ≠ 0` and `D` odd
imply lane (c)'s `KatoYPrintedCharsDy`. -/
def KatoYPrintedCharsDyR {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ}
    [NeZero M] (Z : KatoZetaData W M) (χ : Gal(katoGTOmega/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))) (D : ℕ+) (ψ : (ZMod (D : ℕ))ˣ →* ℤˣ)
    (ψ₂ : FullGroup 1 →* ℤˣ) (Y : katoNAH M E' χ hχ 1)
    (sp : AppE.katoOddChar → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]) : Prop :=
  W.N ≠ 0 → Odd (D : ℕ) → KatoYPrintedCharsDy Z χ hχ D ψ ψ₂ Y sp

/-- **Lane (d)'s uniform Kato data at a given tower level** (a structure update of `Mk` only). -/
abbrev ellKatoAtLevel {hNp : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hNp L cE) (M : ℕ) [NeZero M] :
    EllKatoUniform ℓ N (NeZero.ne ℓ) hNp L cE :=
  { K with Mk := M, hMk := inferInstance }

/-- The uniform constant `CE` does not depend on the tower level (PROVED, `rfl`). -/
theorem ellKatoAtLevel_CE {hNp : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hNp L cE) (M : ℕ) [NeZero M] :
    (ellKatoAtLevel ℓ K M).CE = K.CE := rfl

/-- The uniform constant `Ce` does not depend on the tower level (PROVED, `rfl`). -/
theorem ellKatoAtLevel_Ce {hNp : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hNp L cE) (M : ℕ) [NeZero M] :
    (ellKatoAtLevel ℓ K M).Ce = K.Ce := rfl

/-- **The constituent's Kato-side inputs, version 1.4**: version 1.1's, with the two derivable fields of
Kato's characters bundle (`W.N ≠ 0`, `D` odd) as antecedents (`KatoYPrintedCharsDyR`). -/
structure EllConstituentKatoC (W : KatoNewformRep (Ecurve ℓ))
    (fam : BinaryFamily N) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    Prop where
  /-- PRINTED: Ribet, Theorem 3, at the twist. -/
  hRibet : ZInQ.Contrib.MjTorsionFree.RibetVanishing
    (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x))
  /-- PRINTED: Kato (12.2.1). -/
  h1221 : KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))
  /-- PRINTED: Kato (12.2.2). -/
  h1222 : KatoNAProp1222 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) qbConj
  /-- PRINTED: the torsion of Kato's `𝐇²`. -/
  htor : ∀ hc : KatoContinuous (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)),
    KatoH2Torsion (katoNATH (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) hc)
  /-- OPEN (family `hsmul`): at the constituent's character. -/
  hsmul : ∀ (ζ : AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1),
    Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ (l • m) =
      katoEv ζ l • Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ m
  /-- PRINTED (family `KatoYPrintedCharsDy`): at the constituent's character. -/
  hPy : KatoYPrintedCharsDyR Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (katoEllD fam x) (ellψ fam x) (ellψ₂ fam x)
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x)
      (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
    (Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
  /-- PRINTED: the Kato 13.4 node at `χ_o` (lane (a)'s `Kato134TwoTate`). -/
  hnode : ZInQ.Contrib.K16Kato134.Kato134TwoTate (ellFamilyM ℓ fam) (Ecurve ℓ) (ellChiO fam x)
    (isOpen_ker_katoEllChiO fam x (ellψ fam x))
    (katoRTTwistRep_cont _ (isOpen_ker_katoEllChiO fam x (ellψ fam x))) (ellSg fam x W Z)
    (ellTr fam x W)
    (katoZDTwClass Z (ellChiO fam x) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (d := katoEllD fam x) (ellψ fam x) (fun _ => rfl))
  /-- OPEN (family `hsmul`): at the companion `χ_p = χ_o`. -/
  hsmulp : ∀ (ζ : AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (katoEllChiO fam x (ellψ fam x))
        (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1),
    Z.spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) ζ (l • m) =
      katoEv ζ l •
        Z.spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) ζ m
  /-- PRINTED (family `KatoYPrintedCharsDy`): at the companion `χ_p = χ_o`. -/
  hPp : KatoYPrintedCharsDyR Z (katoEllChiO fam x (ellψ fam x))
    (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (katoEllD fam x) (ellψ fam x) 1
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1
      (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) (katoEllD fam x) (ellψ fam x)
      (fun _ => rfl))
    (Z.spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)))
  /-- OPEN + PRINTED (the same families): at the companion `χ_m = χ_o · χ₋₄ ∘ κ₈`. -/
  hm : ∃ (χm : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχm : IsOpen (χm.ker : Set Gal(katoGTOmega/ℚ)))
      (hfacm : ∀ σ, χm σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar chi4Unit σ),
    (∀ (ζ : AppE.katoOddChar) (l : KatoLam) (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) χm hχm 1),
      Z.spTw χm hχm ζ (l • m) = katoEv ζ l • Z.spTw χm hχm ζ m) ∧
    KatoYPrintedCharsDyR Z χm hχm (katoEllD fam x) (ellψ fam x) chi4Unit
      (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      (Z.spTw χm hχm)

/-- **Version 1.4's constituent inputs give version 1.1's** (PROVED): the antecedents `W.N ≠ 0`
(from `hN0`) and `D` odd (`katoEllD_odd`). -/
theorem EllConstituentKatoC.toB {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Z : KatoZetaData W (ellFamilyM ℓ fam)} {x : Fin fam.b → ZMod 2} (hN0 : W.N ≠ 0)
    (hC : EllConstituentKatoC ℓ W fam Z x) : EllConstituentKatoB ℓ W fam Z x := by
  have hD : Odd ((katoEllD fam x : ℕ+) : ℕ) := katoEllD_odd
  obtain ⟨χm, hχm, hfacm, hsmulm, hPm⟩ := hC.hm
  exact ⟨hC.hRibet, hC.h1221, hC.h1222, hC.htor, hC.hsmul, hC.hPy hN0 hD, hC.hnode, hC.hsmulp,
    hC.hPp hN0 hD, ⟨χm, hχm, hfacm, hsmulm, hPm hN0 hD⟩⟩

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.0). -/
theorem evenScalar32_Ecurve_v2 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hMom : MomoseCMPotGoodE1)
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hE : ∀ fam : BinaryFamily N, EtaleGaloisExactE (ellFamilyM ℓ fam))
    (hB : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (hE fam) (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
        (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (Zl.toZetaDataWith zl).c (Zl.toZetaDataWith zl).ds)
        (hP : KatoNorm812c (Zl.toZetaDataWith zl)),
        (∀ x, EllConstituentKatoC ℓ K.W fam (Zl.toZetaDataWith zl) x) ∧
        ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
          (Nn : AppE.EvenNativeModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
            (Outer.lamGroupToOuter fam.b)),
          (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
            Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
              (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (Zl.toZetaDataWith zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
              (ellCone ℓ fam x 𝔭).H2full)) ∧
          (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
            ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
                (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
                (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) = ⟨Zl, zl⟩)
              (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
              (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ExpStar.ellDexp (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
                  (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).hloc' P.hM
                  (ExpStar.locAddCtrlV2 P (ExpStar.hMk_ellFamilyM rfl hN6) (hE fam) (hB fam x)
                    (ExpStar.ctrlyD P)) = P.κ)
              (b : (hSix fam x hcz).C.P),
              ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6) (hE fam)
                  (hB fam x) hTr (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
                (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a P.t₀) b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hF, K, hfam⟩ := hmain
  have h1 : ZInQ.Contrib.K16KatoTwist.EllNoCMOpen := ellNoCMOpen_of_printed hMom
  obtain ⟨Cg, hgB⟩ := ell_hgB (NeZero.ne ℓ) hN.ne_zero hM2
  have hCg : 0 ≤ Cg := le_trans (by positivity) (hgB 1 one_ne_zero)
  refine evenScalar32_EcurveG (NeZero.ne ℓ) hN hM42b (fun fam x 𝔭 _ _ => ellCone ℓ fam x 𝔭)
    ⟨cE, K.CE, Cg, 2, K.Ce, ellKato_CE_nonneg ℓ K, hCg, by norm_num, ellKato_Ce_nonneg ℓ K,
      fun fam => ?_⟩
  obtain ⟨Zl, zl, e, hK5, hP, hC, M, Nn, hInner, hKx⟩ := hfam fam
  set Z := Zl.toZetaDataWith zl with hZdef
  -- the constituent inputs of version 1, with (K15) from Kato 13.4(2)
  have hK : ∀ x, EllConstituentKato ℓ K.W fam Z x := fun x =>
    ((hC x).toB ℓ K.hWN0).toV1 ℓ hM81C hM83C hM94 hS h1 K.hWN0 hK5 hP
  -- the localized two-term models, from the native model
  have hI : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      Nonempty (Nn.toCommon.InnerAt x (Localization.AtPrime 𝔭)
        (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
        (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
        (ellCone ℓ fam x 𝔭).H2full) := fun x 𝔭 _ h => by
    have : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := heightOneDVR 𝔭 h
    obtain ⟨D⟩ := hInner x 𝔭 h
    exact D.nonempty_innerAt
  have I := fun (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1) =>
    (hI x 𝔭 h).some
  -- `hrep` at every constituent, from `InnerAt` and (K2) at `(t)`
  have hrep : ∀ x, ∃ v, AppE.IsPowerSeriesRep lamHalf (M.scalar x) v := by
    intro x
    have : IsDiscreteValuationRing (Localization.AtPrime tIdeal) := heightOneDVR tIdeal tIdeal_height
    have hCo := katoELConeAtPrime_global ℓ (NeZero.ne ℓ) fam x tIdeal hM81C (hK x).h1221
      (hK x).h1222 (hK x).htor
    have := hCo.2.1
    have := katoK16EllConeData_noZeroSMulDivisors_Mj ℓ (NeZero.ne ℓ) fam x tIdeal tIdeal_height
      hM81C (hK x).hRibet
    obtain ⟨e⟩ := exists_linearEquiv_self_of_rank_one hCo.1
    obtain ⟨hF₂0, hF₂, hFbad0, hFbad⟩ := hF fam x tIdeal tIdeal_height
    have hy := katoK16EllY_ne_zero_atPrime tIdeal K.W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x)
      (hK x).hsmul (hK x).hPy
    obtain ⟨hK2, hne⟩ := k2_addVal_of_cone (ellCone ℓ fam x tIdeal) e (ellY ℓ K.W fam Z x tIdeal) hy
      (katoELLoc ℓ (NeZero.ne ℓ) fam x tIdeal) ((hK x).hK15 tIdeal tIdeal_height e) _ hF₂0 hF₂
      (katoK16EllType ℓ fam x) (katoK16EllE ℓ fam x tIdeal)
      (katoK16Ell_hactive ℓ fam x hM81C hM83C tIdeal)
      (katoK16Ell_hinactive ℓ fam x hM81C hM83C tIdeal) _ hFbad0 hFbad
    exact (I x tIdeal tIdeal_height).hrep_of_tIdeal e hK2 hne
  -- the height-one data
  let rest := fun (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1) =>
    haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := heightOneDVR 𝔭 h
    ellRest ℓ hM81C hM83C K.W fam Z x (hK x) F₂ Fbad M 𝔭 h (hF fam x 𝔭 h).1 (hF fam x 𝔭 h).2.1
      (hF fam x 𝔭 h).2.2.1 (hF fam x 𝔭 h).2.2.2 (I x 𝔭 h).toLocalModel (hrep x)
  refine ⟨{
    u := M.u
    rest := rest
    outer := outer_of_restG Nn.toCommon.outer heightOneDVR krullIntersection
      (fun x 𝔭 _ _ => ellCone ℓ fam x 𝔭) rest hrep
    const := fun x hcz hL => by
      have hx := hKx x hcz
      obtain ⟨P, hZ, FE, hFE, hTr, b, hb, ⟨Cc⟩⟩ := hx
      exact (ell_const_zeroIff (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x (hSix fam x hcz)
        (ExpStar.ellKatoConstituentOfCmpV2' P (ExpStar.hMk_ellFamilyM rfl hN6) (hE fam) (hB fam x) hTr
          (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
          (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz)) b hb)
        Cc
        Cg hgB).2 hL
    zero_iff := fun x hcz => by
      have hx := hKx x hcz
      obtain ⟨P, hZ, FE, hFE, hTr, b, hb, ⟨Cc⟩⟩ := hx
      exact (ell_const_zeroIff (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x (hSix fam x hcz)
        (ExpStar.ellKatoConstituentOfCmpV2' P (ExpStar.hMk_ellFamilyM rfl hN6) (hE fam) (hB fam x) hTr
          (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
          (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz)) b hb)
        Cc
        Cg hgB).1 }⟩

end ZInQ.Manuscript.RC.Even.AssembledV2

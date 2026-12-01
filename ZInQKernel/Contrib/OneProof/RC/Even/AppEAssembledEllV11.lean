import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllK15
import ZInQKernel.Contrib.OneProof.RC.Even.K16Kato134EllInst
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato134iZD

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 1.1)

Version 1.1 removes version 1's constituent field `hK15` (the receiver's (K15), a composition
step). It is now derived (PROVED) from Kato 13.4(2) through:
* lane (a)'s `ell_hKato𝔮_of_companions` (Kato's bound `EllKatoBound` at the constituent, with
  13.4 (i) from lane (c)'s `kato134i_katoZDTwClass`);
* lane (a)'s `ell_finitePresentation` (from Kato 12.2.1);
* `ell_hK15_of_kato` (the transfer to the receiver at every height-one prime).

The new binders are printed leaves (Milne EC2 Thm. 9.4, Serre's open image (4), the Kato 13.4
node, Kato 8.12 `KatoNorm812c`), the named OPEN `EllNoCMOpen`, the (K5) choice `K5Shape` with `e`
fixed uniformly (`K.Bs = 2e + 2`), and instances of version 1's families (`hsmul`, the printed
characters bundle) at the two companion characters `χ_o` and `χ_o · χ₋₄ ∘ κ₈`.
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Assembled

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory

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

/-- **The constituent's Kato-side inputs, version 1.1** (labels on the fields). -/
structure EllConstituentKatoB (W : KatoNewformRep (Ecurve ℓ))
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
  hPy : KatoYPrintedCharsDy Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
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
  hPp : KatoYPrintedCharsDy Z (katoEllChiO fam x (ellψ fam x))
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
    KatoYPrintedCharsDy Z χm hχm (katoEllD fam x) (ellψ fam x) chi4Unit
      (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      (Z.spTw χm hχm)

/-- **Version 1.1's constituent inputs give version 1's** (PROVED): `hK15` from Kato's bound
(`ell_hKato𝔮_of_companions`, `ell_finitePresentation`, `ell_hK15_of_kato`). -/
theorem EllConstituentKatoB.toV1 {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Z : KatoZetaData W (ellFamilyM ℓ fam)} {x : Fin fam.b → ZMod 2}
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (h1 : ZInQ.Contrib.K16KatoTwist.EllNoCMOpen) (hN0 : W.N ≠ 0) {e : ℕ}
    (hK5 : ExpStar.K5Shape W.N (familyF fam) e Z.c Z.ds) (hP : KatoNorm812c Z)
    (hB : EllConstituentKatoB ℓ W fam Z x) :
    EllConstituentKato ℓ W fam Z x := by
  obtain ⟨χm, hχm, hfacm, hsmulm, hPm⟩ := hB.hm
  have hKato : EllKatoBound ℓ W fam Z x :=
    ell_hKato𝔮_of_companions ℓ fam x hM81C hM83C hM94 hS h1 W hN0 Z hK5 hP hB.hnode 1 chi4Unit
      rfl (by decide) (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) χm hχm hfacm hB.hsmulp hsmulm hB.hPp hPm
  have := ell_finitePresentation fam x hM81C hB.h1221
  exact ⟨hB.hRibet, hB.h1221, hB.h1222, hB.htor, hB.hsmul, hB.hPy,
    ell_hK15_of_kato ℓ W fam Z x hM81C hB.hRibet hB.h1221 hB.h1222 hB.htor hKato⟩

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 1.1). Version 1's binders, with the
constituent field `hK15` replaced by Kato 13.4(2)'s inputs. -/
theorem evenScalar32_Ecurve_v11 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (h1 : ZInQ.Contrib.K16KatoTwist.EllNoCMOpen)
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      PowerSeries.constantCoeff (F₂ * Fbad) ≠ 0 ∧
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
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE, ∃ e : ℕ, K.Bs = 2 * e + 2 ∧
      ∀ fam : BinaryFamily N, ∃ Z : KatoZetaData K.W (ellFamilyM ℓ fam),
        ExpStar.K5Shape K.W.N (familyF fam) e Z.c Z.ds ∧ KatoNorm812c Z ∧
        (∀ x, EllConstituentKatoB ℓ K.W fam Z x) ∧
        ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
          (E : AppE.EvenCommonModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
            (Outer.lamGroupToOuter fam.b)),
          (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
            Nonempty (E.InnerAt x (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
              (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
              (ellCone ℓ fam x 𝔭).H2full)) ∧
          (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
            ∃ Kx : EllKatoConstituent K fam x (hSix fam x hcz).invv (hSix fam x hcz).invR
                (hSix fam x hcz).h1' (hSix fam x hcz).hloc' (hSix fam x hcz).C (hSix fam x hcz).eM,
              Kx.FE0 = ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) ∧
              Kx.D = 4 * (fam.h x).natAbs ∧
              Nonempty (E.CentralAt x (centralSpec x) (hSix fam x hcz).C.P (hSix fam x hcz).C.H2p
                ((hSix fam x hcz).C.a Kx.t₀) Kx.b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, h0, hF, K, e, -, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v1 ℓ hN L hM42b hM81C hM83C hM2 hSix cE
    ⟨F₂, Fbad, h0, hF, K, fun fam => ?_⟩
  obtain ⟨Z, hK5, hP, hB, hrest⟩ := hfam fam
  exact ⟨Z, fun x => (hB x).toV1 ℓ hM81C hM83C hM94 hS h1 K.hWN0 hK5 hP, hrest⟩

end ZInQ.Manuscript.RC.Even.Assembled

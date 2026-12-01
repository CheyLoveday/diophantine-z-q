import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV2
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroAnn
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato134iAnn

/-!
# Theorem 5.3, App E for `E_ℓ`: the constituent inputs with the annihilator form of `hsmul` (version 2.1 pieces)

* `EllConstituentKatoY`: the constituent inputs read by the assembly, with `y ≠ 0` at every prime as a field.
* `ellRestY`: the per-prime data from them (as version 1's `ellRest`, with `y ≠ 0` read from the field).
* `EllConstituentKatoD`: version 1.4's inputs with every `hsmul` replaced by the strictly weaker `KatoSpAnn`
  at the class it is used at (`KatoSpAnn.of_hsmul`).
* `EllConstituentKatoD.toY` (PROVED): `y ≠ 0` from `katoZDDyMj_ne_zero_charsXi_ann`, and (K15) from Kato 13.4(2)
  through `kato134i_katoZDTwClassXi_ann` and `ell_hKato𝔮`.
* `EllConstituentKato.toY` (PROVED): version 1's inputs give the same structure.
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

/-- **The constituent inputs read by the assembly**: the four printed inputs, `y ≠ 0` at every prime, and (K15). -/
structure EllConstituentKatoY (W : KatoNewformRep (Ecurve ℓ))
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
  /-- The specialized class is nonzero at every prime (derived: `toY`). -/
  hy : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], ellY ℓ W fam Z x 𝔭 ≠ 0
  /-- (K15) at the receiver (derived: `toY`). -/
  hK15 : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
    ∀ e : (ellCone ℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) (LinearMap.ker (katoELLoc ℓ (NeZero.ne ℓ) fam x 𝔭)) ≤
        Module.length (Localization.AtPrime 𝔭)
          (Localization.AtPrime 𝔭 ⧸ Ideal.span {e (ellY ℓ W fam Z x 𝔭)})

/-- **Version 1's constituent inputs give the assembly's** (PROVED). -/
theorem EllConstituentKato.toY {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Z : KatoZetaData W (ellFamilyM ℓ fam)} {x : Fin fam.b → ZMod 2}
    (hK : EllConstituentKato ℓ W fam Z x) : EllConstituentKatoY ℓ W fam Z x :=
  ⟨hK.hRibet, hK.h1221, hK.h1222, hK.htor,
    fun 𝔭 _ => katoK16EllY_ne_zero_atPrime 𝔭 W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x) hK.hsmul hK.hPy,
    hK.hK15⟩

/-- **The per-prime `E4aRest` at `E_ℓ`, from the assembly's inputs** (PROVED: assembly). -/
def ellRestY (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (W : KatoNewformRep (Ecurve ℓ)) (fam : BinaryFamily N)
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2)
    (hK : EllConstituentKatoY ℓ W fam Z x) (F₂ Fbad : PowerSeries ℤ_[2])
    {cE : ℕ} (M : AppE.EvenWedgeModel lamHalf fam.b cE) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (h : 𝔭.height = 1)
    (hF₂0 : algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0)
    (hF₂ : Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}))
    (hFbad0 : algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0)
    (hFbad : ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
        (fun q => katoK16EllType ℓ fam x q = .oldBad)
        (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)}))
    (L : @AppE.EvenLocalModel lamHalf fam.b cE M x (Localization.AtPrime 𝔭) _ _ _
      (ellCone ℓ fam x 𝔭).Mj _ _ (ellY ℓ W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
      (ellCone ℓ fam x 𝔭).H2full _ _)
    (hrep : ∃ w, AppE.IsPowerSeriesRep lamHalf (M.scalar x) w) :
    @E4aRest 𝔭 _ (heightOneDVR 𝔭 h) (charEval M.u x) (ellCone ℓ fam x 𝔭) :=
  have hC := katoELConeAtPrime_global ℓ (NeZero.ne ℓ) fam x 𝔭 hM81C hK.h1221 hK.h1222 hK.htor
  @restOfWedgeModelG 𝔭 _ (heightOneDVR 𝔭 h) fam.b cE M x (ellCone ℓ fam x 𝔭) hC.2.1
    (katoK16EllConeData_noZeroSMulDivisors_Mj ℓ (NeZero.ne ℓ) fam x 𝔭 h hM81C hK.hRibet) hC.1
    (ellY ℓ W fam Z x 𝔭)
    (hK.hy 𝔭)
    (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) _ _ (katoELLoc ℓ (NeZero.ne ℓ) fam x 𝔭) (hK.hK15 𝔭 h)
    _ hF₂0 hF₂ (katoK16EllType ℓ fam x) (katoK16EllE ℓ fam x 𝔭)
    (katoK16Ell_hactive ℓ fam x hM81C hM83C 𝔭) (katoK16Ell_hinactive ℓ fam x hM81C hM83C 𝔭) _
    hFbad0 hFbad hC.2.2.1 hC.2.2.2 L hrep

/-- **The constituent's Kato-side inputs, version 2.1**: version 1.4's, with each semilinearity input `hsmul`
replaced by the strictly weaker annihilator statement `KatoSpAnn` at the class it is used at. -/
structure EllConstituentKatoD (W : KatoNewformRep (Ecurve ℓ))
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
  /-- OPEN (family `KatoSpAnn`): at the constituent's character, at the class used. -/
  hann : KatoSpAnn Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x)
      (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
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
  /-- OPEN (family `KatoSpAnn`): at the companion `χ_p = χ_o`, at the class used. -/
  hannp : KatoSpAnn Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1
      (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) (katoEllD fam x) (ellψ fam x)
      (fun _ => rfl))
  /-- PRINTED (family `KatoYPrintedCharsDy`): at the companion `χ_p = χ_o`. -/
  hPp : KatoYPrintedCharsDyR Z (katoEllChiO fam x (ellψ fam x))
    (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (katoEllD fam x) (ellψ fam x) 1
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1
      (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) (katoEllD fam x) (ellψ fam x)
      (fun _ => rfl))
    (Z.spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)))
  /-- OPEN + PRINTED (the same families): at the companion `χ_m = χ_o · χ₋₄ ∘ κ₈`, at the class used. -/
  hm : ∃ (χm : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχm : IsOpen (χm.ker : Set Gal(katoGTOmega/ℚ)))
      (hfacm : ∀ σ, χm σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar chi4Unit σ),
    KatoSpAnn Z χm hχm
      (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl)) ∧
    KatoYPrintedCharsDyR Z χm hχm (katoEllD fam x) (ellψ fam x) chi4Unit
      (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      (Z.spTw χm hχm)

/-- **Version 2.1's constituent inputs give the assembly's** (PROVED): `y ≠ 0` at every prime from
`katoZDDyMj_ne_zero_charsXi_ann` (the annihilator form and the `Xi` bundle), and (K15) from Kato 13.4(2):
13.4(i) from `kato134i_katoZDTwClassXi_ann`, then `ell_hKato𝔮` and `ell_hK15_of_kato`. -/
theorem EllConstituentKatoD.toY {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Z : KatoZetaData W (ellFamilyM ℓ fam)} {x : Fin fam.b → ZMod 2}
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (h1 : ZInQ.Contrib.K16KatoTwist.EllNoCMOpen) (hN0 : W.N ≠ 0) {e : ℕ}
    (hK5 : ExpStar.K5Shape W.N (familyF fam) e Z.c Z.ds) (hP : KatoNorm812c Z)
    (hD : EllConstituentKatoD ℓ W fam Z x) : EllConstituentKatoY ℓ W fam Z x := by
  have hDo : Odd ((katoEllD fam x : ℕ+) : ℕ) := katoEllD_odd
  obtain ⟨χm, hχm, hfacm, hannm, hPm⟩ := hD.hm
  have hi := kato134i_katoZDTwClassXi_ann Z (ellChiO fam x) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
    (d := katoEllD fam x) (ellψ fam x) (fun _ => rfl) 1 chi4Unit rfl (by decide)
    (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
    (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) χm hχm hfacm hD.hannp hannm
    (hD.hPp hN0 hDo).toXi (hPm hN0 hDo).toXi
  have hKato : EllKatoBound ℓ W fam Z x :=
    ell_hKato𝔮 ℓ fam x hM81C hM83C hM94 hS h1 W hN0 Z hK5 hP hD.hnode hi
  have := ell_finitePresentation fam x hM81C hD.h1221
  refine ⟨hD.hRibet, hD.h1221, hD.h1222, hD.htor, fun 𝔭 _ => ?_,
    ell_hK15_of_kato ℓ W fam Z x hM81C hD.hRibet hD.h1221 hD.h1222 hD.htor hKato⟩
  have hloc : IsLocalization (𝔭.primeCompl.comap cycToLamHalf) (Localization.AtPrime 𝔭) :=
    isLocalization_atPrime_cyc 𝔭
  exact katoZDDyMj_ne_zero_charsXi_ann Z (katoEllChiO fam x (ellψ fam x))
    (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (ellψ₂ fam x) (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x) (𝔭.primeCompl.comap cycToLamHalf)
    (two_mem_comap_cycToLamHalf 𝔭) (zero_not_mem_comap_cycToLamHalf 𝔭)
    (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (katoEllD fam x) (ellψ fam x) (fun _ => rfl) hD.hann
    (hD.hPy hN0 hDo).toXi

/-- **Version 1.4's constituent inputs give version 2.1's** (PROVED: `KatoSpAnn.of_hsmul` at each class). -/
theorem EllConstituentKatoC.toD {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Z : KatoZetaData W (ellFamilyM ℓ fam)} {x : Fin fam.b → ZMod 2}
    (hC : EllConstituentKatoC ℓ W fam Z x) : EllConstituentKatoD ℓ W fam Z x := by
  obtain ⟨χm, hχm, hfacm, hsmulm, hPm⟩ := hC.hm
  exact ⟨hC.hRibet, hC.h1221, hC.h1222, hC.htor, KatoSpAnn.of_hsmul hC.hsmul _, hC.hPy, hC.hnode,
    KatoSpAnn.of_hsmul hC.hsmulp _, hC.hPp, ⟨χm, hχm, hfacm, KatoSpAnn.of_hsmul hsmulm _, hPm⟩⟩

end ZInQ.Manuscript.RC.Even.AssembledV2

import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllAnn
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharFac
import ZInQKernel.Contrib.OneProof.K16KatoSpTw
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoSpAnnNat
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoSpAnnNative

/-!
# Theorem 5.3, App E for `E_ℓ`: the native node and the constituent inputs (version 2.4)

Version 2.3's statement on the native node:
* the family's node is `ellNode Zl zl := (Zl.withNativeSpTw ellFac).toZetaDataWith zl`, with `spTw` Kato's (13.7.1)
  composite at the canonical factorization datum `ellFac = chiFacP` (PROVED: `FamilyCharFac`);
* the per-coordinate local classes `zl` stay existential, constrained by `KatoZlocNativeCompat Zl zl` (the level-`n`
  node reading and linearity of localization);
* each family carries `KatoExpStarEquivariant Zl` and the multiplicity-one facts `finrank ℚ Sf = 1`, `f₀ ≠ 0`
  (a sub-statement of the de Rham facts, `sf1_of_deRhamFacts2`);
* the constituent inputs (`EllConstituentKatoE`) carry no annihilator statement and no twist link: both are derived
  (`EllConstituentKatoE.toD`) from the native certificate.

The native certificate (`EllNativeCert`) is proved from Kato's native link and the natural semilinearity of the native
`spTw` (`ellNativeCert_of`); the printed bundle without its link is `KatoYPrintedCharsDyNL`.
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
  ZInQ.Manuscript.RC.Even.FamilyCharFac

open scoped TensorProduct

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

section Node

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- The family's factorization datum: the canonical one (`chiFacP`, PROVED in `FamilyCharFac`). -/
abbrev ellFac (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))) :
    Option (KatoChiFac χ) :=
  chiFacP χ hχ

/-- **The family's native node** (DEFINED): Kato's data with the native `spTw` at the canonical datum, and the
per-coordinate local classes `zl`. -/
abbrev ellNode (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) : KatoZetaData W M :=
  (Zl.withNativeSpTw ellFac).toZetaDataWith zl

/-- **Multiplicity one from the de Rham facts** (PROVED): the rank-one and `f₀ ≠ 0` facts are a sub-statement of
`KatoDeRhamFacts2`. -/
theorem sf1_of_deRhamFacts2 {Z : KatoZetaData W M} (h : ZD.KatoDeRhamFacts2 Z) :
    Module.finrank ℚ Z.Sf = 1 ∧ Z.f₀ ≠ 0 := by
  refine ⟨h.1, fun h0 => ?_⟩
  have hspan := h.2.1
  rw [h0, TensorProduct.tmul_zero, Submodule.span_singleton_eq_bot.mpr rfl] at hspan
  have hrank : Module.finrank ℂ (ℂ ⊗[ℚ] Z.Sf) = 1 := by
    rw [Module.finrank_baseChange]
    exact h.1
  have hsub : Subsingleton (ℂ ⊗[ℚ] Z.Sf) :=
    (Submodule.subsingleton_iff ℂ).mp (subsingleton_iff_bot_eq_top.mp hspan)
  have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := ℂ ⊗[ℚ] Z.Sf)
  omega

/-- The `R`-form of the bundle without its link (the newform setting and the odd level as hypotheses). -/
def KatoYPrintedCharsDyNLR (Z : KatoZetaData W M)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ) (Y : katoNAH M E' χ hχ 1)
    (sp : AppE.katoOddChar → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]) : Prop :=
  W.N ≠ 0 → Odd (D : ℕ) → KatoYPrintedCharsDyNL Z χ hχ D ψ ψ₂ Y sp

/-- **The native certificate**: at every character with a canonical datum, the shared twist link holds at the native
node for the dyadic class, and the native `spTw` is semilinear along `katoEvNat chi4Unit`. -/
def EllNativeCert (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) : Prop :=
  (∀ (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))) (F : KatoChiFac χ),
    ellFac χ hχ = some F →
    ∀ (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
      (hψ : ∀ σ, χo σ = F.ψ (katoCycD F.D σ)) (hfac : ∀ σ, χ σ = χo σ * katoDyChar F.ψ₂ σ)
      (ζ : AppE.katoOddChar),
      ∃ g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField (katoChrLevelDy F.D ζ : ℕ) ℚ),
        katoTwistLinkOf (ellNode Zl zl) (katoChrLevelDy F.D ζ : ℕ)
          (zlocXiZD (ellNode Zl zl) (katoChrLevelDy F.D ζ : ℕ) ((ellNode Zl zl).c : ℤ)
            ((ellNode Zl zl).ds : ℤ) (katoSpecS W F.D))
          katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ) g
          ((ellNode Zl zl).spTw χ hχ ζ
            (katoZDDyNat (ellNode Zl zl) χo hχo F.ψ₂ χ hχ hfac F.D F.ψ hψ))) ∧
  (∀ (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))) (F : KatoChiFac χ),
    ellFac χ hχ = some F →
    ∀ (ζ : AppE.katoOddChar) (l : KatoLam) (m : katoNAH M E' χ hχ 1),
      (ellNode Zl zl).spTw χ hχ ζ (l • m) = katoEvNat chi4Unit ζ l • (ellNode Zl zl).spTw χ hχ ζ m)

/-- **The native certificate holds** (PROVED): the link from Kato's native link (`katoNativeNode_linkF`, from the
native compatibility and the equivariance of `exp*`), and the semilinearity from `katoNativeNode_semilinear` at
`χ₋₄` (`chi4Unit(-1) = -1`, `chi4Unit(5) = 1`). -/
theorem ellNativeCert_of (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord)
    (hzl : KatoZlocNativeCompat Zl zl) (hE : KatoExpStarEquivariant Zl)
    (hr : Module.finrank ℚ Zl.Sf = 1) (hf : Zl.f₀ ≠ 0) : EllNativeCert Zl zl :=
  ⟨fun _ hχ _ hF χo hχo hψ hfac ζ =>
      katoNativeNode_linkF Zl ellFac zl hE hzl hr hf hχ hF χo hχo hψ hfac ζ,
    fun _ hχ _ hF ζ l m =>
      katoNativeNode_semilinear Zl ellFac zl hE chi4Unit (by decide) (by decide) hχ hF ζ l m⟩

end Node

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- **The constituent's Kato-side inputs, version 2.4**: version 2.1's without the annihilator statements and with
the printed bundles without their twist link (both derived from the native certificate, `toD`). -/
structure EllConstituentKatoE (W : KatoNewformRep (Ecurve ℓ))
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
  /-- PRINTED (family `KatoYPrintedCharsDy`, without the link): at the constituent's character. -/
  hPy : KatoYPrintedCharsDyNLR Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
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
  /-- PRINTED (family `KatoYPrintedCharsDy`, without the link): at the companion `χ_p = χ_o`. -/
  hPp : KatoYPrintedCharsDyNLR Z (katoEllChiO fam x (ellψ fam x))
    (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (katoEllD fam x) (ellψ fam x) 1
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1
      (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) (katoEllD fam x) (ellψ fam x)
      (fun _ => rfl))
    (Z.spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)))
  /-- PRINTED (the same family, without the link): at the companion `χ_m = χ_o · χ₋₄ ∘ κ₈`. -/
  hm : ∃ (χm : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχm : IsOpen (χm.ker : Set Gal(katoGTOmega/ℚ)))
      (hfacm : ∀ σ, χm σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar chi4Unit σ),
    KatoYPrintedCharsDyNLR Z χm hχm (katoEllD fam x) (ellψ fam x) chi4Unit
      (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      (Z.spTw χm hχm)

/-- **Version 2.4's constituent inputs give version 2.1's at the native node** (PROVED): the twist links from the
native certificate at the canonical data (`chiFacP_familyChar`, `chiFacP_chiO`, `chiFacP_chiM`), and the annihilator
statements from the natural certificate `katoSpAnn_of_natural` at the companions. -/
theorem EllConstituentKatoE.toD {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Pd : KatoPeriodDatum W} {Zl : KatoZetaDataLoc W (ellFamilyM ℓ fam) Pd} {zl : Zl.ZlocCoord} {x : Fin fam.b → ZMod 2}
    (hN0 : W.N ≠ 0) (hC : EllNativeCert Zl zl) (hE : EllConstituentKatoE ℓ W fam (ellNode Zl zl) x) :
    EllConstituentKatoD ℓ W fam (ellNode Zl zl) x := by
  obtain ⟨hL, hS⟩ := hC
  have hDo : Odd ((katoEllD fam x : ℕ+) : ℕ) := katoEllD_odd
  obtain ⟨χm, hχm, hfacm, hPm⟩ := hE.hm
  -- the canonical data at the three characters
  obtain ⟨hoy, hfy, hFy⟩ := chiFacP_familyChar fam x (isOpen_ker_familyChar Qb fam x)
  obtain ⟨hop, hfp, hFp⟩ := chiFacP_chiO fam x (isOpen_ker_katoEllChiO fam x (ellψ fam x))
  obtain ⟨hom, hfm, hFm⟩ := chiFacP_chiM fam x χm hχm hfacm
  -- the full bundles, with the links from the certificate
  have hPyF : KatoYPrintedCharsDyR (ellNode Zl zl) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoEllD fam x) (ellψ fam x) (ellψ₂ fam x)
      (katoZDDyNat (ellNode Zl zl) (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x)
        (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      ((ellNode Zl zl).spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)) :=
    fun hN hD => (hE.hPy hN hD).toFull
      (hL _ _ _ hFy (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        (fun _ => rfl) (ellψ_spec fam x))
  have hPpF : KatoYPrintedCharsDyR (ellNode Zl zl) (katoEllChiO fam x (ellψ fam x))
      (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (katoEllD fam x) (ellψ fam x) 1
      (katoZDDyNat (ellNode Zl zl) (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1
        (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) (katoEllD fam x) (ellψ fam x)
        (fun _ => rfl))
      ((ellNode Zl zl).spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))) :=
    fun hN hD => (hE.hPp hN hD).toFull
      (hL _ _ _ hFp (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        (fun _ => rfl) (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))))
  have hPmF : KatoYPrintedCharsDyR (ellNode Zl zl) χm hχm (katoEllD fam x) (ellψ fam x) chi4Unit
      (katoZDDyNat (ellNode Zl zl) (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      ((ellNode Zl zl).spTw χm hχm) :=
    fun hN hD => (hPm hN hD).toFull
      (hL _ _ _ hFm (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        (fun _ => rfl) hfacm)
  -- the annihilator statements, from the natural certificate at the companions
  have hann := fun (ψb : FullGroup 1 →* ℤˣ) (χ : Gal(katoGTOmega/ℚ) →* ℤˣ)
      (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
      (hfac : ∀ σ, χ σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar ψb σ) =>
    katoSpAnn_of_natural (ellNode Zl zl) (katoEllChiO fam x (ellψ fam x))
      (isOpen_ker_katoEllChiO fam x (ellψ fam x)) chi4Unit (by decide) (d := katoEllD fam x) (ellψ fam x)
      (fun _ => rfl) 1 chi4Unit rfl (by decide)
      (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) χm hχm hfacm
      (hS _ _ _ hFp) (hS _ _ _ hFm) (hPpF hN0 hDo) (hPmF hN0 hDo) ψb χ hχ hfac
  exact ⟨hE.hRibet, hE.h1221, hE.h1222, hE.htor,
    hann (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x),
    hPyF, hE.hnode,
    hann 1 (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))),
    hPpF, ⟨χm, hχm, hfacm, hann chi4Unit χm hχm hfacm, hPmF⟩⟩

end ZInQ.Manuscript.RC.Even.AssembledV2

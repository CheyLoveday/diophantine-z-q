import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.K16Kato134Ecurve
import ZInQKernel.Contrib.OneProof.K16KatoNorm812cWrap
import ZInQKernel.Contrib.OneProof.K16KatoLamNoeth
import ZInQKernel.Contrib.OneProof.KatoEtaleEllLocKer
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LamHalfInst

/-!
# Theorem 5.3, App E for `E_ℓ`: Kato's bound at the constituent (definitions)

* `ellKatoClassT`: Kato's twisted, augmented zeta class at the constituent, in Kato's tower model
  (`katoDyPsi` of `katoShapAugH` of `katoZDTwClass … 1`, at the constituent's conductor
  factorization `ellψ`, `ellψ₂`).
* `EllKatoBound`: Kato 13.4(2) at the constituent in lane (a)'s form. At every prime `𝔮` of `Λ` of
  height one with `2 ∉ 𝔮`, the localized kernel of the localization map on Kato's `𝐇²` has length
  at most the colength of `J` of `katoR1TateEquiv (ellKatoClassT …)`.
* PROVED helpers: `iwasawaJ_linearEquiv` (`J` is invariant under linear isomorphisms),
  `two_not_mem_katoPrime`, and `katoR1TateEquivLam` (`katoR1TateEquiv` is `Λ`-linear).

The receiver's (K15) from `EllKatoBound` is `ell_hK15_of_kato` (`AppEAssembledEllK15.lean`).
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

/-- **`J` is invariant under linear isomorphisms** (PROVED). -/
theorem iwasawaJ_linearEquiv {R : Type*} [CommRing R] {H H' : Type*} [AddCommGroup H] [Module R H]
    [AddCommGroup H'] [Module R H'] (g : H ≃ₗ[R] H') (z : H) :
    iwasawaJ (R := R) H' (g z) = iwasawaJ (R := R) H z := by
  rw [iwasawaJ_eq_span, iwasawaJ_eq_span]
  congr 1
  ext a
  constructor
  · rintro ⟨h', rfl⟩
    exact ⟨h'.comp g.toLinearMap, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h.comp g.symm.toLinearMap, by simp⟩

/-- **`2 ∉ katoPrime 𝔭`** (PROVED): `2` is a unit away from the primes of `lamHalf`. -/
theorem two_not_mem_katoPrime (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : (2 : KatoLam) ∉ katoPrime 𝔭 := by
  have h2 := two_mem_comap_cycToLamHalf 𝔭
  intro h
  rw [Submonoid.mem_comap] at h2
  apply h2
  rw [katoPrime, Ideal.mem_comap, map_ofNat] at h
  simpa [map_ofNat] using h

/-- **`katoR1TateEquiv` is `Λ`-linear** (PROVED): both `Λ`-structures are `Module.compHom` along
`katoFullEquiv`. -/
def katoR1TateEquivLam (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc q ≃ₗ[KatoLam] katoNAH M E χ hχ q :=
  { katoR1TateEquiv M E χ hχ q hc with
    map_smul' := fun r v => (katoR1TateEquiv M E χ hχ q hc).map_smul (katoFullEquiv r) v }

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- **Kato's twisted, augmented zeta class at the constituent**, in Kato's tower model: the dyadic
twist `katoDyPsi` (= lane (a)'s `katoPsiTwH` at `ψb = ψ₂`, `ψ = katoDyChar ψ₂`) of the augmentation
of `katoZDTwClass Z χ_o … 1`. -/
abbrev ellKatoClassT (W : KatoNewformRep (Ecurve ℓ)) (fam : BinaryFamily N)
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    katoNATH (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) katoGTOmega)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))
      (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)) 1 :=
  katoDyPsi (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
    (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x)
    (katoShapAugH (katoRTTwistRep_cont _ (isOpen_ker_katoEllChiO fam x (ellψ fam x)))
      (ellFamilyM ℓ fam)
      (katoZDTwClass Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        (d := katoEllD fam x) (ellψ fam x) (fun _ => rfl) 1))

/-- **Kato's bound at the constituent** (the conclusion of Kato 13.4(2), lane (a)'s form): at every
prime `𝔮` of `Λ` of height one with `2 ∉ 𝔮`, the localized kernel of the localization map on Kato's
`𝐇²` has length at most the colength of `J` of the class `katoR1TateEquiv (ellKatoClassT …)`. -/
def EllKatoBound (W : KatoNewformRep (Ecurve ℓ)) (fam : BinaryFamily N)
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) : Prop :=
  ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → 2 ∉ 𝔮 →
    Module.length (Localization.AtPrime 𝔮)
        (LocalizedModule 𝔮.primeCompl
          ↥(ZInQ.Contrib.K16Kato134.katoKerLoc (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))
            (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
            (ellFamilyM ℓ fam)
            (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
              (isOpen_ker_familyChar Qb fam x)
              (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))))) ≤
      Module.length (Localization.AtPrime 𝔮)
        (Localization.AtPrime 𝔮 ⧸ Ideal.map (algebraMap KatoLam (Localization.AtPrime 𝔮))
          (iwasawaJ (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
              (isOpen_ker_familyChar Qb fam x) 1)
            (katoR1TateEquiv (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
              (isOpen_ker_familyChar Qb fam x) 1
              (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
              (ellKatoClassT ℓ W fam Z x))))

end ZInQ.Manuscript.RC.Even.Assembled

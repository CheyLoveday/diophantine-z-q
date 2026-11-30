import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllK15Defs
import ZInQKernel.Contrib.OneProof.KatoEtaleEllMjLoc

/-!
# Theorem 5.3, App E for `E_ℓ`: the receiver's (K15) from Kato's bound

`ell_hK15_of_kato` gives `EllConstituentKato.hK15` from `EllKatoBound` (see
`AppEAssembledEllK15Defs`).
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

attribute [local instance] katoR1LHKerModuleLam

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- **The receiver's (K15) from Kato's bound** (PROVED: assembly). From `EllKatoBound` at the
constituent, for every height-one prime `𝔭` of `A` and every identification `e : M_j ≃ A_𝔭`:
`ℓ(ker loc) ≤ ℓ(A_𝔭 / (e y))`, with `loc = katoELLoc` and `y` Kato's class `ellY`. -/
theorem ell_hK15_of_kato (W : KatoNewformRep (Ecurve ℓ)) (fam : BinaryFamily N)
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2)
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hRibet : ZInQ.Contrib.MjTorsionFree.RibetVanishing
      (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x)))
    (h1221 : KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))
    (h1222 : KatoNAProp1222 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) qbConj)
    (htor : ∀ hc : KatoContinuous (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)),
      KatoH2Torsion (katoNATH (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) hc))
    [Module.FinitePresentation KatoLam (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) 1)]
    (hKato : EllKatoBound ℓ W fam Z x) :
    ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      ∀ e : (ellCone ℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
        Module.length (Localization.AtPrime 𝔭) (LinearMap.ker (katoELLoc ℓ (NeZero.ne ℓ) fam x 𝔭)) ≤
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {e (ellY ℓ W fam Z x 𝔭)}) := by
  intro 𝔭 _ h𝔭
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := heightOneDVR 𝔭 h𝔭
  have hC := katoELConeAtPrime_global ℓ (NeZero.ne ℓ) fam x 𝔭 hM81C h1221 h1222 htor
  have := hC.2.1
  have := katoK16EllConeData_noZeroSMulDivisors_Mj ℓ (NeZero.ne ℓ) fam x 𝔭 h𝔭 hM81C hRibet
  obtain ⟨eC⟩ := exists_linearEquiv_self_of_rank_one hC.1
  -- the class, moved along the tower isomorphism
  set P := ellKatoClassT ℓ W fam Z x with hP
  set c' := katoTwTowerLamEquiv (ellFamilyM ℓ fam) (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) P with hc'
  have hJ : iwasawaJ (R := KatoLam) (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1)
        (katoR1TateEquiv (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) 1
          (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)) P) =
      iwasawaJ (R := KatoLam) (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1) c' := by
    let g := (katoR1TateEquivLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) 1
      (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))).symm.trans
      (katoTwTowerLamEquiv (ellFamilyM ℓ fam) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x))
    have hg : g (katoR1TateEquiv (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1
        (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)) P) = c' := by
      simp only [g, LinearEquiv.trans_apply]
      congr 1
      exact (katoR1TateEquivLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1
        (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))).symm_apply_apply P
    rw [← hg, iwasawaJ_linearEquiv]
  have hK𝔮 := hKato (katoPrime 𝔭) (by rw [katoPrime_height]; exact h𝔭) (two_not_mem_katoPrime 𝔭)
  rw [hJ] at hK𝔮
  -- C2's kernel identification, semilinear
  let f := katoELLocKer_equiv ℓ (NeZero.ne ℓ) fam x 𝔭
    (katoRTTwistRep_cont (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
  have hf : ∀ (r : Localization.AtPrime (katoPrime 𝔭)) z, f (r • z) = katoLocalizationEquiv 𝔭 r • f z := by
    intro r z
    simp only [f]
    rw [katoELLocKer_equiv_smul, LinearEquiv.map_smul]
    rfl
  -- the cone identification, semilinear (C2's `katoELMjLoc`)
  let B := katoELMjLoc ℓ (NeZero.ne ℓ) fam x 𝔭
  have hB : ∀ (r : Localization.AtPrime (katoPrime 𝔭)) m,
      B (r • m) = katoLocalizationEquiv 𝔭 r • B m :=
    katoELMjLoc_smul ℓ (NeZero.ne ℓ) fam x 𝔭
  -- Kato's class is the image of the moved class
  have hy : ellY ℓ W fam Z x 𝔭 =
      (LinearEquiv.refl (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj)
        (B (LocalizedModule.mkLinearMap (katoPrime 𝔭).primeCompl _ c')) := by
    apply (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭).injective
    have hY := katoZDDyMj_apply Z (katoEllChiO fam x (ellψ fam x))
      (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (ellψ₂ fam x) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x) (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭)
      (katoEllD fam x) (ellψ fam x) (fun _ => rfl)
    have hN : katoZDDyNat Z (katoEllChiO fam x (ellψ fam x))
        (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (ellψ₂ fam x) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x) (katoEllD fam x) (ellψ fam x)
        (fun _ => rfl) = c' := by
      rw [hc', katoTwTowerLamEquiv_apply]
      exact katoZDDyNat_eq_psi Z _ _ _ _ _ _ (d := katoEllD fam x) (ellψ fam x) (fun _ => rfl)
    have hR := katoELConeMj_katoELMjLoc_mk ℓ (NeZero.ne ℓ) fam x 𝔭 c'
    rw [LinearEquiv.refl_apply, LocalizedModule.mkLinearMap_apply]
    exact hY.trans ((congrArg (fun t => (1 : Localization.AtPrime 𝔭) ⊗ₜ[KatoLam] t) hN).trans hR.symm)
  -- the kernel of lane (a)'s `katoKerLoc` is C2's kernel (identity on carriers)
  rw [katoELKerLoc_length_eq'] at hK𝔮
  exact k15_receiver_of_kato 𝔭 c' hK𝔮 f hf B hB eC _ (LinearEquiv.refl _ _) hy

end ZInQ.Manuscript.RC.Even.Assembled

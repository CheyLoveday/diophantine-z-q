import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV11
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModelNative
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwoTermDetFree

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary over the native common model (version 1.3)

`evenScalar32_Ecurve_v13` is `evenScalar32_Ecurve_v11` with the common model given by lane (c)'s
native data:
* an `EvenNativeModel`: the Λ[G]-model with its two-term reduction and the rational identification
  of its `H¹` with the wedge model's `V_x`;
* at every height-one prime, its `InnerDataMF`. This is the native inner data, with the determinant
  conjunct stated in the manuscript's literal, model-free form
  `θ_x = unit · ϖ^{ℓ(H²)} · (lat a ∧ lat ẽ)` (`TwoTermDetModelFree`, tex 7576–7578).

Lane (c)'s `EvenNativeModel.toCommon` and `InnerDataMF.nonempty_innerAt` (PROVED; the every-model
form of the determinant conjunct is derived by `twoTermDetAt_of_modelFree`) produce version 1.1's
common model and its `InnerAt` conjuncts. The central conjuncts are stated at `toCommon`.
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

/-- **(3.2) for `E_ℓ` over the native common model, model-free determinant** (PROVED: assembly). -/
theorem evenScalar32_Ecurve_v13 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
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
          (Nn : AppE.EvenNativeModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
            (Outer.lamGroupToOuter fam.b)),
          (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
            Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
              (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
              (ellCone ℓ fam x 𝔭).H2full)) ∧
          (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
            ∃ Kx : EllKatoConstituent K fam x (hSix fam x hcz).invv (hSix fam x hcz).invR
                (hSix fam x hcz).h1' (hSix fam x hcz).hloc' (hSix fam x hcz).C (hSix fam x hcz).eM,
              Kx.FE0 = ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) ∧
              Kx.D = 4 * (fam.h x).natAbs ∧
              Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P (hSix fam x hcz).C.H2p
                ((hSix fam x hcz).C.a Kx.t₀) Kx.b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, h0, hF, K, e, hBs, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v11 ℓ hN L hM42b hM81C hM83C hM2 hM94 hS h1 hSix cE
    ⟨F₂, Fbad, h0, hF, K, e, hBs, fun fam => ?_⟩
  obtain ⟨Z, hK5, hP, hB, M, Nn, hD, hC⟩ := hfam fam
  refine ⟨Z, hK5, hP, hB, M, Nn.toCommon, fun x 𝔭 _ h => ?_, hC⟩
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := heightOneDVR 𝔭 h
  obtain ⟨D⟩ := hD x 𝔭 h
  exact D.nonempty_innerAt

end ZInQ.Manuscript.RC.Even.Assembled

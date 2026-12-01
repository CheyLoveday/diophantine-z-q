import ZInQKernel.Contrib.OneProof.K16KatoE1Cone
import ZInQKernel.Contrib.OneProof.K16KatoFrobCyc
import ZInQKernel.Contrib.OneProof.K16EllDet

/-! # The Euler factors of (E.1) at the `E_ℓ` cone's places

* `katoK16EllE_eq`: at an inactive good place `q` of the `E_ℓ` cone with `p = #κ(q)` prime to `d`,
  given `a_p(W) = ellTraceOfFrob (ecurveZ ℓ) p`, the receiver's `E q` (whose `χ`-value
  `concχq` at the Frobenius lift is `ψ(p mod d)` by `katoCycD_of_frob`) is
  `cycToLocalization 𝔭 (katoEulerFactorD (W.a p) (katoPsiAt ψ p) p)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport


section Ell

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

attribute [local instance] katoK16EllM_neZero

/-- **The receiver's `E q` is the (E.1) factor** at a place `q` with `p = #κ(q)` prime to `d`,
`χ_x = ψ ∘ κ_d`, and `a_p(W) = ellTraceOfFrob (ecurveZ ℓ) p`. -/
theorem katoK16EllE_eq {d : ℕ} [NeZero d] (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, familyChar Qb fam x σ = ψ (katoCycD d σ)) (a : ℕ → ℤ)
    (q : oddClosedSupport ℚ (ellFamilyM ℓ fam))
    (hpd : Nat.Coprime (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))) d)
    (ha : a (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))) =
      ellTraceOfFrob (ecurveZ ℓ) (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q)))) :
    katoK16EllE ℓ fam x 𝔭 q =
      cycToLocalization 𝔭 (katoEulerFactorD (a (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))))
        (katoPsiAt ψ (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))))
        (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q)))) := by
  have hodd := k16Place_q_odd ℚ q (katoGapAΩ ℚ q) (katoGapAΩ' ℚ q)
  have hfrob := conc_isGalArithFrobAt (katoK16ConcEmb q)
  have hκ := katoCycD_of_frob d _ hpd _ hfrob
  have hu : katoCycD d ((katoK16ConcEmb q).ρ (k16PlaceFrobLift ℚ q (katoGapAΩ ℚ q) (katoGapAΩ' ℚ q))) =
      katoUnitMod d (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))) :=
    Units.ext (by rw [hκ, katoUnitMod_coe hpd])
  have hχ : concχq (familyChar Qb fam x) (katoK16ConcEmb q)
      (k16PlaceFrobLift ℚ q (katoGapAΩ ℚ q) (katoGapAΩ' ℚ q)) =
      katoPsiAt ψ (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))) := by
    change ((((familyChar Qb fam x ((katoK16ConcEmb q).ρ
      (k16PlaceFrobLift ℚ q (katoGapAΩ ℚ q) (katoGapAΩ' ℚ q))) : ℤˣ) : ℤ)) : ℤ_[2]) = _
    rw [hψ, hu]
    rfl
  simp only [katoK16EllE, katoEulerFactorD, hodd, ↓reduceDIte]
  rw [ha, hχ]

end Ell

end ZInQ.Manuscript.RC.KatoSupport

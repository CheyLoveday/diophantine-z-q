import ZInQKernel.Contrib.OneProof.K16KatoE1EllFinal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroDyZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLocalizationAtPrime

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` at `E_ℓ`, for the receiver's `hE1`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7222), at the
curve `E_ℓ`. The receiver's class `y` is lane (b)'s `katoK16EllY 𝔭 W Z ψ ψ₂ hψ`, the same `y` as in
its `hE1` (`katoK16Ell_hE1`). By definition it is
`katoZDDyMj Z χ_odd _ ψ₂ (familyChar Qb fam x) _ hψ e d ψ rfl`, with `e = katoELConeMj ℓ _ fam x 𝔭`,
`d = |h_x|` and `χ_x = ψ ∘ κ_d · ψ₂ ∘ κ_8` (both `ψ₂ = 1` and `ψ₂ = χ₋₄`).

* `katoEllD_odd` (PROVED): `d = |h_x|` is odd.
* `katoK16EllY_ne_zero` (PROVED from the labelled inputs): `katoK16EllY 𝔭 W Z ψ ψ₂ hψ ≠ 0`. Its inputs
  are those of `katoZDDyMj_ne_zero_chars`:
  * `hsmul`: OPEN, a TRANSCRIPTION of the construction of (13.7.1);
  * `KatoYPrintedCharsDy`: Kato 9.7, 6.6 and 13.5 (2) on the node's data, the shared twist link,
    the admissibility of `c, d_s`, the choice of `ξ`, and `N ≠ 0`;
  * the localization data `S'`, `h2`, `h0` of `A_𝔭` over the cyclotomic Iwasawa ring, with respect to
    the algebra `katoELAtPrimeAlgebra 𝔭` of the cone.
  The oddness of `d`, which `KatoYPrintedCharsDy` also asks for, is supplied here.
* `katoK16EllY_ne_zero_atPrime` (PROVED): the same with the localization data discharged. The cone's
  algebra is `cycLocalizationAlgebra 𝔭` (C2's `katoELAtPrimeAlgebra_eq_cyc`, by `rfl`), and
  `A_𝔭` is the localization at `𝔭.primeCompl.comap cycToLamHalf`, which contains `2` and not `0`
  (`isLocalization_atPrime_cyc`, `two_mem_comap_cycToLamHalf`, `zero_not_mem_comap_cycToLamHalf`).
  Its inputs are `hsmul` and `KatoYPrintedCharsDy`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar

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

variable {N₀ : ℕ} {ℓ : ℕ} [NeZero ℓ] {fam : BinaryFamily N₀} {x : Fin fam.b → ZMod 2}

/-- **`d = |h_x|` is odd** (PROVED). -/
theorem katoEllD_odd : Odd ((katoEllD fam x : ℕ+) : ℕ) := by
  change Odd (fam.h x).natAbs
  exact Int.natAbs_odd.mpr (fam.odd x)

/-- **`y_{2^∞} ≠ 0` at `E_ℓ`** (PROVED from `hsmul`, `KatoYPrintedCharsDy` and the localization
data; tex 7209–7222): the receiver's `y`, as in `katoK16Ell_hE1`. -/
theorem katoK16EllY_ne_zero (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (W : KatoNewformRep (Ecurve ℓ))
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ)
    (ψ₂ : ZInQ.Manuscript.RC.Even.FullGroup 1 →* ℤˣ)
    (hψ : ∀ σ, familyChar Qb fam x σ = ψ (katoCycD (fam.h x).natAbs σ) * ψ₂ (katoCycD 8 σ))
    (S' : Submonoid cycIwasawaRing) [IsLocalization S' (Localization.AtPrime 𝔭)]
    (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S') (h0 : (0 : cycIwasawaRing) ∉ S')
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1),
      Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ (l • m) =
        katoEv ζ l • Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ m)
    (hP : KatoYPrintedCharsDy Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoEllD fam x) ψ ψ₂
      (katoZDDyNat Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hψ (katoEllD fam x) ψ
        (fun _ => rfl))
      (Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))) :
    katoK16EllY 𝔭 W Z ψ ψ₂ hψ ≠ 0 :=
  katoZDDyMj_ne_zero_chars Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂
    (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hψ S' h2 h0
    (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (katoEllD fam x) ψ (fun _ => rfl) hsmul hP

/-- **`y_{2^∞} ≠ 0` at `E_ℓ`, localization discharged** (PROVED from `hsmul` and
`KatoYPrintedCharsDy`; tex 7209–7222). -/
theorem katoK16EllY_ne_zero_atPrime (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
    (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) (ψ₂ : ZInQ.Manuscript.RC.Even.FullGroup 1 →* ℤˣ)
    (hψ : ∀ σ, familyChar Qb fam x σ = ψ (katoCycD (fam.h x).natAbs σ) * ψ₂ (katoCycD 8 σ))
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1),
      Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ (l • m) =
        katoEv ζ l • Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ m)
    (hP : KatoYPrintedCharsDy Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoEllD fam x) ψ ψ₂
      (katoZDDyNat Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hψ (katoEllD fam x) ψ
        (fun _ => rfl))
      (Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))) :
    katoK16EllY 𝔭 W Z ψ ψ₂ hψ ≠ 0 := by
  have hloc : IsLocalization (𝔭.primeCompl.comap cycToLamHalf) (Localization.AtPrime 𝔭) :=
    isLocalization_atPrime_cyc 𝔭
  exact katoK16EllY_ne_zero 𝔭 W Z ψ ψ₂ hψ (𝔭.primeCompl.comap cycToLamHalf)
    (two_mem_comap_cycToLamHalf 𝔭) (zero_not_mem_comap_cycToLamHalf 𝔭) hsmul hP

end ZInQ.Manuscript.RC.Even.AppE

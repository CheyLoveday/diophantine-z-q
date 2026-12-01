import ZInQKernel.Contrib.OneProof.K16KatoZDTwOne
import ZInQKernel.Contrib.OneProof.K16KatoDyadicEll
import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone
import ZInQKernel.Contrib.OneProof.RC.Even.EllHGood

/-! # The receiver's `hE1` at `E_ℓ`, assembled

For `E_ℓ` (`ℓ ≠ 0`), a binary family `fam : BinaryFamily N₀` with `EllPinnedN ℓ N₀`, a constituent
`x`, a height-one prime `𝔭` of `Λ[1/2]`, the (K16) cone `C = katoK16EllConeData ℓ _ fam x 𝔭` and
C2's `e = katoELConeMj ℓ _ fam x 𝔭 : C.Mj ≃ A_𝔭 ⊗_KatoLam 𝐇¹_nat(T₂(E_ℓ)(χ_x))`:

* `katoK16EllY` (`y_{2^∞}`) and `katoK16EllZ` (`z = C.f₁((aⁿ F_bad)·(Z_F)_x)`), for
  `χ_x = ψ ∘ κ_{|h_x|} · ψ₂ ∘ κ_8` (`familyChar_factors`, bundle 3 ed28), `d = |h_x|`,
  `F = familyF fam`;
* **`katoK16Ell_hE1`**: `katoK16EllZ = C.f₁((aⁿ · ∏_{oldBad} det φ_q · ∏_{inactiveGood} E q) • y)`
  with `E = katoK16EllE ℓ fam x 𝔭` (glue ed10b): the field `E4aRestInputs.hE1` (bundle 3 ed24) for
  `type = katoK16EllTypeC ℓ fam x 𝔭` (`= katoK16EllType ℓ fam x` on `C.ι`), `E = katoK16EllEC ℓ fam x 𝔭`
  (`= katoK16EllE ℓ fam x 𝔭`), `y = katoK16EllY`, `z = katoK16EllZ`.

Hypotheses: Kato's Prop. 8.12 `KatoNorm812c Z` with `cd ⊥ 6N`, `F ⊥ c d_s`, the level facts
`W.N ≠ 0` and `p ∣ W.N → p ∣ 6ℓ` (lane (a)'s `katoLevel_ecurve_dvd`), `EllPinnedN ℓ N₀`
(`ell_hgood`, bundle 3 ed29), and the factorization of `χ_x`.
-/

open IsLocalRing NumberField
open scoped TensorProduct
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Final

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic

theorem katoEll_natAbs_ne_zero : (fam.h x).natAbs ≠ 0 := by
  have h0 : fam.h x ≠ 0 := fun h => by simpa [h] using fam.odd x
  exact Int.natAbs_ne_zero.mpr h0

theorem katoEllNeZero : NeZero (fam.h x).natAbs := ⟨katoEll_natAbs_ne_zero fam x⟩

theorem katoEllFNeZero : NeZero (familyF fam) := ⟨familyF_ne_zero fam⟩

attribute [local instance] katoEllNeZero katoEllFNeZero

/-- `d = |h_x|` as a positive integer. -/
def katoEllD : ℕ+ := ⟨(fam.h x).natAbs, Nat.pos_of_ne_zero (katoEll_natAbs_ne_zero fam x)⟩

/-- `F = familyF fam` as a positive integer. -/
def katoEllF : ℕ+ := ⟨familyF fam, Nat.pos_of_ne_zero (familyF_ne_zero fam)⟩

theorem katoEllD_dvd_F : ((katoEllD fam x : ℕ+) : ℕ) ∣ ((katoEllF fam : ℕ+) : ℕ) :=
  natAbs_dvd_familyF fam x

/-- **`F = lcm |h_x|` is odd.** -/
theorem katoFamilyF_odd : Odd (familyF fam) := by
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  have hdvd : familyF fam ∣ ∏ y, (fam.h y).natAbs :=
    Finset.lcm_dvd fun y hy => Finset.dvd_prod_of_mem _ hy
  obtain ⟨y, -, hy⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp (h2.trans hdvd)
  have h2y : (2 : ℤ) ∣ fam.h y := Int.natCast_dvd.mpr hy
  exact (Int.not_even_iff_odd.mpr (fam.odd y)) (even_iff_two_dvd.mpr h2y)

/-- `χ_odd = ψ ∘ κ_d`. -/
abbrev katoEllChiO (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ :=
  ψ.comp (katoCycD (fam.h x).natAbs)

theorem isOpen_ker_katoEllChiO (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) :
    IsOpen ((katoEllChiO fam x ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  Subgroup.isOpen_mono (fun σ hσ => by
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]) (isOpen_ker_katoCycD _)

/-- `katoK16EllType` on the cone's index type (the receiver's `type`). -/
abbrev katoK16EllTypeC : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).ι → OddPrimeType :=
  fun q => katoK16EllType ℓ fam x q

/-- `katoK16EllE` on the cone's index type (the receiver's `E`). -/
abbrev katoK16EllEC : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).ι → Localization.AtPrime 𝔭 :=
  fun q => katoK16EllE ℓ fam x 𝔭 q

variable {ℓ fam x}

variable (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam))
  (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ)
  (hψ : ∀ σ, familyChar Qb fam x σ = ψ (katoCycD (fam.h x).natAbs σ) * ψ₂ (katoCycD 8 σ))

/-- **`y_{2^∞}` at `E_ℓ`**: `e⁻¹(1 ⊗ Ψ(Φ_ψ(z_d)))` in `C.Mj`, `e = katoELConeMj`. -/
def katoK16EllY : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).Mj :=
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  katoZDDyMj Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂ (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) hψ (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (katoEllD fam x) ψ
    (fun _ => rfl)

/-- **`z = C.f₁((aⁿ F_bad) · (Z_F)_x)` at `E_ℓ`** (tex 7253–7256). -/
def katoK16EllZ (a : Localization.AtPrime 𝔭) (n : ℕ) :
    (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).Mfull :=
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
    ((a ^ n * ∏ q ∈ Finset.univ.filter (fun q => katoK16EllTypeC ℓ fam x 𝔭 q = .oldBad),
        LinearMap.det ((katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).φ q)) •
      katoZDDyMj Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂ (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) hψ (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (katoEllF fam)
        (ψ.comp (ZMod.unitsMap (katoEllD_dvd_F fam x)))
        (fun σ => congrArg ψ (katoCycD_unitsMap (natAbs_dvd_familyF fam x) σ).symm))

/-- **The receiver's `hE1` at `E_ℓ`** (`E4aRestInputs.hE1` for `C = katoK16EllConeData`,
`type = katoK16EllType`, `E = katoK16EllE`, `y = katoK16EllY`, `z = katoK16EllZ`), from Kato's
Prop. 8.12 (`KatoNorm812c`), through Shapiro, the coefficient map (K10), lane (a)'s dyadic twist and
C2's `katoELConeMj`. -/
theorem katoK16Ell_hE1 (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N))
    (hFcop : Nat.Coprime (familyF fam) (Z.c * Z.ds)) (hN0 : W.N ≠ 0)
    (hWN : ∀ p, p.Prime → p ∣ W.N → p ∣ 6 * ℓ) (hN : EllPinnedN ℓ N₀)
    (a : Localization.AtPrime 𝔭) (n : ℕ) :
    katoK16EllZ 𝔭 W Z ψ ψ₂ hψ a n =
      (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => katoK16EllTypeC ℓ fam x 𝔭 q = .oldBad),
          LinearMap.det ((katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).φ q)) *
          ∏ q ∈ Finset.univ.filter (fun q => katoK16EllTypeC ℓ fam x 𝔭 q = .inactiveGood),
            katoK16EllEC ℓ fam x 𝔭 q) • katoK16EllY 𝔭 W Z ψ ψ₂ hψ) := by
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  let _iF : Fintype (oddClosedSupport ℚ (ellFamilyM ℓ fam)) :=
    (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).finι
  have hmatch := katoK16Ell_hmatch_dy ℓ fam x 𝔭 W hN0 hWN
    (ell_hgood (NeZero.ne ℓ) hN fam x) ψ ψ₂ hψ
  exact katoZDE1_dyHE1 Z (katoEllChiO fam x ψ) (isOpen_ker_katoEllChiO fam x ψ) ψ₂
    (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hψ
    (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭) (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭)
    (katoNorm812_of_six Z hP hcd6) (katoCoprime_two_of_six hcd6) (katoEllD_dvd_F fam x)
    (katoFamilyF_odd fam) hFcop ψ (fun _ => rfl) (katoK16EllTypeC ℓ fam x 𝔭) (katoK16EllEC ℓ fam x 𝔭) a n hmatch

end Final

end ZInQ.Manuscript.RC.KatoSupport

import ZInQKernel.Contrib.OneProof.K16MjConcUncond
import ZInQKernel.Contrib.OneProof.K16EllInstantiation
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrained
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfHeightOnePrincipal

/-! # Torsion-freeness of `Mj` for `E_ℓ` and a constituent of a binary family at `A_𝔭`

Setting: `E = E_ℓ` (`Ecurve ℓ`, `ℓ ≠ 0`), a constituent `x` of a binary family `fam`, with
`χ_x = familyChar` (the quadratic character of `ℚ(√h_x)`, `h_x = fam.h x`), `M = ellFamilyM ℓ fam`,
`S = ellBadSet ℓ`, and `R = A_𝔭 = Localization.AtPrime 𝔭` for a height-one prime `𝔭` of
`A = Λ[1/2]`.

* `exists_uniformizer_of_height_one`: there is `a ∈ Λ` with `2 ∤ a` whose image in `A_𝔭` is a
  uniformizer. Take `a = iwasawaEquiv g` for the prime generator `g` of
  `exists_prime_generator_of_height_one`; its image generates `𝔭 A_𝔭 = 𝔪`.
* `ell_hSM`: every prime `p ∤ 2M` lies outside `S` and does not divide `h_x`.
* **`katoK16ConeDataConcGen_ell_noZeroSMulDivisors_Mj`**: `NoZeroSMulDivisors A_𝔭 C.Mj` for the
  concrete cone `katoK16ConeDataConcGen` at the separable-closure families `katoGapAΩ`,
  `katoGapAΩ'`, from the constrained form of Milne's Proposition 8.1 for `E_ℓ` and Ribet's
  vanishing for `V₂(E_ℓ)` over `ℚ(√h_x, μ_∞)`.
* **`katoK16EllConeData_noZeroSMulDivisors_Mj`**: the same statement for the cone data
  `katoK16EllConeData ℓ hℓ fam x 𝔭`, which is definitionally the cone above.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.MjTorsionFree ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.K16Shapiro

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section RSide

/-- **A uniformizer of `A_𝔭` coming from `Λ`, not divisible by `2`.** -/
theorem exists_uniformizer_of_height_one (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (hh : 𝔭.height = 1) :
    letI := cycLocalizationAlgebra 𝔭
    haveI := heightOneDVR 𝔭 hh
    ∃ a : cycIwasawaRing, (¬ ∃ b, a = 2 * b) ∧
      Irreducible (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭) a) := by
  let _ := cycLocalizationAlgebra 𝔭
  have _ := heightOneDVR 𝔭 hh
  let _ := lamHalfAlgebra
  obtain ⟨g, -, hg2, hgen⟩ := exists_prime_generator_of_height_one 𝔭 hh
  refine ⟨iwasawaEquiv g, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    apply hg2
    refine ⟨iwasawaEquiv.symm b, ?_⟩
    have := congrArg iwasawaEquiv.symm hb
    rw [RingEquiv.symm_apply_apply, map_mul, map_ofNat] at this
    exact this
  · rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    rw [congrArg (Ideal.map (algebraMap lamHalf (Localization.AtPrime 𝔭))) hgen, Ideal.map_span,
      Set.image_singleton]
    congr 2
    change _ = (algebraMap lamHalf (Localization.AtPrime 𝔭))
      (lamToLamHalf (iwasawaEquiv.symm (iwasawaEquiv g)))
    rw [RingEquiv.symm_apply_apply]
    rfl

end RSide

section Places

variable {N₀ : ℕ}

/-- **Primes `p ∤ 2M` are outside `S` and prime to `h_x`.** -/
theorem ell_hSM {ℓ : ℕ} (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * ellFamilyM ℓ fam → p ∉ ellBadSet ℓ ∧ ¬ (p : ℤ) ∣ fam.h x := by
  intro p _ hp
  refine ⟨not_mem_ellBadSet_of_good fun h6 => hp ?_, fun hh => hp ?_⟩
  · have : 6 * ℓ ∣ 2 * ellFamilyM ℓ fam := ⟨familyF fam, by rw [ellFamilyM]; ring⟩
    exact h6.trans this
  · have h1 : p ∣ (fam.h x).natAbs := Int.natCast_dvd.mp hh
    exact (h1.trans (natAbs_dvd_familyF fam x)).trans ⟨2 * 3 * ℓ, by rw [ellFamilyM]; ring⟩

end Places

section Final

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed

variable {N₀ : ℕ}

/-- **`Mj` of the concrete cone of `E_ℓ` and `χ_x` at `A_𝔭` is torsion-free.** -/
theorem katoK16ConeDataConcGen_ell_noZeroSMulDivisors_Mj (ℓ : ℕ) (hℓ : ℓ ≠ 0)
    (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hh : 𝔭.height = 1)
    (hMilne : letI := ecurve_isElliptic_of_ne_zero hℓ
      MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hRibet : letI := ecurve_isElliptic_of_ne_zero hℓ
      RibetVanishing (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x))) :
    haveI : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI := ecurve_isElliptic_of_ne_zero hℓ
    letI := cycLocalizationAlgebra 𝔭
    haveI : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := cycLocalization_flat 𝔭
    NoZeroSMulDivisors (Localization.AtPrime 𝔭)
      (katoK16ConeDataConcGen (M := ellFamilyM ℓ fam) (katoGapAΩ ℚ) (katoGapAΩ' ℚ) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (Localization.AtPrime 𝔭)
        (cycToLocalization_injective 𝔭) (isUnit_two_localization 𝔭)).Mj := by
  have : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  have := ecurve_isElliptic_of_ne_zero hℓ
  let _ := cycLocalizationAlgebra 𝔭
  have : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := cycLocalization_flat 𝔭
  have := heightOneDVR 𝔭 hh
  have : NeZero ℓ := ⟨hℓ⟩
  obtain ⟨a, ha2, ha⟩ := exists_uniformizer_of_height_one 𝔭 hh
  exact katoK16ConeDataConcGen_noZeroSMulDivisors_Mj_final (Ecurve ℓ) (fam.h x)
    (familySqrt Qb fam x) (familySqrt_sq Qb fam x) (familySqrt_ne_zero Qb fam x)
    (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ecurve_Δ_unit_outside hℓ)
    hMilne (ell_hSM fam x) (Localization.AtPrime 𝔭) (cycToLocalization_injective 𝔭)
    (isUnit_two_localization 𝔭) a ha2 ha hRibet

/-- **`Mj` of `katoK16EllConeData` is torsion-free** at every height-one `𝔭`. -/
theorem katoK16EllConeData_noZeroSMulDivisors_Mj (ℓ : ℕ) (hℓ : ℓ ≠ 0)
    (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hh : 𝔭.height = 1)
    (hMilne : letI := ecurve_isElliptic_of_ne_zero hℓ
      MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hRibet : letI := ecurve_isElliptic_of_ne_zero hℓ
      RibetVanishing (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x))) :
    NoZeroSMulDivisors (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj :=
  katoK16ConeDataConcGen_ell_noZeroSMulDivisors_Mj ℓ hℓ fam x 𝔭 hh hMilne hRibet

end Final

end ZInQ.Contrib.K16CoeffSheaf

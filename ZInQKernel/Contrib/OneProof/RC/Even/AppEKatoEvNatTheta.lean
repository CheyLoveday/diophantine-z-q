import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoSpAnnNat
import ZInQKernel.Contrib.OneProof.K16KatoSpTheta

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the natural evaluation through `katoTheta`

Lane (b)'s semilinearity of the native twisted specialization is stated through the level-`n`
projection `katoTheta n : Λ → ℤ₂[G_n]` (`G_n = (ℤ/2^{n+2})^×`) and a character of `G_n`. This file
identifies that evaluation with `katoEvNat` (`AppEKatoSpAnnNat`). All PROVED:

* `katoPsiTau_fullFiveLim`: `τ_{ψ̄}([5]) = ψ̄(5) · [5]`; `katoPsiTauLam_one_add_X`,
  `katoPsiTauLam_algebraMap`: `τ_{ψm}` fixes `1 + T` when `ψm(5) = 1`, and fixes `ℤ₂`;
* `katoTheta_algebraMap`: `katoTheta n` fixes `ℤ₂`;
* `katoEvTheta n ρ`: `Λ → ℤ₂[G_n] → F̄` through a character `ρ` of `G_n`;
* **`katoEvTheta_eq_katoEvNat`** (lemma (2)): for `ρ(−1) = −1` and `ρ(5) = ζ⁻¹`,
  `katoEvTheta n ρ = katoEvNat ψm ζ` (with `ψm(−1) = −1`, `ψm(5) = 1`). Both factor through
  `katoAug ∘ τ_{ψm}` (they kill `deltaAdd = τ_{ψm}⁻¹(−deltaSub)`), and the two ring homs out of
  `ℤ₂[[T]]` agree on constants and on `T` and kill `(1 + T) ^ (2 ^ N) − 1`
  (`katoPowerSeries_ringHom_ext`).
-/

open scoped TensorProduct

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16Kato134
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

/-! ## The twist and `katoTheta` on `[5]` and on `ℤ₂` -/

section Tau

variable (ψb : FullGroup 1 →* ℤˣ)

/-- **`τ_{ψ̄}([5]) = ψ̄(5) · [5]`** in the full Iwasawa algebra (PROVED). -/
theorem katoPsiTau_fullFiveLim :
    katoPsiTau ψb fullFiveLim = (((ψb (fullFive 1) : ℤˣ) : ℤ) : fullIwasawaRing) * fullFiveLim := by
  apply Subtype.ext
  funext k
  change seqRingLimProj fullTransition k (katoPsiTau ψb fullFiveLim) =
    seqRingLimProj fullTransition k ((((ψb (fullFive 1) : ℤˣ) : ℤ) : fullIwasawaRing) * fullFiveLim)
  rw [katoPsiTau_proj, map_mul, map_intCast]
  change katoTwistBy (katoPsiNu ψb k k) (MonoidAlgebra.of (ZMod (2 ^ k)) (FullGroup k) (fullFive k)) =
    ((((ψb (fullFive 1) : ℤˣ) : ℤ) : fullLevel k)) *
      MonoidAlgebra.of (ZMod (2 ^ k)) (FullGroup k) (fullFive k)
  rw [MonoidAlgebra.of_apply, katoTwistBy_single, one_mul, katoPsiNu_apply,
    MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  congr 1
  rcases k with _ | k
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by norm_num)
    exact Subsingleton.elim _ _
  · rw [katoPsiC_succ, katoKOGroupRed_fullFive]

/-- **`τ_{ψm}(1 + T) = 1 + T`** when `ψm(5) = 1` (PROVED). -/
theorem katoPsiTauLam_one_add_X (h5 : ψb (fullFive 1) = 1) :
    katoPsiTauLam ψb (1 + PowerSeries.X) = 1 + PowerSeries.X := by
  apply katoFullEquiv.injective
  rw [katoFullEquiv_psiTauLam, katoFullEquiv_one_add_X, katoPsiTau_fullFiveLim, h5, Units.val_one,
    Int.cast_one, one_mul]

/-- **`τ` fixes `ℤ₂`** in `KatoLam` (PROVED). -/
theorem katoPsiTauLam_algebraMap (a : ℤ_[2]) :
    katoPsiTauLam ψb (algebraMap ℤ_[2] KatoLam a) = algebraMap ℤ_[2] KatoLam a := by
  have hc : katoFullEquiv (algebraMap ℤ_[2] KatoLam a) = algebraMap ℤ_[2] fullIwasawaRing a :=
    katoFullAlgEquiv.commutes a
  apply katoFullEquiv.injective
  rw [katoFullEquiv_psiTauLam, hc, katoPsiTau_algebraMap]

end Tau

/-- **`katoTheta n` fixes `ℤ₂`** (PROVED). -/
theorem katoTheta_algebraMap (n : ℕ) (a : ℤ_[2]) :
    katoTheta n (algebraMap ℤ_[2] fullIwasawaRing a) =
      algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] (FullGroup n)) a := by
  refine katoTheta_ext fun k => ?_
  rw [katoTheta_red, katoKOTheta_eq n k (max n k) (le_max_left _ _) (le_max_right _ _)]
  change katoKORed (max n k) n k _ _ (((algebraMap ℤ_[2] fullIwasawaRing a : fullIwasawaRing) :
    ∀ m, fullLevel m) (max n k)) = _
  rw [algebraMap_fullIwasawaRing_apply_coe, katoKORed_single, map_one, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, MonoidAlgebra.mapRingHom_single]
  congr 1
  exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ (le_max_right n k)) a

/-! ## The evaluation through `katoTheta` -/

/-- **The evaluation of `Λ` through `katoTheta n` and a character `ρ` of `G_n`**:
`s ↦ Σ_γ (katoTheta n s)_γ · ρ(γ)`. -/
def katoEvTheta (n : ℕ) (ρ : FullGroup n →* AlgebraicClosure ℚ_[2]) :
    KatoLam →+* AlgebraicClosure ℚ_[2] :=
  ((MonoidAlgebra.lift ℤ_[2] (AlgebraicClosure ℚ_[2]) (FullGroup n) ρ).toRingHom.comp
    (katoTheta n)).comp katoFullEquiv.toRingHom

theorem katoEvTheta_apply (n : ℕ) (ρ : FullGroup n →* AlgebraicClosure ℚ_[2]) (s : KatoLam) :
    katoEvTheta n ρ s =
      MonoidAlgebra.lift ℤ_[2] (AlgebraicClosure ℚ_[2]) (FullGroup n) ρ (katoTheta n (katoFullEquiv s)) :=
  rfl

theorem katoEvTheta_C_deltaG (n : ℕ) (ρ : FullGroup n →* AlgebraicClosure ℚ_[2]) :
    katoEvTheta n ρ (PowerSeries.C deltaG) = ρ (-1) := by
  rw [katoEvTheta_apply, show deltaG = MonoidAlgebra.single deltaGen 1 from rfl, katoTheta_deltaGen,
    MonoidAlgebra.lift_single, one_smul]

theorem katoEvTheta_one_add_X (n : ℕ) (ρ : FullGroup n →* AlgebraicClosure ℚ_[2]) :
    katoEvTheta n ρ (1 + PowerSeries.X) = ρ (fullFive n) := by
  rw [katoEvTheta_apply, katoTheta_one_add_X, MonoidAlgebra.lift_single, one_smul]

theorem katoEvTheta_algebraMap (n : ℕ) (ρ : FullGroup n →* AlgebraicClosure ℚ_[2]) (a : ℤ_[2]) :
    katoEvTheta n ρ (algebraMap ℤ_[2] KatoLam a) = algebraMap ℤ_[2] (AlgebraicClosure ℚ_[2]) a := by
  have hc : katoFullEquiv (algebraMap ℤ_[2] KatoLam a) = algebraMap ℤ_[2] fullIwasawaRing a :=
    katoFullAlgEquiv.commutes a
  rw [katoEvTheta_apply, hc, katoTheta_algebraMap, AlgHom.commutes]

/-- `katoEvTheta` read back on `ℤ₂[[T]]` through `τ_{ψm}⁻¹ ∘ katoIncl`. -/
def katoEvThetaAug (ψm : FullGroup 1 →* ℤˣ) (n : ℕ) (ρ : FullGroup n →* AlgebraicClosure ℚ_[2]) :
    PowerSeries ℤ_[2] →+* AlgebraicClosure ℚ_[2] :=
  (katoEvTheta n ρ).comp (((katoPsiTauLam ψm).symm : KatoLam →+* KatoLam).comp katoIncl)

theorem katoIncl_one_add_X : katoIncl (1 + PowerSeries.X) = 1 + PowerSeries.X := by
  rw [map_add, map_one]
  congr 1
  exact PowerSeries.map_X _

theorem katoIncl_C (a : ℤ_[2]) : katoIncl (PowerSeries.C a) = algebraMap ℤ_[2] KatoLam a := by
  rw [katoIncl, PowerSeries.map_C, PowerSeries.algebraMap_apply]

/-- **`katoEvTheta` factors through `katoAug ∘ τ_{ψm}`** when `ρ(−1) = −1`, `ψm(−1) = −1`
(PROVED): it kills `deltaAdd = −τ_{ψm}⁻¹(deltaSub)`. -/
theorem katoEvTheta_eq_aug (ψm : FullGroup 1 →* ℤˣ) (hψm : ψm (-1) = -1) (n : ℕ)
    (ρ : FullGroup n →* AlgebraicClosure ℚ_[2]) (hρm : ρ (-1) = -1) (l : KatoLam) :
    katoEvTheta n ρ l = katoEvThetaAug ψm n ρ (katoAug (katoPsiTauLam ψm l)) := by
  have hadd : katoEvTheta n ρ deltaAdd = 0 := by
    change katoEvTheta n ρ (PowerSeries.C (deltaG + 1)) = 0
    rw [map_add, map_one, map_add, map_one, katoEvTheta_C_deltaG, hρm, neg_add_cancel]
  have hker : katoAug (katoPsiTauLam ψm l - katoIncl (katoAug (katoPsiTauLam ψm l))) = 0 := by
    rw [map_sub, katoAug_katoIncl, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (mem_span_deltaSub_of_katoAug_eq_zero hker)
  have hl : l = (katoPsiTauLam ψm).symm (katoIncl (katoAug (katoPsiTauLam ψm l))) +
      (katoPsiTauLam ψm).symm t * (katoPsiTauLam ψm).symm deltaSub := by
    rw [← map_mul, ← map_add, ht, add_sub_cancel, RingEquiv.symm_apply_apply]
  have hsub : (katoPsiTauLam ψm).symm deltaSub = -deltaAdd := by
    rw [katoPsiTauLam_symm_deltaSub, hψm, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    change -PowerSeries.C deltaG - 1 = -PowerSeries.C (deltaG + 1)
    rw [map_add, map_one]
    ring
  conv_lhs => rw [hl]
  rw [map_add, map_mul, hsub, map_neg, hadd, neg_zero, mul_zero, add_zero]
  rfl

/-- **Lemma (2): the evaluation through `katoTheta` is `katoEvNat`** (PROVED). For a character `ρ`
of `G_n` with `ρ(−1) = −1` and `ρ(5) = ζ⁻¹`, and `ψm` with `ψm(−1) = −1`, `ψm(5) = 1`. -/
theorem katoEvTheta_eq_katoEvNat (ψm : FullGroup 1 →* ℤˣ) (hψm : ψm (-1) = -1)
    (h5 : ψm (fullFive 1) = 1) (n : ℕ) (ρ : FullGroup n →* AlgebraicClosure ℚ_[2])
    (hρm : ρ (-1) = -1) (ζ : katoOddChar) (hρ5 : ρ (fullFive n) = ζ.1⁻¹) :
    katoEvTheta n ρ = katoEvNat ψm ζ := by
  have hX1 : (katoPsiTauLam ψm).symm (1 + PowerSeries.X) = 1 + PowerSeries.X := by
    rw [RingEquiv.symm_apply_eq, katoPsiTauLam_one_add_X ψm h5]
  have hφ1 : katoEvThetaAug ψm n ρ (1 + PowerSeries.X) = (katoOddCharInv ζ).1 := by
    rw [katoEvThetaAug, RingHom.comp_apply, RingHom.comp_apply, katoIncl_one_add_X,
      RingEquiv.coe_toRingHom, hX1, katoEvTheta_one_add_X, hρ5, katoOddCharInv_val]
  have hext : katoEvThetaAug ψm n ρ = katoEvPSNat (katoOddCharInv ζ) := by
    refine katoPowerSeries_ringHom_ext (katoDistNat_isDistinguishedAt (katoExp (katoOddCharInv ζ)))
      _ _ ?_ ?_ (fun a => ?_) ?_
    · have hg : ((katoDistNat (katoExp (katoOddCharInv ζ)) : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) =
          (1 + PowerSeries.X) ^ (2 ^ katoExp (katoOddCharInv ζ)) - 1 := by
        rw [katoDistNat, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
          Polynomial.coe_one, Polynomial.coe_C, map_one, add_comm]
      rw [hg, map_sub, map_pow, map_one, hφ1, katoExp_spec, sub_self]
    · rw [katoEvPSNat_coe, katoDistNat_eval₂_of_pow _ _ (katoExp_spec _)]
    · rw [katoEvThetaAug, RingHom.comp_apply, RingHom.comp_apply, katoIncl_C, RingEquiv.coe_toRingHom,
        show (katoPsiTauLam ψm).symm (algebraMap ℤ_[2] KatoLam a) = algebraMap ℤ_[2] KatoLam a by
          rw [RingEquiv.symm_apply_eq, katoPsiTauLam_algebraMap],
        katoEvTheta_algebraMap, katoEvPSNat_C, IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2]]
      rfl
    · have h1 := hφ1
      rw [map_add, map_one] at h1
      rw [katoEvPSNat_X, katoEvPointNat, ← h1, add_sub_cancel_left]
  refine RingHom.ext fun l => ?_
  rw [katoEvTheta_eq_aug ψm hψm n ρ hρm l, hext]
  rfl

end ZInQ.Manuscript.RC.Even.AppE

import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreBridge
import ZInQKernel.Contrib.CloudB3RC53.DetTateCyclotomic.Equality

/-!
# Appendix E's 2-adic open image gives the binder `serre`, through `det ρ_T = χ_cyc`

`G3b.serreSL2At_of_openImage2` derives `SerreSL2At` from Appendix E's statement
`K16Kato134IVV.SerreOpenImage2 (E_ℓ)`. Its last step, `TateWiring.mem_range_rhoSL_iff`, reads the
statement "an automorphism with `det ρ_T(σ) = 1` fixes `μ_{2^∞}`" in the form of the printed
interface. This file restates that step from the proved identity `det ρ_T = χ_cyc`
(`DetTateCyclotomic.detTateTwoEqCyclotomic`, the Weil pairing), and the bridge with it:

* `mem_range_rhoSL_iff'`: as `TateWiring.mem_range_rhoSL_iff`;
* `serreSL2At_of_openImage2'`: as `G3b.serreSL2At_of_openImage2`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.ThetaE

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)

/-- As `TateWiring.mem_range_rhoSL_iff`, from `det ρ_T = χ_cyc`. -/
theorem mem_range_rhoSL_iff' (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hconv : TateWiring.DetTateTwoCyclotomicConverse E) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]) :
    M ∈ (TateWiring.rhoSL E hconv).range ↔ ∃ σ : PrintsArith.GalQ, TateWiring.tateMatrix E σ = M := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, congrArg Subtype.val hσ⟩
  · rintro ⟨σ, hσ⟩
    have h1 : LinearMap.det (PrintsArith.tateRep E 2 σ) = 1 := by
      rw [← TateWiring.det_tateMatrix, hσ]
      exact M.2
    have hχ : cyclotomicCharacter PrintsArith.Qbar 2 σ.toRingEquiv = 1 :=
      Units.ext (by
        rw [← ZInQ.Contrib.CloudB3RC53.DetTateCyclotomic.detTateTwoEqCyclotomic E σ, h1,
          Units.val_one])
    exact ⟨⟨σ, TateWiring.mem_GalQmu2_iff_cyclotomicCharacter.2 hχ⟩, Subtype.ext hσ⟩

/-- As `G3b.serreSL2At_of_openImage2`, through `mem_range_rhoSL_iff'`. -/
theorem serreSL2At_of_openImage2'
    (hO : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)
        (ZInQ.Contrib.OneProof.Ms7Mx.G3b.ecurve_isElliptic_of_adm hadm)) :
    ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At := by
  intro ℓ hadm hE hconv
  let := ZInQ.Contrib.OneProof.Ms7Mx.G3b.ecurve_isElliptic_of_adm hadm
  obtain ⟨k, hk⟩ := hO ℓ hadm hE
  refine ⟨max k 2, le_max_right _ _, fun M hM => ?_⟩
  obtain ⟨N, hN⟩ := ZInQ.Contrib.OneProof.Ms7Mx.G3b.exists_eq_one_add_of_mem_Γ hM
  let b := PrintsArith.tateBasis (Ecurve ℓ)
  let g : PrintsArith.TateMod (Ecurve ℓ) 2 ≃ₗ[ℤ_[2]] PrintsArith.TateMod (Ecurve ℓ) 2 :=
    LinearEquiv.ofLinearMap (Matrix.toLin b b (M : Matrix (Fin 2) (Fin 2) ℤ_[2]))
      (Matrix.toLin b b ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]) :
        Matrix (Fin 2) (Fin 2) ℤ_[2]))
      (by rw [← Matrix.toLin_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one])
  have hcong : ∀ t, ∃ u, g t = t + (2 : ℤ_[2]) ^ k • u := fun t => by
    refine ⟨(2 : ℤ_[2]) ^ (max k 2 - k) • Matrix.toLin b b N t, ?_⟩
    change Matrix.toLin b b (M : Matrix (Fin 2) (Fin 2) ℤ_[2]) t = _
    rw [hN, map_add, map_smul, Matrix.toLin_one, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_smul, ← pow_add, Nat.add_sub_cancel' (le_max_left k 2)]
  obtain ⟨σ, hσ⟩ := hk g hcong
  refine (mem_range_rhoSL_iff' (Ecurve ℓ) hconv M).2 ⟨σ, ?_⟩
  change LinearMap.toMatrix b b (PrintsArith.tateRep (Ecurve ℓ) 2 σ) = _
  have hrep : PrintsArith.tateRep (Ecurve ℓ) 2 σ =
      Matrix.toLin b b (M : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
    congrArg LinearEquiv.toLinearMap hσ
  rw [hrep, LinearMap.toMatrix_toLin]

end ZInQ.Manuscript.RC.ThetaE

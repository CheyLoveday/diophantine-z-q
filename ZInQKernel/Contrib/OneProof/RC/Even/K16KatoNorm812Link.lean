import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812World
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Psi

/-! # The comparison `Ψ` from the world's layers to Kato's field-level cohomology

For `D` odd, `m = 2^{n+2} D`, the world's layer of `katoZSHgen T ρ hc M D`,
`H¹(Y_n, j_* π^* η_* ((T ⊗ ℤ₂[(ℤ/D)ˣ])/2^k))`, maps to `Ext¹_{Gal(Ω/ℚ(μ_m))}(ℤ, T/2^k)`:
restriction to the generic point of `Y_n` (`katoWorldRes`), the coefficient isomorphism with the
coinduced module (`katoCoindIsoQ`), and Shapiro's lemma for `K_n ⊆ ℚ(μ_m)`
(`katoLCGaloisCoefficient`, with `q = κ_D`).

* `katoWorldToKato T ρ hc M D hodd n k` and `katoWorldToKato_injective` (PROVED).
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M] (D : ℕ) [NeZero D] (hodd : Odd D) (n k : ℕ)

theorem katoMm_ne_zero : 2 ^ (n + 2) * D ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne D)

/-- The algebra `K_n ⟶ ℚ(μ_{2^{n+2} D})`. -/
abbrev katoKnMAlg : Algebra (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
  katoKnCycAlgebra n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)

/-- Restriction to `Gal(Ω/K_n)` commutes with coinduction along `κ_D` (the identity on
functions `(ℤ/D)ˣ → A`). -/
def katoResCoindIso (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoLCRes ℚ (Kn n) katoGTOmega).obj ((galCoindTensor (katoCycD D) (katoCycD_continuous D)).obj A) ≅
      (galCoindTensor (katoPsiQ n D) (katoPsiQ_continuous n D)).obj
        ((katoLCRes ℚ (Kn n) katoGTOmega).obj A) :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- Restricting `T/2^k` from `Gal(Ω/K_n)` to `Gal(Ω/ℚ(μ_m))` is restricting it from `Gal(Ω/ℚ)`. -/
def katoResResIso :
    letI := katoKnMAlg D n
    haveI := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
    (katoLCRes (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega).obj
        ((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k)) ≅
      katoKCoef (katoCycF (2 ^ (n + 2) * D)) T ρ hc k :=
  letI := katoKnMAlg D n
  haveI := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- **The comparison map** from the world's `(n, k)` layer of `katoZSHgen T ρ hc M D` to
`Ext¹_{Gal(Ω/ℚ(μ_{2^{n+2} D}))}(ℤ, T/2^k)`. -/
def katoWorldToKato :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj
        (katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k)) →+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF (2 ^ (n + 2) * D)] katoGTOmega))
        (katoKCoef (katoCycF (2 ^ (n + 2) * D)) T ρ hc k) 1 :=
  letI := katoKnMAlg D n
  haveI := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  haveI := katoKnCyc_isScalarTowerQ n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  haveI : Normal (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Normal.tower_top_of_normal ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
  haveI : FiniteDimensional (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Module.Finite.of_restrictScalars_finite ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
  haveI : Algebra.IsSeparable (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := katoLCFiniteIndex (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega
  (katoExtPostMk₀ (katoResResIso T ρ hc D n k).hom).comp <|
  (katoLCGaloisCoefficient (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega (katoPsiQ n D)
      (katoPsiQ_continuous n D) (katoPsiQ_surjective n D hodd) (katoPsiQ_ker n D hodd)
      ((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k)) 1).symm.toAddMonoidHom.comp
    ((katoExtPostMk₀ ((katoLCRes ℚ (Kn n) katoGTOmega).map (katoCoindIsoQ T D k ρ hc).hom ≫
        (katoResCoindIso D n (katoNATA T ρ hc k)).hom)).comp (katoWorldRes M n _))

/-- **`Ψ` is injective.** -/
theorem katoWorldToKato_injective : Function.Injective (katoWorldToKato T ρ hc M D hodd n k) := by
  intro x y h
  have h1 := katoExt_comp_mk₀_iso_injective (katoResResIso T ρ hc D n k) h
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at h1
  have h2 := AddEquiv.injective _ h1
  have h3 := katoExt_comp_mk₀_iso_injective
    ((katoLCRes ℚ (Kn n) katoGTOmega).mapIso (katoCoindIsoQ T D k ρ hc) ≪≫
      katoResCoindIso D n (katoNATA T ρ hc k)) h2
  exact katoWorldRes_injective M n _ h3

end ZInQ.Manuscript.RC.KatoSupport

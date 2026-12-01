import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisEquivariance
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisUncond

/-! # The coefficient projection, unconditionally

The base-changed projection `U'' ×_{ρ, U', ρ ≫ act γ} U'' ⟶ U''` is split by the sections
`x ↦ (act'' δ x, x)` (`q δ = γ`), so its comparison `π_! ⟶ π_*` is invertible
(`etaleGTU_snd_shriekToStar_isIso`). Hence the trace of a layer of a Galois tower is the
coefficient projection `ℤ[Γ''] → ℤ[Γ]` with no extra hypothesis
(`etaleGTU_tower_matrix`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance etaleGTUHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable {U'' U' U : Scheme.{u}} {ρ : U'' ⟶ U'} {π : U' ⟶ U} [Etale ρ] [Etale π]
  {Γ'' Γ : Type} [Group Γ''] [Group Γ] [Finite Γ''] [Finite Γ]
  (C'' : EtaleGaloisCover (ρ ≫ π) Γ'') (C : EtaleGaloisCover π Γ) (q : Γ'' →* Γ)
  (hq : ∀ δ, C''.act δ ≫ ρ = ρ ≫ C.act (q δ))

/-- The sections `x ↦ (act'' δ x, x)` as lifts of the second projection over `U''`. -/
def etaleGTULift (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) :
    etaleLifts (pullback.snd ρ (ρ ≫ C.act γ)) (etaleGUSelf (𝟙 U'')) :=
  ⟨etaleGEqSec C'' C q hq γ δ, etaleGEqSec_snd C'' C q hq γ δ⟩

omit [Etale π] in
include hq in
/-- **The base-changed projection has invertible comparison `π_! ⟶ π_*`.** -/
theorem etaleGTU_snd_shriekToStar_isIso [IsSeparated ρ] (γ : Γ) :
    IsIso (etaleR1ShriekToStar (pullback.snd ρ (ρ ≫ C.act γ))) := by
  have etaleGTUSndIso : IsIso
      (pullback.snd (etaleGUSelf (𝟙 U'')).hom (pullback.snd ρ (ρ ≫ C.act γ))) := by
    change IsIso (pullback.snd (𝟙 U'') (pullback.snd ρ (ρ ≫ C.act γ)))
    infer_instance
  have hinj : Function.Injective
      (pullback.snd (etaleGUSelf (𝟙 U'')).hom (pullback.snd ρ (ρ ≫ C.act γ))) := by
    intro a b hab
    have e : ∀ c, inv (pullback.snd (etaleGUSelf (𝟙 U'')).hom (pullback.snd ρ (ρ ≫ C.act γ)))
        (pullback.snd (etaleGUSelf (𝟙 U'')).hom (pullback.snd ρ (ρ ≫ C.act γ)) c) = c := by
      intro c
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
      rfl
    rw [← e a, ← e b, hab]
  have hgr : ∀ δ a, pullback.snd (etaleGUSelf (𝟙 U'')).hom (pullback.snd ρ (ρ ≫ C.act γ))
      (etaleR1GraphLeft (pullback.snd ρ (ρ ≫ C.act γ)) (etaleGTULift C'' C q hq γ δ) a) =
        etaleGEqSec C'' C q hq γ δ a := by
    intro δ a
    rw [← Scheme.Hom.comp_apply, etaleR1GraphLeft, pullback.lift_snd]
    rfl
  refine etaleGU_isIso_of_lifts (pullback.snd ρ (ρ ≫ C.act γ)) (𝟙 U'' : U'' ⟶ U'').surjective
    (etaleGTULift C'' C q hq γ) ?_ ?_
  · intro b
    obtain ⟨δ, y, hy⟩ := etaleGEqSec_cover C'' C q hq γ
      (pullback.snd (etaleGUSelf (𝟙 U'')).hom (pullback.snd ρ (ρ ≫ C.act γ)) b)
    exact ⟨δ, y, hinj ((hgr δ y).trans hy)⟩
  · intro i j a b h
    have h' := congrArg (pullback.snd (etaleGUSelf (𝟙 U'')).hom
      (pullback.snd ρ (ρ ≫ C.act γ))) h
    rw [hgr, hgr] at h'
    exact etaleGEqSec_disjoint C'' C q hq γ i j a b h'

include hq in
/-- **The trace of a tower layer is the coefficient projection `ℤ[Γ''] → ℤ[Γ]`**, with no
hypothesis beyond separatedness and invertibility of `ρ_! ⟶ ρ_*`. -/
theorem etaleGTU_tower_matrix [IsSeparated ρ] (hρ : IsIso (etaleR1ShriekToStar ρ)) (γ : Γ)
    (F : EtaleAb U) [Fintype Γ''] [DecidableEq Γ] :
    (etaleGalDecompApp C'' F).inv ≫
      (etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).map
        ((etaleTrCompDirectImageIso ρ π F).hom ≫
          (etaleDirectImage π AddCommGrpCat.{u}).map
            ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleTrRestrictionCompIso ρ π ((etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).inv ≫
      (etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map
        ((etaleGalDecompApp C F).hom ≫
          biproduct.π (fun _ : Γ => ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) γ) ≫
      (etaleTrRestrictionCompIso ρ π F).hom =
    biproduct.desc (fun δ : Γ'' => if q δ = γ then
      𝟙 ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj F) else 0) :=
  etaleGEqTower_matrix C'' C q hq hρ γ (etaleGTU_snd_shriekToStar_isIso C'' C q hq γ) F

end ZInQ.Manuscript.RC.KatoSupport

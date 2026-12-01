import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisTowerUncond

/-! # The coefficient projection as a map of biproducts

Restriction along an étale map preserves finite biproducts
(`etaleGTBRestrictionBiprod`). Hence, under the decompositions
`(ρ ≫ π)^{-1} (ρ ≫ π)_* (ρ ≫ π)^{-1} F ≅ ⨁_{Γ''} (ρ ≫ π)^{-1} F` and
`ρ^{-1} (π^{-1} π_* π^{-1} F) ≅ ρ^{-1} (⨁_Γ π^{-1} F) ≅ ⨁_Γ (ρ ≫ π)^{-1} F`, the trace of a tower
layer is the matrix `(δ, γ) ↦ [q δ = γ]`, i.e. the coefficient map `ℤ[Γ''] → ℤ[Γ]`
(`etaleGTB_tower_biprod`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance etaleGTBHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Restriction along an étale map is additive (local instance). -/
local instance etaleGTBRestriction_additive {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    (etaleOrdinaryRestriction f AddCommGrpCat.{u}).Additive where
  map_add := by
    intro F G a b
    ext V x
    rfl

/-- Restriction along an étale map preserves finite biproducts. -/
def etaleGTBRestrictionBiprod {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] {ι : Type} [Finite ι]
    (H : ι → EtaleAb Y) :
    (etaleOrdinaryRestriction f AddCommGrpCat.{u}).obj (⨁ H) ≅
      ⨁ fun i => (etaleOrdinaryRestriction f AddCommGrpCat.{u}).obj (H i) :=
  (etaleOrdinaryRestriction f AddCommGrpCat.{u}).mapBiproduct H

theorem etaleGTBRestrictionBiprod_hom_π {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] {ι : Type}
    [Finite ι] (H : ι → EtaleAb Y) (i : ι) :
    (etaleGTBRestrictionBiprod f H).hom ≫ biproduct.π _ i =
      (etaleOrdinaryRestriction f AddCommGrpCat.{u}).map (biproduct.π H i) := by
  rw [etaleGTBRestrictionBiprod, Functor.mapBiproduct_hom, biproduct.lift_π]

variable {U'' U' U : Scheme.{u}} {ρ : U'' ⟶ U'} {π : U' ⟶ U} [Etale ρ] [Etale π]
  {Γ'' Γ : Type} [Group Γ''] [Group Γ] [Finite Γ''] [Finite Γ]
  (C'' : EtaleGaloisCover (ρ ≫ π) Γ'') (C : EtaleGaloisCover π Γ) (q : Γ'' →* Γ)
  (hq : ∀ δ, C''.act δ ≫ ρ = ρ ≫ C.act (q δ))

include hq in
/-- **The trace of a tower layer as a map of biproducts**: under the decompositions it is the
matrix `(δ, γ) ↦ [q δ = γ]`, the coefficient map `ℤ[Γ''] → ℤ[Γ]`. -/
theorem etaleGTB_tower_biprod [IsSeparated ρ] (hρ : IsIso (etaleR1ShriekToStar ρ))
    (F : EtaleAb U) [Fintype Γ''] [Fintype Γ] [DecidableEq Γ] :
    (etaleGalDecompApp C'' F).inv ≫
      (etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).map
        ((etaleTrCompDirectImageIso ρ π F).hom ≫
          (etaleDirectImage π AddCommGrpCat.{u}).map
            ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleTrRestrictionCompIso ρ π ((etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).inv ≫
      (etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map (etaleGalDecompApp C F).hom ≫
      (etaleGTBRestrictionBiprod ρ
        (fun _ : Γ => (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
      biproduct.map (fun _ : Γ => (etaleTrRestrictionCompIso ρ π F).hom) =
    biproduct.matrix (fun (δ : Γ'') (γ : Γ) => if q δ = γ then
      𝟙 ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj F) else 0) := by
  apply biproduct.hom_ext
  intro γ
  rw [biproduct.matrix_π]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  rw [biproduct.map_π]
  rw [← Category.assoc (etaleGTBRestrictionBiprod ρ _).hom, etaleGTBRestrictionBiprod_hom_π,
    ← Category.assoc ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map _),
    ← Functor.map_comp]
  exact etaleGTU_tower_matrix C'' C q hq hρ γ F

end ZInQ.Manuscript.RC.KatoSupport

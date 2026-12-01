import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoGenRes
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNaturalT
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.KatoK16HqUSheafH

/-! # Kato's groups `H¹(𝓞_K[1/2], j_* 𝔄)` and restriction to the generic point

Kato (Astérisque 295, §8.2, p. 180) writes `Hq(R, 𝔄)` for `Hq(Spec R, j_* 𝔄)`, where `R` is an
integral domain with fraction field `K`, `𝔄` is a sheaf on `Spec(K)_ét` (identified with a discrete
`Gal(K̄/K)`-module) and `j : Spec K ⟶ Spec R` is the inclusion; for a lattice `T` he puts
`Hq(R, T) = lim_n Hq(R, T/pⁿ)` (p. 181). This file builds these objects for `R = 𝓞_K[1/2]`.

* `katoKEta K` : `j : Spec K ⟶ Spec 𝓞_K[1/2]`.
* `katoKH1 K` : `N ↦ H¹(Spec 𝓞_K[1/2], j_* N)`, a functor of discrete `Gal(Ω/K)`-modules.
* `katoKRes K N` : restriction to the generic point,
  `H¹(𝓞_K[1/2], j_* N) ⟶ H¹(Spec K, N) ≃ Ext¹_{Gal(Ω/K)}(ℤ, N)`.
* `katoKRes_injective` (PROVED).
* `katoKCoef K T ρ hc k` : `T/2^k` restricted to `Gal(Ω/K)`;
  `katoH1Kato K T ρ hc` : Kato's `H¹(𝓞_K[1/2], T) = lim_k H¹(𝓞_K[1/2], j_*(T/2^k))`, as the group of
  compatible families; `katoH1KatoRes` : its levelwise restriction to the generic point.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison
open NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Ring

variable (K : Type) [Field K] [NumberField K] [Algebra K katoGTOmega]
  [Algebra.IsSeparable K katoGTOmega]

/-- `j : Spec K ⟶ Spec 𝓞_K[1/2]`, the inclusion of the generic point. -/
abbrev katoKEta : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))) :=
  k16GenericPoint K 1 one_ne_zero ≫ katoFullOpen K 1

/-- **Kato's `H¹(𝓞_K[1/2], j_* N)`** (§8.2), as a functor of the discrete `Gal(Ω/K)`-module `N`. -/
def katoKH1 : DiscreteGMod (katoGTOmega ≃ₐ[K] katoGTOmega) ⥤ AddCommGrpCat :=
  galoisSheaf (katoKEta K) katoGTOmega ⋙
    etaleK16DegreeZeroFunctor (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))) ⋙
      DerivedCategory.Plus.Q ⋙
        (etaleGamma (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))).rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat 1

/-- The coefficient sheaf `N~` on `Spec K`. -/
abbrev katoKSh (N : DiscreteGMod (katoGTOmega ≃ₐ[K] katoGTOmega)) :
    Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat :=
  (etaleSheafEquiv K katoGTOmega).inverse.obj N

/-- `H¹(𝓞_K[1/2], j_* N) ⟶ H¹(Spec K, N~)` (derived complexes), the canonical arrow of
`katoGenGlobalArrow` on `H¹`. -/
def katoKResH (N : DiscreteGMod (katoGTOmega ≃ₐ[K] katoGTOmega)) :
    (katoKH1 K).obj N ⟶ (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj
      (DerivedCategory.Plus.ι.obj ((etaleGamma (Spec (CommRingCat.of K))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ (katoKSh K N))))) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat 1).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map (katoGenGlobalArrow (katoKEta K) (katoKSh K N)))

/-- Postcomposition with `mk₀ g` on `Ext¹`, as an additive map. -/
def katoExtPostMk₀ {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y Z : C} (g : Y ⟶ Z) :
    Abelian.Ext X Y 1 →+ Abelian.Ext X Z 1 :=
  AddMonoidHom.mk' (fun α => α.comp (Abelian.Ext.mk₀ g) (add_zero 1))
    (fun a b => Abelian.Ext.add_comp a b (Abelian.Ext.mk₀ g) (add_zero 1))

/-- **Restriction to the generic point**
`H¹(𝓞_K[1/2], j_* N) ⟶ H¹(Spec K, N~) ≃ Ext¹_{Gal(Ω/K)}(ℤ, N)`. -/
def katoKRes (N : DiscreteGMod (katoGTOmega ≃ₐ[K] katoGTOmega)) :
    (katoKH1 K).obj N →+ Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[K] katoGTOmega)) N 1 :=
  (katoExtPostMk₀ ((etaleSheafEquiv K katoGTOmega).counitIso.hom.app N)).comp
    ((etaleCohomologyEquiv K katoGTOmega (katoKSh K N) 1).toAddMonoidHom.comp
      ((etaleHqEquivSheafH (Spec (CommRingCat.of K)) 1 (katoKSh K N)).toAddMonoidHom.comp
        (katoKResH K N).hom))

/-- Composition with `mk₀` of an isomorphism is injective on `Ext`. -/
theorem katoExt_comp_mk₀_iso_injective {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y Z : C} {n : ℕ} (e : Y ≅ Z) :
    Function.Injective (fun α : Abelian.Ext X Y n => α.comp (Abelian.Ext.mk₀ e.hom) (add_zero n)) := by
  intro α β h
  have key : ∀ γ : Abelian.Ext X Y n,
      (γ.comp (Abelian.Ext.mk₀ e.hom) (add_zero n)).comp (Abelian.Ext.mk₀ e.inv) (add_zero n) = γ := by
    intro γ
    rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀,
      e.hom_inv_id, Abelian.Ext.comp_mk₀_id]
  have h' := congrArg (fun γ => γ.comp (Abelian.Ext.mk₀ e.inv) (add_zero n)) h
  simp only at h'
  rw [key, key] at h'
  exact h'

/-- **Restriction to the generic point is injective.** -/
theorem katoKRes_injective (N : DiscreteGMod (katoGTOmega ≃ₐ[K] katoGTOmega)) :
    Function.Injective (katoKRes K N) := by
  intro x y h
  have h1 := katoExt_comp_mk₀_iso_injective ((etaleSheafEquiv K katoGTOmega).counitIso.app N) h
  have h2 := (etaleCohomologyEquiv K katoGTOmega (katoKSh K N) 1).injective h1
  have h3 := (etaleHqEquivSheafH (Spec (CommRingCat.of K)) 1 (katoKSh K N)).injective h2
  exact katoGenGlobalArrow_H1_injective (katoKEta K) (katoKSh K N) h3

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ) [IsScalarTower ℚ K katoGTOmega]

/-- `T/2^k`, restricted to `Gal(Ω/K)`. -/
abbrev katoKCoef (k : ℕ) : DiscreteGMod (katoGTOmega ≃ₐ[K] katoGTOmega) :=
  (katoLCRes ℚ K katoGTOmega).obj (katoNATA T ρ hc k)

/-- **Kato's `H¹(𝓞_K[1/2], T) = lim_k H¹(𝓞_K[1/2], j_*(T/2^k))`** (§8.2, p. 181), as the group of
compatible families. -/
def katoH1Kato : AddSubgroup (∀ k : ℕ, (katoKH1 K).obj (katoKCoef K T ρ hc k)) where
  carrier := {x | ∀ k, ((katoKH1 K).map ((katoLCRes ℚ K katoGTOmega).map (katoNATτ T ρ hc k))).hom
    (x (k + 1)) = x k}
  zero_mem' k := by simp
  add_mem' {x y} hx hy k := by simp [hx k, hy k]
  neg_mem' {x} hx k := by simp [hx k]

/-- Levelwise restriction of Kato's `H¹(𝓞_K[1/2], T)` to the generic point. -/
def katoH1KatoRes (x : katoH1Kato K T ρ hc) (k : ℕ) :
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[K] katoGTOmega)) (katoKCoef K T ρ hc k) 1 :=
  katoKRes K (katoKCoef K T ρ hc k) (x.1 k)

/-- Levelwise restriction is injective on Kato's `H¹(𝓞_K[1/2], T)`. -/
theorem katoH1KatoRes_injective : Function.Injective (katoH1KatoRes K T ρ hc) := by
  intro x y h
  apply Subtype.ext
  funext k
  exact katoKRes_injective K _ (congrFun h k)

end Ring

end ZInQ.Manuscript.RC.KatoSupport

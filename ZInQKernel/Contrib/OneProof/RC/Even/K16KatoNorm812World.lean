import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Kato

/-! # The world's layer groups, restricted to the generic point

The layer `katoKOKatoObj M q n F = H^q(Spec 𝓞_{K_n}[1/2], j_* π^* F)` (`K_n = ℚ(ζ_{2^{n+2}})`,
`π : U_n ⟶ U` the cyclotomic cover over `ℤ[1/(2M)]`, `j` the open immersion `U_n ⟶ Y_n`). For
`F = katoKOSheaf M A = η_*(A~)` (`η : Spec ℚ ⟶ U`) we build the restriction to the generic point
of `Y_n`:
`H¹(Y_n, j_* π^* η_* A~) ⟶ H¹(U_n, π^* η_* A~) ≅ H¹(U_n, η_{n*} ε^* A~) ⟶ H¹(Spec K_n, ε^* A~)
  ≃ Ext¹_{Gal(Ω/K_n)}(ℤ, Res A)`,
and prove it injective (`katoWorldRes_injective`, PROVED).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison
open NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- `H¹` of a map of étale sheaves on `X` (derived sections, single complexes). -/
abbrev katoH1Map {X : Scheme.{0}} {F G : EtaleAb X} (φ : F ⟶ G) :
    (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj (DerivedCategory.Plus.ι.obj
        ((etaleGamma X).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)))) ⟶
      (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj (DerivedCategory.Plus.ι.obj
        ((etaleGamma X).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G)))) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat 1).map (DerivedCategory.Plus.ι.map
    ((etaleGamma X).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X φ))))

theorem katoH1Map_injective_of_iso {X : Scheme.{0}} {F G : EtaleAb X} (e : F ≅ G) :
    Function.Injective (katoH1Map e.hom) := by
  let Φ : EtaleAb X ⥤ AddCommGrpCat := etaleK16DegreeZeroFunctor X ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat 1
  intro x y hxy
  have k : ∀ z, (Φ.mapIso e).inv ((Φ.mapIso e).hom z) = z := fun z => by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
    rfl
  have h2 : (Φ.mapIso e).hom x = (Φ.mapIso e).hom y := hxy
  rw [← k x, ← k y, h2]

/-- A composite of injective group homomorphisms is injective. -/
theorem katoInj_comp {A B C : AddCommGrpCat} {f : A ⟶ B} {g : B ⟶ C} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (f ≫ g) := by
  intro x y hxy
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hxy
  exact hf (hg hxy)

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- The coefficient sheaf `ε^* A~` on `Spec K_n`. -/
abbrev katoWorldSh (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    EtaleAb (Spec (CommRingCat.of (Kn n))) :=
  (etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat).obj
    ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)

/-- `H¹(Y_n, j_* π^* η_* A~) ⟶ H¹(Spec K_n, ε^* A~)` (derived complexes). -/
def katoWorldResH (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj A) ⟶
      (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj (DerivedCategory.Plus.ι.obj
        ((etaleGamma (Spec (CommRingCat.of (Kn n)))).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ (katoWorldSh n A))))) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
      (katoGenGlobalArrow (katoFullOpen (Kn n) M)
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat).obj ((katoKOSheaf M).obj A)))) ≫
    katoH1Map ((katoGTBaseChange n M).app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)).hom ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
        (katoGenGlobalArrow (katoGTEtaN n M) (katoWorldSh n A)))

theorem katoWorldResH_injective (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    Function.Injective (katoWorldResH M n A) := by
  exact katoInj_comp (katoGenGlobalArrow_H1_injective _ _)
    (katoInj_comp (katoH1Map_injective_of_iso _) (katoGenGlobalArrow_H1_injective _ _))

/-- **The world's layer, restricted to the generic point of `Y_n`**:
`H¹(Y_n, j_* π^* η_* A~) ⟶ Ext¹_{Gal(Ω/K_n)}(ℤ, Res A)`. -/
def katoWorldRes (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj A) →+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[Kn n] katoGTOmega))
        ((katoLCRes ℚ (Kn n) katoGTOmega).obj A) 1 :=
  (katoExtPostMk₀ ((katoLCResIso ℚ (Kn n) katoGTOmega).app A).inv).comp
    ((etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A) 1).toAddMonoidHom.comp
      ((etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A)).toAddMonoidHom.comp
        (katoWorldResH M n A).hom))

/-- **Restriction of the world's layer to the generic point is injective.** -/
theorem katoWorldRes_injective (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    Function.Injective (katoWorldRes M n A) := by
  intro x y h
  have h1 := katoExt_comp_mk₀_iso_injective ((katoLCResIso ℚ (Kn n) katoGTOmega).app A).symm h
  have h2 := (etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A) 1).injective h1
  have h3 := (etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A)).injective h2
  exact katoWorldResH_injective M n A h3

end ZInQ.Manuscript.RC.KatoSupport

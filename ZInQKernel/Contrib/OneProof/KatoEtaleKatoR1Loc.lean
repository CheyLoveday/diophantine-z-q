import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNatural
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalObjects
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericPointAt2

/-! # Kato's localisation map on the natural global module

Notation as in `KatoEtaleKatoObjects`, `KatoEtaleKatoLocalObjects` and `KatoEtaleGenericPointAt2`:
`A_m` a tower of discrete `Gal(ℚ̄/ℚ)`-modules killed by `2^m`, `B_m = Res_ι A_m` (restriction to the
decomposition group at `2`).

* `katoR1LocT M q n N`: the coefficient-form local restriction on `H^q`,
  `H^q(Y, j_* (N ⊗ ℤ[G_n])~) ⟶ H^q(Spec ℚ₂, ((Res_ι N) ⊗ ℤ[G_n])~)` (`katoGPLocResT`), with its
  compatibilities with the coefficient projection (`katoR1LocT_proj`), coefficient maps
  (`katoR1LocT_naturality`) and translations (`katoR1LocT_translate`).
* `katoR1Level M q A n m`: the level map
  `H^q(Y_n, j_{n*} π_n^{-1} Ã_m) ⟶ H^q(Spec L'_n, ε_n^{-1} B̃_m)` obtained from `katoR1LocT`
  through the level isomorphisms `katoKOPsiIso` (global, re-normalised by `katoKOC n`) and
  `katoKLPsiIso` (local); `katoR1Level_isHom`: it commutes with the corestrictions, the coefficient
  maps and the natural actions.
* `katoR1LocGen`: the induced `Λ`-linear map of double limits
  `katoNAHMod ⟶ katoKLHMod`; `katoR1KatoLoc`: for the glue's coefficients `A_m = concA E χ hχ m`,
  `katoNAH M E χ hχ q →ₗ[Λ] katoKLHlocKato E χ hχ q`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

universe u v

section Square

variable {C : Type u} [Category.{v} C]

/-- **Transport of a commutative square along isomorphisms.** If `u ≫ e₂ = e₁ ≫ u'`,
`w ≫ e₄ = e₃ ≫ w'` and `T₁ ≫ w' = u' ≫ T₂`, then the transported maps `e₁ ≫ T₁ ≫ e₃⁻¹` and
`e₂ ≫ T₂ ≫ e₄⁻¹` intertwine `u` and `w`. -/
theorem katoR1_square {P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ : C} (e₁ : P₁ ≅ Q₁) (e₂ : P₂ ≅ Q₂) (e₃ : P₃ ≅ Q₃)
    (e₄ : P₄ ≅ Q₄) (u : P₁ ⟶ P₂) (u' : Q₁ ⟶ Q₂) (w : P₃ ⟶ P₄) (w' : Q₃ ⟶ Q₄) (T₁ : Q₁ ⟶ Q₃)
    (T₂ : Q₂ ⟶ Q₄) (hu : u ≫ e₂.hom = e₁.hom ≫ u') (hw : w ≫ e₄.hom = e₃.hom ≫ w')
    (hT : T₁ ≫ w' = u' ≫ T₂) :
    (e₁.hom ≫ T₁ ≫ e₃.inv) ≫ w = u ≫ e₂.hom ≫ T₂ ≫ e₄.inv := by
  have hw' : e₃.inv ≫ w = w' ≫ e₄.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, hw', ← Category.assoc T₁, hT, Category.assoc,
    ← Category.assoc e₁.hom, ← hu, Category.assoc]

end Square

section LocT

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- **The coefficient-form local restriction on `H^q`**:
`H^q(Y, j_* (N ⊗ ℤ[G_n])~) ⟶ H^q(Spec ℚ₂, ((Res_ι N) ⊗ ℤ[G_n])~)`. -/
def katoR1LocT (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) ⟶
      (katoKLHq q).obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
        (katoLCResDecomp.obj N)) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map (katoGPLocResT M n N))

/-- Apply `H^q` to an identity of derived maps out of `RΓ(Y, j_* -)`. -/
theorem katoR1LocT_of_derived {N₁ N₂ : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    {N₃ N₄ : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)} (a : N₁ ⟶ N₂)
    (b : N₃ ⟶ N₄)
    (L₁ : (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((katoKOSheaf M).obj N₁)))) ⟶ katoLCCoeffFun.obj N₃)
    (L₂ : (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((katoKOSheaf M).obj N₂)))) ⟶ katoLCCoeffFun.obj N₄)
    (h : (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).map ((katoKOSheaf M).map a)))) ≫ L₂ = L₁ ≫ katoLCCoeffFun.map b) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
        (DerivedCategory.Plus.ι.map L₁) ≫ (katoKLHq q).map b =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map a) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
          (DerivedCategory.Plus.ι.map L₂) := by
  have h' := congrArg (fun φ => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map φ)) h
  simp only [Functor.map_comp] at h'
  rw [katoKOHqY_map]
  exact h'.symm

/-- **Coefficient projection.** -/
theorem katoR1LocT_proj (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1LocT M q (n + 1) N ≫ (katoKLHq q).map ((katoKLProj n).app (katoLCResDecomp.obj N)) =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app N)) ≫
        katoR1LocT M q n N :=
  katoR1LocT_of_derived M q _ _ _ _
    (katoGPLocResOf_comm M _ _ _ _ _ _ _ _ _ _ (katoKOBProj n) (katoKLProj n) N
      (by ext f; funext y; rfl))

/-- `Res_ι` and `- ⊗ ℤ[G_n]` commute naturally in the coefficients. -/
theorem katoR1_resTensor_nat (n : ℕ) {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a : N ⟶ N') :
    katoLCResDecomp.map ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map a) ≫
        (katoLCResTensorIso n).inv.app N' =
      (katoLCResTensorIso n).inv.app N ≫
        (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (katoLCResDecomp.map a) :=
  (katoLCResTensorIso n).inv.naturality a

/-- **Coefficient maps.** -/
theorem katoR1LocT_naturality (n : ℕ) {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a : N ⟶ N') :
    katoR1LocT M q n N ≫ (katoKLHq q).map
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (katoLCResDecomp.map a)) =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map a)) ≫
        katoR1LocT M q n N' := by
  refine katoR1LocT_of_derived M q _ _ _ _ ?_
  have h1 := katoGPLocRes_naturality M ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map a)
  have h2 := congrArg katoLCCoeffFun.map (katoR1_resTensor_nat n a)
  rw [Functor.map_comp, Functor.map_comp] at h2
  change _ ≫ katoGPLocRes M _ ≫ katoLCCoeffFun.map ((katoLCResTensorIso n).inv.app N') =
    (katoGPLocRes M _ ≫ katoLCCoeffFun.map ((katoLCResTensorIso n).inv.app N)) ≫ _
  rw [reassoc_of% h1, Category.assoc]
  exact congrArg (fun φ => katoGPLocRes M _ ≫ φ) h2

/-- **Translations.** -/
theorem katoR1LocT_translate (n : ℕ) (γ : katoTowG n)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1LocT M q n N ≫ (katoKLHq q).map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
          (katoLCResDecomp.obj N)) =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
          ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N)) ≫
        katoR1LocT M q n N :=
  katoR1LocT_of_derived M q _ _ _ _ (katoGPLocResT_translate M n γ N)

end LocT

section Levels

variable (M : ℕ) [NeZero M] (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
  (t : ∀ m, A (m + 1) ⟶ A m)

/-- `B_m = Res_ι A_m`. -/
abbrev katoR1B (m : ℕ) : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  katoLCResDecomp.obj (A m)

/-- `Res_ι A_{m+1} ⟶ Res_ι A_m`. -/
abbrev katoR1u (m : ℕ) : katoR1B A (m + 1) ⟶ katoR1B A m :=
  katoLCResDecomp.map (t m)

/-- **The level map** `H^q(Y_n, j_{n*} π_n^{-1} Ã_m) ⟶ H^q(Spec L'_n, ε_n^{-1} B̃_m)`, the
coefficient-form local restriction `katoR1LocT` read through `katoKOPsiIso` and `katoKLPsiIso`. -/
def katoR1LevelHom (n m : ℕ) : katoKOLevel M q A n m ⟶ katoKLLevel q (katoR1B A) n m :=
  (katoKOPsiIso M q n (A m)).hom ≫ katoR1LocT M q n (A m) ≫ (katoKLPsiIso q n (katoR1B A m)).inv

/-- The level maps as additive maps. -/
def katoR1Level (n m : ℕ) : katoKOLevel M q A n m →+ katoKLLevel q (katoR1B A) n m :=
  (katoR1LevelHom M q A n m).hom

theorem katoR1Level_apply (n m : ℕ) (x : katoKOLevel M q A n m) :
    katoR1Level M q A n m x = (katoKLPsiIso q n (katoR1B A m)).inv
      ((katoR1LocT M q n (A m)) ((katoKOPsiIso M q n (A m)).hom x)) :=
  rfl

/-- Corestrictions. -/
theorem katoR1LevelHom_cor (n m : ℕ) :
    katoR1LevelHom M q A (n + 1) m ≫
        katoKLCor q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) =
      katoKOCor M q n ((katoKOSheaf M).obj (A m)) ≫ katoR1LevelHom M q A n m :=
  katoR1_square _ _ _ _ _ _ _ _ _ _ (katoKOPsiIso_cor M q n (A m))
    (katoKLPsiIso_cor q n (katoR1B A m)) (katoR1LocT_proj M q n (A m))

/-- Coefficient maps. -/
theorem katoR1LevelHom_coeff (n m : ℕ) :
    katoR1LevelHom M q A n (m + 1) ≫
        katoKLKatoMap q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map (katoR1u A t m)) =
      katoKOKatoMap M q n ((katoKOSheaf M).map (t m)) ≫ katoR1LevelHom M q A n m :=
  katoR1_square _ _ _ _ _ _ _ _ _ _ (katoKOPsiIso_naturality M q n (t m))
    (katoKLPsiIso_naturality q n (katoR1u A t m)) (katoR1LocT_naturality M q n (t m))

/-- Natural actions: `[σ]` on Kato's global level (`katoKOActK σ⁻¹`) and on Kato's local level
(`katoKLActK σ`). -/
theorem katoR1LevelHom_act (n m : ℕ) (σ : katoTowG n) :
    katoR1LevelHom M q A n m ≫
        katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) =
      katoKOActK M q n σ⁻¹ ((katoKOSheaf M).obj (A m)) ≫ katoR1LevelHom M q A n m :=
  katoR1_square _ _ _ _ _ _ _ _ _ _ (katoKOPsiIso_action M q n σ⁻¹ (A m))
    (katoKLPsiIso_action q n σ (katoR1B A m)) (katoR1LocT_translate M q n σ⁻¹ (A m))

variable {A} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

include hA in
theorem katoR1B_tors (m : ℕ) (x : (katoR1B A m).obj.V) : (2 ^ m : ℕ) • x = 0 :=
  hA m x

/-- **The level maps commute with corestrictions, coefficient maps and the natural actions.** -/
theorem katoR1Level_isHom :
    KatoKOIsHom (tn := katoKOTn M q A) (tm := katoKOTm M q A t) (ψ := katoNAKatoPsi M q hA)
      (tn' := katoKLTn q (katoR1B A)) (tm' := katoKLTm q (katoR1B A) (katoR1u A t))
      (ψ' := katoKLKatoPsi q (katoR1B_tors hA)) (katoR1Level M q A) where
  fst n m x := by
    have h := congrArg (fun φ => φ.hom x) (katoR1LevelHom_cor M q A n m)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h
  snd n m x := by
    have h := congrArg (fun φ => φ.hom x) (katoR1LevelHom_coeff M q A t n m)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h
  act n m l x := by
    refine katoKOLevelAct_compat m (katoKOLevel_torsion M q hA n m)
      (katoKLLevel_torsion q (katoR1B_tors hA) n m) (katoNAKatoG M q A n m)
      (katoKLKatoG q (katoR1B A) n m) (katoR1Level M q A n m) (MonoidHom.id _) dvd_rfl
      (RingHom.id _) (fun γ r => ?_) (fun γ y => ?_) _ x
    · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
      congr 1
      exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
        (Subsingleton.elim (RingHom.id _) _)
    · have h := congrArg (fun φ => φ.hom y)
        (katoR1LevelHom_act M q A n m ((deltaCChi n).symm γ))
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
      rw [katoNAKatoG_apply, katoKLKatoG_apply]
      exact h.symm

/-- **Kato's localisation map on the natural global module** (general coefficients): the
`Λ`-linear map of double limits induced by the level maps `katoR1Level`. -/
def katoR1LocGen :
    katoNAHMod M q t hA →ₗ[fullIwasawaRing] katoKLHMod q (katoR1u A t) (katoR1B_tors hA) :=
  katoKODblLin (katoNAKato_compat M q t hA) (katoKLKato_compat q (katoR1u A t) (katoR1B_tors hA))
    (katoR1Level M q A) (katoR1Level_isHom M q t hA)

theorem katoR1LocGen_apply (x : katoNAHMod M q t hA) (n m : ℕ) :
    ((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH q (katoR1B A) (katoR1u A t)).1 n m =
      katoR1Level M q A n m ((x : katoKOH M q A t).1 n m) :=
  rfl

end Levels

end ZInQ.Manuscript.RC.KatoSupport

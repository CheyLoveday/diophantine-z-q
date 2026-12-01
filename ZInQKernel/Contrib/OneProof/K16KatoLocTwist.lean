import ZInQKernel.Contrib.OneProof.K16KatoLocRes

/-!
# Descent along arbitrary coefficient maps at level `n`, and its compatibility with `loc₂`

Notation as in `K16KatoLocRes`. For a level `n` and a coefficient map `φ` out of the Shapiro form
`A_m ⊗ ℤ[G_n]` (for instance the augmentation, or the augmentation after a pointwise twist):

* `katoGlobDescG M q n φ`: the level-`n` Shapiro isomorphism `katoKOPsiIso n` followed by
  `H^q(Y, j_* φ)`; `katoLocDescG q n φ₂`: the local analogue (`katoKLPsiIso n`, then `H^q(φ₂)`).
* **`katoLocDescG_level`** (PROVED): if `φ₂` is `φ` read through `Res_ι` (`hφ`), then
  `katoLocDescG φ₂ (katoR1Level y) = katoLocRes2 (katoGlobDescG φ y)` — `loc₂` commutes with the
  descent along `φ`, at every level, for C2's localisation (no translation `τ′` enters).
* `katoGlobDescG_map` / `katoLocDescG_map`: naturality along coefficient maps of the towers.
* `katoGlobDescG_tn` / `katoLocDescG_tn`: descent from level `n` of the corestriction of a
  level-`(n+1)` class is descent at level `n+1` along `proj ≫ φ`.
* `katoKOBProj_sum`, `katoKLProj_sum`: the augmentation after the fibre-sum projection is the
  augmentation; hence `katoGlobDesc_tn` / `katoLocDesc_tn`: the level-`0` descended classes of a
  tower element are its level-`1` augmented classes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section FibSum

/-- Summing the fibre sums is summing. -/
theorem katoFibSum_sum {Γ Γp V : Type*} [Finite Γ] [Finite Γp] [DecidableEq Γp] [AddCommGroup V] (π : Γ → Γp)
    (f : Γ → V) : ∑ᶠ y, (∑ᶠ x, if π x = y then f x else 0) = ∑ᶠ x, f x := by
  have : Fintype Γ := Fintype.ofFinite Γ
  have : Fintype Γp := Fintype.ofFinite Γp
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **The augmentation after the fibre-sum projection is the augmentation** (global). -/
theorem katoKOBProj_sum (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKOBProj n).app N ≫ (galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N =
      (galCoindSum (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1))).app N := by
  classical
  ext f
  change (∑ᶠ y, (∑ᶠ x, if katoTowRes n x = y then f x else 0)) = ∑ᶠ x, f x
  exact katoFibSum_sum (katoTowRes n) f

/-- **The augmentation after the fibre-sum projection is the augmentation** (local). -/
theorem katoKLProj_sum (n : ℕ) (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoKLProj n).app N ≫ (galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app N =
      (galCoindSum (katoLCQ2 (n + 1)) (katoLCQ2_continuous (n + 1))).app N := by
  classical
  ext f
  change (∑ᶠ y, (∑ᶠ x, if katoTowRes n x = y then f x else 0)) = ∑ᶠ x, f x
  exact katoFibSum_sum (katoTowRes n) f

end FibSum

section Gen

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- **Global descent along `φ` at level `n`**: `katoKOPsiIso n`, then `H^q(Y, j_* φ)`. -/
def katoGlobDescG (n m : ℕ) {N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ N') :
    katoKOLevel M q A n m →+ (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj N') :=
  ((katoKOPsiIso M q n (A m)).hom ≫ (katoK16HqY ℚ M q).map ((katoKOSheaf M).map φ)).hom

variable (A) in
/-- **Local descent along `φ₂` at level `n`**: `katoKLPsiIso n`, then `H^q(φ₂)`. -/
def katoLocDescG (n m : ℕ) {N₂ : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (φ₂ : (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoR1B A m) ⟶ N₂) :
    katoKLLevel q (katoR1B A) n m →+ (katoKLHq q).obj N₂ :=
  ((katoKLPsiIso q n (katoR1B A m)).hom ≫ (katoKLHq q).map φ₂).hom

/-- **`loc₂` commutes with descent along a coefficient map**, at every level. -/
theorem katoLocDescG_level (n m : ℕ) {N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ N')
    (φ₂ : (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoR1B A m) ⟶
      katoLCResDecomp.obj N')
    (hφ : (katoLCResTensorIsoOf (katoLCQ2 n) (katoLCQ2_continuous n) (katoGBQ n)
      (katoGBQ_continuous n) (katoLCQ2_eq_comp n)).inv.app (A m) ≫ φ₂ = katoLCResDecomp.map φ)
    (y : katoKOLevel M q A n m) :
    katoLocDescG q A n m φ₂ (katoR1Level M q A n m y) =
      (katoLocRes2 M q N').hom (katoGlobDescG M q n m φ y) := by
  have hL : (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).map ((katoKOSheaf M).map φ)))) ≫ katoGPLocRes M N' =
      katoGPLocResT M n (A m) ≫ katoLCCoeffFun.map φ₂ := by
    refine (katoGPLocRes_naturality M φ).trans ?_
    change _ = (katoGPLocRes M _ ≫ katoLCCoeffFun.map _) ≫ katoLCCoeffFun.map φ₂
    rw [Category.assoc, ← Functor.map_comp, hφ]
  have h := katoR1LocT_of_derived M q φ φ₂ (katoGPLocResT M n (A m)) (katoGPLocRes M N') hL
  have h' := congrArg (fun g => g.hom ((katoKOPsiIso M q n (A m)).hom y)) h
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h'
  rw [katoR1Level_apply]
  simp only [katoLocDescG, katoGlobDescG, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply, Iso.inv_hom_id_apply]
  exact h'

variable {A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- **Naturality of global descent** along a coefficient map `f : A_m ⟶ A'_m`. -/
theorem katoGlobDescG_map (n m : ℕ) (f : A m ⟶ A' m) {N' N'' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ N')
    (φ' : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A' m) ⟶ N'') (g : N' ⟶ N'')
    (hsq : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map f ≫ φ' = φ ≫ g)
    (y : katoKOLevel M q A n m) :
    katoGlobDescG M q n m φ' ((katoKOKatoMap M q n ((katoKOSheaf M).map f)).hom y) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map g)).hom (katoGlobDescG M q n m φ y) := by
  have h1 := congrArg (fun F => F.hom y) (katoKOPsiIso_naturality M q n f)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h1
  simp only [katoGlobDescG, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [h1]
  have h3 := congrArg (fun F => ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map F)).hom
    ((katoKOPsiIso M q n (A m)).hom y)) hsq
  simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply] at h3
  exact h3

/-- **Corestriction**: descent at level `n` of the corestriction of a level-`(n+1)` class is
descent at level `n+1` along `proj ≫ φ`. -/
theorem katoGlobDescG_tn (n m : ℕ) {N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ N')
    (y : katoKOLevel M q A (n + 1) m) :
    katoGlobDescG M q n m φ (katoKOTn M q A n m y) =
      katoGlobDescG M q (n + 1) m ((katoKOBProj n).app (A m) ≫ φ) y := by
  have h := congrArg (fun F => F.hom y) (katoKOPsiIso_cor M q n (A m))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  simp only [katoGlobDescG, katoKOTn, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply, Functor.map_comp]
  rw [h]

variable (A) in
/-- **Corestriction**, local. -/
theorem katoLocDescG_tn (n m : ℕ)
    {N₂ : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (φ₂ : (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoR1B A m) ⟶ N₂)
    (y : katoKLLevel q (katoR1B A) (n + 1) m) :
    katoLocDescG q A n m φ₂ (katoKLTn q (katoR1B A) n m y) =
      katoLocDescG q A (n + 1) m ((katoKLProj n).app (katoR1B A m) ≫ φ₂) y := by
  have h := congrArg (fun F => F.hom y) (katoKLPsiIso_cor q n (katoR1B A m))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  simp only [katoLocDescG, katoKLTn, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply, Functor.map_comp]
  rw [h]

/-- **The level-`0` descended global class is the level-`1` augmented class.** -/
theorem katoGlobDesc_tn (m : ℕ) (y : katoKOLevel M q A 1 m) :
    katoGlobDesc M q m (katoKOTn M q A 0 m y) =
      katoGlobDescG M q 1 m ((galCoindSum (katoGBQ 1) (katoGBQ_continuous 1)).app (A m)) y := by
  have h := katoGlobDescG_tn M q 0 m ((galCoindSum (katoGBQ 0) (katoGBQ_continuous 0)).app (A m)) y
  rw [katoKOBProj_sum] at h
  exact h

variable (A) in
/-- **The level-`0` descended local class is the level-`1` augmented class.** -/
theorem katoLocDesc_tn (m : ℕ) (y : katoKLLevel q (katoR1B A) 1 m) :
    katoLocDesc q A m (katoKLTn q (katoR1B A) 0 m y) =
      katoLocDescG q A 1 m ((galCoindSum (katoLCQ2 1) (katoLCQ2_continuous 1)).app (katoR1B A m)) y := by
  have h := katoLocDescG_tn q A 0 m
    ((galCoindSum (katoLCQ2 0) (katoLCQ2_continuous 0)).app (katoR1B A m)) y
  rw [katoKLProj_sum] at h
  exact h

/-- `φ` read through `Res_ι` on the local Shapiro form at level `n`. -/
def katoResCoeff (n m : ℕ) {N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ N') :
    (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoR1B A m) ⟶
      katoLCResDecomp.obj N' :=
  (katoLCResTensorIsoOf (katoLCQ2 n) (katoLCQ2_continuous n) (katoGBQ n)
      (katoGBQ_continuous n) (katoLCQ2_eq_comp n)).hom.app (A m) ≫ katoLCResDecomp.map φ

/-- **`loc₂` commutes with descent along `φ`** (with the canonical local reading of `φ`). -/
theorem katoLocDescG_level' (n m : ℕ) {N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ N')
    (y : katoKOLevel M q A n m) :
    katoLocDescG q A n m (katoResCoeff n m φ) (katoR1Level M q A n m y) =
      (katoLocRes2 M q N').hom (katoGlobDescG M q n m φ y) :=
  katoLocDescG_level M q n m φ _ (Iso.inv_hom_id_app_assoc _ _ _) y

section Lvl

variable {A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {t : ∀ m, A (m + 1) ⟶ A m}
  {t' : ∀ m, A' (m + 1) ⟶ A' m} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)
  (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- The components of `katoNAHModMap` (coefficient maps of towers, e.g. `katoZDPhiH`). -/
theorem katoNAHModMap_lvl {f : ∀ m, A m ⟶ A' m} (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m)
    (x : katoNAHMod M q t hA) (n m : ℕ) :
    (((katoNAHModMap M q hA hA' hf).hom x : katoNAHMod M q t' hA') : katoKOH M q A' t').1 n m =
      (katoKOKatoMap M q n ((katoKOSheaf M).map (f m))).hom ((x : katoKOH M q A t).1 n m) :=
  rfl

/-- The components of `katoNAHModIsoOfTower` (e.g. `katoTwTowerIso`). -/
theorem katoNAHModIsoOfTower_lvl (e : ∀ m, A m ≅ A' m)
    (he : ∀ m, (e (m + 1)).hom ≫ t' m = t m ≫ (e m).hom) (x : katoNAHMod M q t hA) (n m : ℕ) :
    (((katoNAHModIsoOfTower M q hA hA' e he).hom.hom x : katoNAHMod M q t' hA') :
        katoKOH M q A' t').1 n m =
      (katoKOKatoMap M q n ((katoKOSheaf M).map (e m).hom)).hom ((x : katoKOH M q A t).1 n m) :=
  rfl

end Lvl

end Gen

end ZInQ.Manuscript.RC.KatoSupport

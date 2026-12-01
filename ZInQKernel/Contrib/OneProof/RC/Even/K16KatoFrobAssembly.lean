import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoFrobCompat
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Tail
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Nat
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoLCShapiroGalois

/-! # Assembly of the Frobenius compatibility (C4)

* `katoLCGaloisCoefficient_comp_mk₀` : the coefficient isomorphism is natural in the module (PROVED).
* `katoCycD_eq_unitMod` : `κ_m(g) = ℓ` forces `κ_D(g) = ℓ` for `D ∣ m` (PROVED).
* `katoKnCoef_worldRes_act` : through restriction to the generic point and the coefficient isomorphism for
  `ℚ ⊆ K_n`, the world's action `katoKOActK τ` is the translation by `τ` (PROVED from the Shapiro comparison
  hypothesis `hD`, the step from `Y_n` to `U_n`, the tail equivariance `katoWorldResTail_equivariant` and the
  field-level equivariance `katoGTFieldShapiro_equivariant`).
* `katoFrobCompat_of` : **`KatoFrobCompat T ρ hc M D hodd katoFieldConj`**, from `hD` (étale Shapiro equals Galois
  Shapiro for `ℚ ⊆ K_n`) and `hWR` (naturality of `katoWorldRes` in the coefficient) (PROVED).
* `KatoLCShapiroGaloisKn` : the statement `hD`; `katoFrobCompat_of_shapiro` : the same with `hWR` discharged by
  `katoWorldRes_natural` (PROVED).
* **`katoFrobCompat`** : `KatoFrobCompat T ρ hc M D hodd katoFieldConj` for every `M` and odd `D`, with `hD` discharged
  by `katoLCShapiroGaloisKn_proof` (PROVED, no hypotheses).
-/

open AlgebraicGeometry CategoryTheory Abelian
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb


/-- `katoExtPostMk₀` is composition with `mk₀`. -/
theorem katoFCPost_apply {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y Z : C} (g : Y ⟶ Z)
    (x : Abelian.Ext X Y 1) : katoExtPostMk₀ g x = x.comp (Abelian.Ext.mk₀ g) (add_zero 1) :=
  rfl

section CoefNat

variable (L L' Ω : Type) [Field L] [Field L'] [Field Ω] [Algebra L L'] [Algebra L' Ω]
  [Algebra L Ω] [IsScalarTower L L' Ω] [IsSepClosed Ω] [Algebra.IsSeparable L Ω]
  [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω]
  [(katoLCPhi L L' Ω).range.FiniteIndex]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (q : (Ω ≃ₐ[L] Ω) →* Γ) (hq : Continuous q) (hqs : Function.Surjective q)
  (hker : q.ker = (katoLCPhi L L' Ω).range)

/-- **The coefficient isomorphism is natural in the module.** -/
theorem katoLCGaloisCoefficient_comp_mk₀ {N N' : DiscreteGMod (Ω ≃ₐ[L] Ω)} (a : N ⟶ N')
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) ((katoLCRes L L' Ω).obj N) 1) :
    katoLCGaloisCoefficient L L' Ω q hq hqs hker N' 1
        (x.comp (Abelian.Ext.mk₀ ((katoLCRes L L' Ω).map a)) (add_zero 1)) =
      (katoLCGaloisCoefficient L L' Ω q hq hqs hker N 1 x).comp
        (Abelian.Ext.mk₀ ((galCoindTensor q hq).map a)) (add_zero 1) := by
  rw [katoLCGaloisCoefficient_apply, katoLCGaloisCoefficient_apply, katoLCGaloisShapiro_comp_mk₀]
  refine (katoExt1_comp_comp _ _ _).trans (Eq.trans ?_ (katoExt1_comp_comp _ _ _).symm)
  congr 2
  exact (galCoindResIso (katoLCPhi L L' Ω) q hqs hker hq (katoLCPhi_continuous L L' Ω)
    (katoLCPhi_isOpenMap L L' Ω)).hom.naturality a

end CoefNat

/-- **`κ_m(g) = ℓ` forces `κ_D(g) = ℓ`** for `D ∣ m` and `ℓ` prime to `m`. -/
theorem katoCycD_eq_unitMod (D m ℓ : ℕ) [NeZero D] [NeZero m] (hDm : D ∣ m) (hcopm : ℓ.Coprime m)
    (hcopD : ℓ.Coprime D) (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (hg : katoCycD m g = katoUnitMod m ℓ) :
    katoCycD D g = katoUnitMod D ℓ := by
  have hζ := katoZetaRoot_spec D
  have hpowD : katoZetaRoot D ^ D = 1 := hζ.pow_eq_one
  have hpowm : katoZetaRoot D ^ m = 1 := by
    obtain ⟨c, rfl⟩ := hDm
    rw [pow_mul, hpowD, one_pow]
  have h1 := katoCycD_spec D g hpowD
  have h2 := katoCycD_spec m g hpowm
  have hum : katoUnitMod m ℓ = ZMod.unitOfCoprime ℓ hcopm := by
    unfold katoUnitMod
    split_ifs
    rfl
  have huD : katoUnitMod D ℓ = ZMod.unitOfCoprime ℓ hcopD := by
    unfold katoUnitMod
    split_ifs
    rfl
  rw [hg, hum, ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod ℓ hpowm,
    pow_eq_pow_mod ℓ hpowD, h1] at h2
  have h3 : (katoCycD D g : ZMod D).val = ℓ % D :=
    hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne D))) h2
  apply Units.ext
  rw [huD, ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val (katoCycD D g : ZMod D), h3, ZMod.natCast_mod]

/-- Two commuting squares compose. -/
theorem katoFLComm2 {C : Type*} [Category C] {X Y Z : C} (a : X ⟶ X) (g₁ : X ⟶ Y) (b : Y ⟶ Y) (g₂ : Y ⟶ Z)
    (c : Z ⟶ Z) (h1 : a ≫ g₁ = g₁ ≫ b) (h2 : b ≫ g₂ = g₂ ≫ c) : a ≫ g₁ ≫ g₂ = (g₁ ≫ g₂) ≫ c := by
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

section Act

attribute [local instance] katoKnFiniteIndex

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- **The world's action becomes the action of the generic-fibre cover**: restricting to the generic point of
`Y_n` (`katoWorldResH`) intertwines `katoKOActK τ` with `etaleGEqAct` of the cover `Spec K_n ⟶ Spec ℚ`. -/
theorem katoWorldResH_act (τ : katoTowG n) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (z : katoKOKatoObj M 1 n ((katoKOSheaf M).obj A)) :
    (katoWorldResH M n A).hom ((katoKOActK M 1 n τ ((katoKOSheaf M).obj A)).hom z) =
      ((DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
        (etaleGEqAct (katoGTFieldCover M n) τ ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)))).hom
        ((katoWorldResH M n A).hom z) := by
  have hb := katoKOActK_genArrow M n τ ((katoKOSheaf M).obj A)
  have hc := katoWorldResTail_equivariant M n τ A
  have e : katoKOActK M 1 n τ ((katoKOSheaf M).obj A) ≫ katoWorldResH M n A =
      katoWorldResH M n A ≫ (DerivedCategory.homologyFunctor AddCommGrpCat 1).map
        ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
          (etaleGEqAct (katoGTFieldCover M n) τ ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A))) := by
    exact katoFLComm2 _ _ _ _ _ hb hc
  exact congrArg (fun f => f.hom z) e

/-- The field-level Shapiro equivariance in degree `1`. -/
theorem katoGTFieldShapiroH_equivariant (τ : katoTowG n) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (y : (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of (Kn n)))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ (katoWorldSh n A)))))) :
    (katoLCShapiroH ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
        (katoGBQ_ker n) A 1).hom
      (((DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
        (etaleGEqAct (katoGTFieldCover M n) τ ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)))).hom y) =
      ((DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
        ((etaleGamma (Spec (CommRingCat.of ℚ))).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap _ ((etaleSheafEquiv ℚ katoGTOmega).inverse.map
            ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) τ).app A))))))).hom
        ((katoLCShapiroH ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
          (katoGBQ_ker n) A 1).hom y) := by
  have e2 := congrArg (fun f => (DerivedCategory.homologyFunctor AddCommGrpCat 1).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map f)) (katoGTFieldShapiro_equivariant M n τ A)
  simp only [Functor.map_comp] at e2
  exact congrArg (fun f => f.hom y) e2

/-- **Through the generic point and the coefficient isomorphism for `ℚ ⊆ K_n`, the world's action `katoKOActK τ`
is the translation by `τ`**, given the identification `hD` of the étale and Galois Shapiro isomorphisms. -/
theorem katoKnCoef_worldRes_act (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (hD : ∀ x : (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj (DerivedCategory.Plus.ι.obj
        ((etaleGamma (Spec (CommRingCat.of (Kn n)))).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ (katoWorldSh n A))))),
      katoKnCoef n A ((etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A) 1
          (etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A) x)).comp
            (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn n) katoGTOmega).app A).inv) (add_zero 1)) =
        (etaleCohomologyEquiv ℚ katoGTOmega _ 1 (etaleHqEquivSheafH (Spec (CommRingCat.of ℚ)) 1 _
          ((katoLCShapiroH ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
            (katoGBQ_ker n) A 1).hom x))).comp
          (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app
            ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj A))) (add_zero 1))
    (τ : katoTowG n) (z : katoKOKatoObj M 1 n ((katoKOSheaf M).obj A)) :
    katoKnCoef n A (katoWorldRes M n A ((katoKOActK M 1 n τ ((katoKOSheaf M).obj A)).hom z)) =
      (katoKnCoef n A (katoWorldRes M n A z)).comp
        (Abelian.Ext.mk₀ ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) τ).app A)) (add_zero 1) := by
  simp only [katoWorldRes, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, katoFCPost_apply]
  rw [katoWorldResH_act, hD, hD, katoGTFieldShapiroH_equivariant]
  erw [etaleHqEquivSheafH_natural]
  rw [katoEtaleCohEquiv_natural, katoExt1_comp_comp, katoExt1_comp_comp]
  congr 2
  exact (etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.naturality _

end Act

section ShapiroKn

attribute [local instance] katoKnFiniteIndex

/-- **The étale and Galois Shapiro isomorphisms agree for `ℚ ⊆ K_n`** in degree `1`, under `etaleCohomologyEquiv`
and the coefficient isomorphism `katoKnCoef n A` (step (d) at `L = ℚ`, `L' = K_n`, `q = katoGBQ n`). -/
def KatoLCShapiroGaloisKn : Prop :=
  ∀ (n : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of (Kn n)))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ (katoWorldSh n A)))))),
    katoKnCoef n A ((etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A) 1
        (etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A) x)).comp
          (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn n) katoGTOmega).app A).inv) (add_zero 1)) =
      (etaleCohomologyEquiv ℚ katoGTOmega _ 1 (etaleHqEquivSheafH (Spec (CommRingCat.of ℚ)) 1 _
        ((katoLCShapiroH ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
          (katoGBQ_ker n) A 1).hom x))).comp
        (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj A))) (add_zero 1)

end ShapiroKn

section Final

attribute [local instance] katoKnFiniteIndex katoCycF_finiteIndex

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ)

/-- **C4: the Frobenius compatibility of the comparison map**, `KatoFrobCompat T ρ hc M D hodd katoFieldConj`, from
* `hD` : the identification of the étale and Galois Shapiro isomorphisms for `ℚ ⊆ K_n` in degree `1`
  (`katoLCShapiro_galois` at `L = ℚ`, `L' = K_n`, `q = katoGBQ n`), and
* `hWR` : the naturality of `katoWorldRes` in the coefficient. -/
theorem katoFrobCompat_of (M : ℕ) [NeZero M] (D : ℕ+) (hodd : Odd (D : ℕ))
    (hD : ∀ (n : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
      (x : (DerivedCategory.homologyFunctor AddCommGrpCat 1).obj (DerivedCategory.Plus.ι.obj
        ((etaleGamma (Spec (CommRingCat.of (Kn n)))).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ (katoWorldSh n A)))))),
      katoKnCoef n A ((etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A) 1
          (etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A) x)).comp
            (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn n) katoGTOmega).app A).inv) (add_zero 1)) =
        (etaleCohomologyEquiv ℚ katoGTOmega _ 1 (etaleHqEquivSheafH (Spec (CommRingCat.of ℚ)) 1 _
          ((katoLCShapiroH ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
            (katoGBQ_ker n) A 1).hom x))).comp
          (Abelian.Ext.mk₀ ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app
            ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj A))) (add_zero 1))
    (hWR : ∀ (n : ℕ) {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (a : A ⟶ A')
      (z : katoKOKatoObj M 1 n ((katoKOSheaf M).obj A)),
      katoWorldRes M n A' ((katoKOKatoMap M 1 n ((katoKOSheaf M).map a)).hom z) =
        (katoWorldRes M n A z).comp (Abelian.Ext.mk₀ ((katoLCRes ℚ (Kn n) katoGTOmega).map a)) (add_zero 1)) :
    KatoFrobCompat T ρ hc M D hodd (katoFieldConj T ρ hc) := by
  intro n k ℓ hℓ _ hcop g hg y
  have h2 : Nat.Coprime 2 ℓ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h => by
    obtain ⟨c, hc'⟩ := hℓ
    omega)
  have hcopm : ℓ.Coprime (2 ^ (n + 2) * (D : ℕ)) := Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2.symm) hcop
  have hτ : katoFrobTau ℓ hℓ n = katoGBQ n g :=
    (katoGBQ_eq_frobTau ℓ hℓ n (2 ^ (n + 2) * (D : ℕ)) (dvd_mul_right _ _) hcopm g hg).symm
  have hκD : katoUnitMod (D : ℕ) ℓ = katoCycD (D : ℕ) g :=
    (katoCycD_eq_unitMod (D : ℕ) (2 ^ (n + 2) * (D : ℕ)) ℓ (dvd_mul_left _ _) hcopm hcop g hg).symm
  apply (katoCycCoef T ρ hc (2 ^ (n + 2) * (D : ℕ)) k).injective
  rw [katoFieldConj_apply, AddEquiv.apply_symm_apply]
  rw [katoCycCoef_worldToKato]
  rw [katoCycCoef_worldToKato]
  rw [katoFrobInvOpLayer_eq]
  rw [katoKnCoef_worldRes_act M n _ (hD n _)]
  rw [hWR]
  rw [katoLCGaloisCoefficient_comp_mk₀]
  rw [katoExt1_comp_comp, katoExt1_comp_comp]
  rw [katoFCPost_apply, katoExt1_comp_comp]
  congr 2
  rw [hτ, hκD, map_inv, inv_inv]
  exact katoCRTMap_translate T ρ hc (D : ℕ) hodd n k g

/-- **C4 from the Shapiro comparison alone**: `katoFrobCompat_of` with the naturality of `katoWorldRes`
(`katoWorldRes_natural`). -/
theorem katoFrobCompat_of_shapiro (hD : KatoLCShapiroGaloisKn) (M : ℕ) [NeZero M] (D : ℕ+) (hodd : Odd (D : ℕ)) :
    KatoFrobCompat T ρ hc M D hodd (katoFieldConj T ρ hc) :=
  katoFrobCompat_of T ρ hc M D hodd hD (fun n _ _ f y => katoWorldRes_natural M n f y)

/-- **C4: the Frobenius compatibility of the comparison map**, for every `M` and every odd `D`: the comparison map
`katoWorldToKato` carries the world-side operator `katoFrobInvOp` to `katoFieldConj m g⁻¹` (`σ_ℓ⁻¹`, Kato p. 155). -/
theorem katoFrobCompat (M : ℕ) [NeZero M] (D : ℕ+) (hodd : Odd (D : ℕ)) :
    KatoFrobCompat T ρ hc M D hodd (katoFieldConj T ρ hc) :=
  katoFrobCompat_of_shapiro T ρ hc katoLCShapiroGaloisKn_proof M D hodd

end Final

end ZInQ.Manuscript.RC.KatoSupport

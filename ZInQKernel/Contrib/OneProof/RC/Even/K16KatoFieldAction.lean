import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoFrobLayer

/-! # The Galois action on the field-level Shapiro isomorphism is translation

Fields `L ⊆ L' ⊆ Ω` are as for `katoLCInducedIso`, with `ε : Spec L' ⟶ Spec L`, `q : Gal(Ω/L) ↠ Γ` with kernel
`Gal(Ω/L')`, and `C` a Galois cover of `ε` with group `Γ`. The hypothesis `hkey` asks that the geometric point
`x̄' : Spec Ω ⟶ Spec L'` satisfies `Spec(σ⁻¹) ≫ x̄' = x̄' ≫ act (q σ)` for all `σ`. Then:

* `katoLCInduced_action` : under `katoLCInducedIso`, the action `etaleGalSheafAct C δ` is `E_L^{-1}` of the
  translation `f ↦ (x ↦ f (δ * x))` on `M ⊗ ℤ[Γ]` (PROVED; the argument of the `2`-adic `katoLCPadic_action`, for a
  general cover);
* `katoLCShapiro_equivariant` : the same for `katoLCShapiro` and `etaleGEqAct C δ` (PROVED).

For the generic fibre `Spec K_n ⟶ Spec ℚ` of the cover `U_n ⟶ U` (base change along `katoGT_isPullback`) and
`q = katoGBQ n`, `katoGTField_key` is `hkey` (PROVED from `katoGBC_key`), and `katoGTFieldShapiro_equivariant` is the
resulting equivariance (PROVED).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section FieldAction

variable (L L' Ω : Type) [Field L] [Field L'] [Field Ω] [Algebra L L'] [Algebra L' Ω]
  [Algebra L Ω] [IsScalarTower L L' Ω] [IsSepClosed Ω] [Algebra.IsSeparable L Ω]
  [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω]
  [(katoLCPhi L L' Ω).range.FiniteIndex]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (q : (Ω ≃ₐ[L] Ω) →* Γ) (hq : Continuous q) (hqs : Function.Surjective q)
  (hker : q.ker = (katoLCPhi L L' Ω).range)

/-- **Section formula** for `katoLCInducedIso`: for a section `s` of `ε_* ε^{-1} E^{-1} M` over `W`, an
`L`-point `p` of `W` and `x ∈ Γ`, the image is `σ_x⁻¹ • s (σ_x • p, x̄')`, `σ_x = surjInv x`. -/
theorem katoLCInducedIso_apply (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (W : (Spec (.of L)).Etale)
    (s : (((etaleSheafEquiv L Ω).inverse ⋙ etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoLCEps L L') AddCommGrpCat.{0}).obj M).obj.obj (op W))
    (p : Fib L Ω W) (x : Γ) :
    (((((katoLCInducedIso L L' Ω q hq hqs hker).hom.app M).hom.app (op W)).hom s :
      (galAction L Ω).equivariantMaps ((galCoindTensor q hq).obj M).obj W).1 p) x =
      (M.obj.ρ (Function.surjInv hqs x)⁻¹).asHom.hom
        ((s : (galAction L Ω).equivariantMaps M.obj _).1
          (etaleFRι _ (katoGBCLift (K' := L') W ((galAction L Ω).smul (Function.surjInv hqs x) p)))) :=
  rfl

/-- The coinduced element `g ↦ s (g • p, x̄')` attached to a section `s` of `ε_* ε^{-1} E^{-1} M` over `W` and an
`L`-point `p` of `W` (the middle term of `katoLCInducedIso`). -/
def katoLCInducedCoindElt (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (W : (Spec (.of L)).Etale)
    (s : (((etaleSheafEquiv L Ω).inverse ⋙ etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoLCEps L L') AddCommGrpCat.{0}).obj M).obj.obj (op W))
    (p : Fib L Ω W) :
    galCoindSubgroup (katoLCPhi L L' Ω) ((Action.res AddCommGrpCat.{0} (katoLCPhi L L' Ω)).obj M.obj) :=
  (((((katoLCCoindIso L L' Ω).hom.app ((katoLCRes L L' Ω).obj M)).hom.app (op W)).hom
    ((((katoLCPullbackIso L L' Ω).hom.app M).hom.app
      (op ((etaleBaseChange (katoLCEps L L')).obj W))).hom s) :
    (galAction L Ω).equivariantMaps
      (galCoindObj (katoLCPhi L L' Ω) ((katoLCRes L L' Ω).obj M).obj) W).1 p)

variable [Etale (katoLCEps L L')] (C : EtaleGaloisCover (katoLCEps L L') Γ)

omit [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L' Ω] [(katoLCPhi L L' Ω).range.FiniteIndex]
  [TopologicalSpace Γ] [DiscreteTopology Γ] in
/-- **The point identity for the action**: `(1 × act (q ρ)) (σ • p, x̄') = ρ⁻¹ • (ρσ • p, x̄')`. -/
theorem katoLCInduced_actPt
    (hkey : ∀ σ : Ω ≃ₐ[L] Ω, (galOver σ⁻¹).left ≫ geomPt L' Ω = geomPt L' Ω ≫ C.act (q σ))
    (W : (Spec (.of L)).Etale) (p : Fib L Ω W) (ρ σ : Ω ≃ₐ[L] Ω) :
    (point L Ω).fiber.map ((etaleGalAct C (q ρ)).app W)
        (etaleFRι _ (katoGBCLift (K' := L') W ((galAction L Ω).smul σ p))) =
      (galAction L Ω).smul ρ⁻¹
        (etaleFRι _ (katoGBCLift (K' := L') W ((galAction L Ω).smul (ρ * σ) p))) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleGalActLeft_fst C (q ρ) W)).trans (pullback.lift_fst _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver ρ⁻¹).left ≫ k)
      (pullback.lift_fst _ _ _))).symm
    refine Eq.trans ?_ (congrArg (fun k => (galOver ρ⁻¹).left ≫ k)
      (congrArg Over.Hom.left ((galAction L Ω).smul_mul ρ σ p))).symm
    exact ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (katoGBC_galOver_inv_mul ρ).symm)).trans (Category.assoc _ _ _)
  · refine ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleGalActLeft_snd C (q ρ) W)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ _)
          (pullback.lift_snd _ _ _))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver ρ⁻¹).left ≫ k)
      (pullback.lift_snd _ _ _))).symm
    exact (hkey ρ).symm

/-- **The Galois action is translation**: under `katoLCInducedIso`, the action `etaleGalSheafAct C δ` of `δ ∈ Γ` on
`ε_* ε^{-1} E^{-1} M` corresponds to `E^{-1}` of the translation `f ↦ (x ↦ f (δ * x))` by the same `δ`. -/
theorem katoLCInduced_action
    (hkey : ∀ σ : Ω ≃ₐ[L] Ω, (galOver σ⁻¹).left ≫ geomPt L' Ω = geomPt L' Ω ≫ C.act (q σ))
    (δ : Γ) (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) :
    etaleGalSheafAct C δ ((etaleSheafEquiv L Ω).inverse.obj M) ≫
        (katoLCInducedIso L L' Ω q hq hqs hker).hom.app M =
      (katoLCInducedIso L L' Ω q hq hqs hker).hom.app M ≫ (etaleSheafEquiv L Ω).inverse.map
        ((galCoindTensorTranslate q hq δ).app M) := by
  obtain ⟨ρ, rfl⟩ := hqs δ
  ext1
  refine NatTrans.ext (funext fun W => ?_)
  induction W with | op W => ?_
  ext s
  apply Subtype.ext
  funext p
  funext x
  refine (katoLCInducedIso_apply L L' Ω q hq hqs hker M W _ p x).trans ?_
  refine Eq.trans ?_ (katoLCInducedIso_apply L L' Ω q hq hqs hker M W s p (q ρ * x)).symm
  have hpt := katoLCInduced_actPt L L' Ω q C hkey W p ρ (Function.surjInv hqs x)
  have hs := (s : (galAction L Ω).equivariantMaps M.obj _).2 ρ⁻¹
    (etaleFRι _ (katoGBCLift (K' := L') W ((galAction L Ω).smul (ρ * Function.surjInv hqs x) p)))
  change (M.obj.ρ (Function.surjInv hqs x)⁻¹).asHom.hom
      ((s : (galAction L Ω).equivariantMaps M.obj _).1
        ((point L Ω).fiber.map ((etaleGalAct C (q ρ)).app W)
          (etaleFRι _ (katoGBCLift (K' := L') W ((galAction L Ω).smul (Function.surjInv hqs x) p))))) = _
  rw [hpt]
  refine (congrArg (M.obj.ρ (Function.surjInv hqs x)⁻¹).asHom.hom hs).trans ?_
  refine (rho_mul_apply _ _ _ _).symm.trans ?_
  rw [← mul_inv_rev]
  have hq' : q (Function.surjInv hqs (q ρ * x)) = q (ρ * Function.surjInv hqs x) := by
    rw [Function.surjInv_eq hqs, map_mul, Function.surjInv_eq hqs]
  exact galCoind_rho_inv_eq (katoLCPhi L L' Ω) q hker M.obj (katoLCInducedCoindElt L L' Ω M W s p) hq'

/-- **The field-level Shapiro isomorphism is Galois-equivariant**: under `katoLCShapiro`, the action of `δ ∈ Γ` on
`RΓ(Spec L', ε^{-1} E^{-1} M)` (pullback along the automorphism `act δ` of the cover) is `RΓ(Spec L, E^{-1}(-))` of the
translation by `δ` on `M ⊗ ℤ[Γ]`. -/
theorem katoLCShapiro_equivariant
    (hkey : ∀ σ : Ω ≃ₐ[L] Ω, (galOver σ⁻¹).left ≫ geomPt L' Ω = geomPt L' Ω ≫ C.act (q σ))
    (δ : Γ) (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) :
    etaleGEqAct C δ ((etaleSheafEquiv L Ω).inverse.obj M) ≫ (katoLCShapiro L L' Ω q hq hqs hker M).hom =
      (katoLCShapiro L L' Ω q hq hqs hker M).hom ≫
        (etaleGamma (Spec (CommRingCat.of L))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleSheafEquiv L Ω).inverse.map ((galCoindTensorTranslate q hq δ).app M)))) := by
  have hS := etaleGEqAct_shapiro C (katoLCDirectImage_preservesEpi L L') δ ((etaleSheafEquiv L Ω).inverse.obj M)
  have hA := katoLCInduced_action L L' Ω q hq hqs hker C hkey δ M
  have e : (katoLCShapiro L L' Ω q hq hqs hker M).hom =
      (etaleR1Shapiro (katoLCEps L L') (katoLCDirectImage_preservesEpi L L')
        ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv L Ω).inverse.obj M))).hom ≫
        (etaleGamma (Spec (CommRingCat.of L))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((katoLCInducedIso L L' Ω q hq hqs hker).hom.app M))) := rfl
  rw [e, ← Category.assoc, hS, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← etaleFBC_sheafInDegreeZeroMap_comp, hA, etaleFBC_sheafInDegreeZeroMap_comp,
    Functor.map_comp, Functor.map_comp]

end FieldAction

section GenericFibre

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- `Gal(Ω/K_n)` has finite index in `Gal(Ω/ℚ)`. -/
theorem katoKnFiniteIndex : (katoLCPhi ℚ (Kn n) katoGTOmega).range.FiniteIndex :=
  katoLCFiniteIndex ℚ (Kn n) katoGTOmega

attribute [local instance] katoKnFiniteIndex

/-- The geometric point of `K_n` lies over that of `ℚ`. -/
theorem katoGT_geomPt_eps : geomPt (Kn n) katoGTOmega ≫ katoGTEps n = geomPt ℚ katoGTOmega := by
  change Spec.map (CommRingCat.ofHom (algebraMap (Kn n) katoGTOmega)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (Kn n))) = Spec.map (CommRingCat.ofHom (algebraMap ℚ katoGTOmega))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- **The key identity for the generic-fibre cover** `Spec K_n ⟶ Spec ℚ` (the base change of the cover `U_n ⟶ U`
along `katoGT_isPullback`), with `q = katoGBQ n`: `Spec(σ⁻¹) ≫ x̄' = x̄' ≫ act (σ|_{K_n})`. -/
theorem katoGTField_key (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (galOver σ⁻¹).left ≫ geomPt (Kn n) katoGTOmega =
      geomPt (Kn n) katoGTOmega ≫
        (etaleLGCover (katoTowCoverFull n M) (katoGT_isPullback n M).flip).act (katoGBQ n σ) := by
  refine (katoGT_isPullback n M).flip.hom_ext ?_ ?_
  · rw [Category.assoc, katoGBC_key n M σ, Category.assoc, etaleLGCover_act, etaleLGAct_fst,
      katoTowCoverFull_act]
  · rw [Category.assoc, Category.assoc, etaleLGCover_act, etaleLGAct_snd, katoGT_geomPt_eps]
    exact Over.w (galOver σ⁻¹)

/-- **The Shapiro isomorphism for `K_n ⊇ ℚ` is equivariant** for the action of the generic-fibre cover and the
translation on `A ⊗ ℤ[G_n]` (`q = katoGBQ n`). -/
theorem katoGTFieldShapiro_equivariant (τ : katoTowG n) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGEqAct (etaleLGCover (katoTowCoverFull n M) (katoGT_isPullback n M).flip) τ
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A) ≫
      (katoLCShapiro ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
        (katoGBQ_ker n) A).hom =
      (katoLCShapiro ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
        (katoGBQ_ker n) A).hom ≫
        (etaleGamma (Spec (CommRingCat.of ℚ))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleSheafEquiv ℚ katoGTOmega).inverse.map
              ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) τ).app A)))) :=
  katoLCShapiro_equivariant ℚ (Kn n) katoGTOmega (katoGBQ n) (katoGBQ_continuous n) (katoGBQ_surjective n)
    (katoGBQ_ker n) (etaleLGCover (katoTowCoverFull n M) (katoGT_isPullback n M).flip)
    (katoGTField_key M n) τ A

end GenericFibre

end ZInQ.Manuscript.RC.KatoSupport

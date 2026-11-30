import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridgeCompat
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalGalois
import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisCohomology
import Mathlib.NumberTheory.Padics.PadicIntegers
import ZInQKernel.Contrib.OneProof.KatoDeltaComponent
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalEmbedding
import ZInQKernel.Contrib.OneProof.KatoEtaleCycAutToPow

/-! # The local coefficient form at a field

Let `L ⊆ L' ⊆ Ω` be fields with `L' / L` finite separable, `Ω` separably closed and separable over
`L`, `ε : Spec L' ⟶ Spec L`, `φ : Gal(Ω/L') →* Gal(Ω/L)` (restriction of scalars), `E_L`, `E_{L'}`
the equivalences between abelian étale sheaves and discrete Galois modules, `Res` and `CoInd`
restriction and coinduction along `φ`. For the tensor form, `q : Gal(Ω/L) ↠ Γ` is a continuous
surjection onto a finite discrete group with kernel `Gal(Ω/L')` (for `L' / L` Galois,
`Γ = Gal(L'/L)` and `q` the restriction, `katoLCQ`).

* (L1) `katoLCCoindIso` (concrete, Frobenius reciprocity on sections) and `katoLCCoindIsoAbs`
  (uniqueness of right adjoints): `ε_* ∘ E_{L'}^{-1} ≅ E_L^{-1} ∘ CoInd`. `katoLCInducedIso`:
  `ε_* ε^{-1} (E_L^{-1} M) ≅ E_L^{-1} (M ⊗ ℤ[Γ])`, natural in `M`, with `M ⊗ ℤ[Γ]` the module
  `galCoindTensor q M` of functions `Γ → M`; `katoLCInducedIsoGal` in the Galois case.
* (L2) `katoLCShapiro`, `katoLCShapiroH`: `RΓ(Spec L', ε^{-1} E_L^{-1} M) ≅
  RΓ(Spec L, E_L^{-1} (M ⊗ ℤ[Γ]))` and its cohomology in each degree (Shapiro for the finite étale
  `ε`). `katoLCGaloisShapiro`: `H^n(Gal(Ω/L'), N) ≅ H^n(Gal(Ω/L), CoInd N)` (Ext groups of
  discrete modules, through the exact adjunction `Res ⊣ CoInd`); `katoLCGaloisCoefficient`:
  `H^n(Gal(Ω/L'), Res M) ≅ H^n(Gal(Ω/L), M ⊗ ℤ[Γ])`; `katoLCCor_eq_sum`: corestriction (Shapiro
  followed by the trace) is the augmentation `galCoindSum` on the right.

## At `2`

`Ω₂ = ℚ̄₂`, `L'_n = ℚ₂(ζ_{2^{n+2}}) ⊆ Ω₂`, `G_n = Gal(K_n/ℚ)`, `K_n = ℚ(ζ_{2^{n+2}})`.

* `katoLCCyc_irreducible`: `Φ_{2^{n+2}}` is irreducible over `ℚ₂` (Eisenstein over `ℤ₂`);
  `katoLCGalEquiv : Gal(L'_n/ℚ₂) ≃* G_n` (matching cyclotomic characters) and
  `katoLCQ2 : Gal(Ω₂/ℚ₂) ↠ G_n` with kernel `Gal(Ω₂/L'_n)`.
* `katoLCPadicRingEquiv`, `katoLCPadicA_isField`: `ℚ₂ ⊗_{ℤ[1/2]} 𝓞_{K_n}[1/2] ≅ L'_n`, a field;
  `katoLCThetaIso : Spec L'_n ≅ T'_n`; `katoLCPadic_isPullback`: `Spec L'_n ⟶ Spec ℚ₂` is the base
  change of `Y_n ⟶ Y`; `katoLCCover`: the base-changed Galois cover, acting by `Spec τ_γ`
  (`katoLCCover_act`, `katoLCKnHom_galois`).
* (L1) `katoLCPadicInducedIso`: `ε_* ε^{-1} (E^{-1} M) ≅ E^{-1}(M ⊗ ℤ[G_n])`.
* (L2) `katoLCPadicShapiro`, `katoLCPadicGaloisCoefficient`, `katoLCPadicCor_eq_sum`;
  `katoLCPadic_action`, `katoLCPadicShapiro_equivariant`: the action of `γ ∈ G_n` is the
  translation by `γ`; `katoLCPadic_component`, `katoLCPadic_decomp`: the decomposition of the
  cover is evaluation; `katoLCPadic_trace`: the trace (corestriction) is the augmentation.
* (L3) `katoLCLocalRes`: the local restriction `RΓ(Y, π_* π^{-1} F) ⟶
  RΓ(Spec ℚ₂, E^{-1}(M₂ ⊗ ℤ[G_n]))`, `M₂` the module of `g^* F`, through the local Shapiro square
  for `Spec L'_n`; `katoLCLocalRes_equivariant` (translation); `katoLCLocalRes_plus_kernel`
  (on the `e₊`-part its kernel is the kernel of its composite with `p₊ = deltaCModProj`).
  `katoLCIota : Gal(Ω₂/ℚ₂) →* Gal(ℚ̄/ℚ)` (decomposition group), `katoLCQ2_eq_comp`:
  `q_ℚ ∘ ι = q₂`; `katoLCResTensorIso`: `Res_ι (N ⊗ ℤ[G_n]) = (Res_ι N) ⊗ ℤ[G_n]`, compatible
  with translation, augmentation and `p₊` (`katoLCResTensorIso_translate`, `_sum`, `_proj`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoGaloisOpenSubgroup

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  etaleR1HasFiniteBiproducts

universe u

section ExtIso

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{u} 𝒜]

/-- Ext groups are invariant under an isomorphism in the second variable. -/
def katoLCExtIsoRight {X Y Y' : 𝒜} (i : Y ≅ Y') (n : ℕ) :
    Abelian.Ext X Y n ≃+ Abelian.Ext X Y' n where
  toFun e := e.comp (Abelian.Ext.mk₀ i.hom) (add_zero n)
  invFun e := e.comp (Abelian.Ext.mk₀ i.inv) (add_zero n)
  left_inv e := by
    simp only
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, i.hom_inv_id,
      Abelian.Ext.comp_mk₀_id]
  right_inv e := by
    simp only
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, i.inv_hom_id,
      Abelian.Ext.comp_mk₀_id]
  map_add' a b := Abelian.Ext.add_comp _ _ _ _

theorem katoLCExtIsoRight_apply {X Y Y' : 𝒜} (i : Y ≅ Y') (n : ℕ) (e : Abelian.Ext X Y n) :
    katoLCExtIsoRight i n e = e.comp (Abelian.Ext.mk₀ i.hom) (add_zero n) := rfl

end ExtIso

section PlusKernel

open ZInQ.Contrib.KatoDeltaComponent

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞]

/-- **Kernels on the `+`-part.** Let `loc : X ⟶ X'` intertwine involutions `d` of `X` and `d'`
of `X'`, let `p : X' ⟶ Y'`, `s : Y' ⟶ X'` with `p ≫ s = 1 + d'`, and let `2` be invertible on
`X` and `X'` (halves `u`, `v`). Then on the `e₊ = (1 + d)/2`-part of `X`, the kernel of `loc` is
the kernel of `loc ≫ p`. -/
theorem katoLC_plus_kernel {X X' Y' Z : 𝒞} (loc : X ⟶ X') (d : X ⟶ X) (d' : X' ⟶ X')
    (p : X' ⟶ Y') (s : Y' ⟶ X') (hps : p ≫ s = 𝟙 X' + d') (u : X ⟶ X) (hu : u + u = 𝟙 X)
    (v : X' ⟶ X') (hv : v + v = 𝟙 X') (hloc : d ≫ loc = loc ≫ d') (z : Z ⟶ X)
    (hz : z ≫ deltaCEPlus d u = z) : z ≫ loc = 0 ↔ z ≫ loc ≫ p = 0 := by
  constructor
  · intro h
    rw [← Category.assoc, h, zero_comp]
  · intro h
    have e1 : deltaCEPlus d u ≫ loc = loc ≫ v ≫ (𝟙 X' + d') :=
      calc deltaCEPlus d u ≫ loc = u ≫ (loc + d ≫ loc) := by
            rw [deltaCEPlus, Category.assoc, Preadditive.add_comp, Category.id_comp]
        _ = (u ≫ loc) ≫ (𝟙 X' + d') := by
            simp only [hloc, Category.assoc, Preadditive.comp_add, Category.comp_id]
        _ = loc ≫ v ≫ (𝟙 X' + d') := by
            rw [← deltaC_half_comm hu hv loc, Category.assoc]
    have e2 : v ≫ (𝟙 X' + d') = (𝟙 X' + d') ≫ v := (deltaC_half_comm hv hv _).symm
    rw [← hz, Category.assoc, e1, e2, ← hps, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, Category.assoc z, h, zero_comp, zero_comp]

end PlusKernel

section Field

variable (L L' Ω : Type u) [Field L] [Field L'] [Field Ω] [Algebra L L'] [Algebra L' Ω]
  [Algebra L Ω] [IsScalarTower L L' Ω] [IsSepClosed Ω] [Algebra.IsSeparable L Ω]
  [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω]

/-- `ε : Spec L' ⟶ Spec L`. -/
abbrev katoLCEps : Spec (CommRingCat.of L') ⟶ Spec (CommRingCat.of L) :=
  Spec.map (CommRingCat.ofHom (algebraMap L L'))

/-- `φ : Gal(Ω/L') →* Gal(Ω/L)`. -/
abbrev katoLCPhi : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω) :=
  AlgEquiv.restrictScalarsHom L

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [FiniteDimensional L L']
  [Algebra.IsSeparable L L'] in
theorem katoLCPhi_continuous : Continuous (katoLCPhi L L' Ω) :=
  etaleFR_continuous_restrictScalarsHom L L' Ω

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L L']
  [Algebra.IsSeparable L' Ω] in
theorem katoLCPhi_isOpenMap : IsOpenMap (katoLCPhi L L' Ω) :=
  galOpen_isOpenMap L L' Ω

/-- `Res : Mod_{Gal(Ω/L)} ⥤ Mod_{Gal(Ω/L')}`. -/
abbrev katoLCRes : DiscreteGMod (Ω ≃ₐ[L] Ω) ⥤ DiscreteGMod (Ω ≃ₐ[L'] Ω) :=
  etaleFRRes L L' Ω

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [FiniteDimensional L L']
  [Algebra.IsSeparable L L'] in
theorem katoLCRes_eq : katoLCRes L L' Ω = galCoindRes (katoLCPhi L L' Ω) (katoLCPhi_continuous L L' Ω) :=
  rfl

/-- **Pullback of Galois-module sheaves along `ε`**: `ε^{-1} ∘ E_L^{-1} ≅ E_{L'}^{-1} ∘ Res`. -/
def katoLCPullbackIso :
    (etaleSheafEquiv L Ω).inverse ⋙ etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u} ≅
      katoLCRes L L' Ω ⋙ (etaleSheafEquiv L' Ω).inverse :=
  etaleFRResIso L L' Ω

/-- `L'` is étale over `L` (local instance). -/
local instance katoLCAlgebraEtale : Algebra.Etale L L' where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable L L'
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- `ε_*` preserves epimorphisms (`ε` is finite étale). -/
theorem katoLCDirectImage_preservesEpi :
    (etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u}).PreservesEpimorphisms :=
  etaleFBC_preservesEpi _ (katoC2ShriekToStar_isIso (R := L) (S := L'))

section Coind

variable [(katoLCPhi L L' Ω).range.FiniteIndex]

/-- `CoInd : Mod_{Gal(Ω/L')} ⥤ Mod_{Gal(Ω/L)}`. -/
abbrev katoLCCoind : DiscreteGMod (Ω ≃ₐ[L'] Ω) ⥤ DiscreteGMod (Ω ≃ₐ[L] Ω) :=
  galCoind (katoLCPhi L L' Ω) (katoLCPhi_isOpenMap L L' Ω)

/-- **(L1) Push-forward along `ε` is coinduction**: `ε_* ∘ E_{L'}^{-1} ≅ E_L^{-1} ∘ CoInd`.
On sections over `X`, a `Gal(Ω/L')`-equivariant map `ψ` on the `L'`-points of `X ×_L L'` goes to
`t ↦ (g ↦ ψ (g • t, x̄'))` (Frobenius reciprocity). -/
def katoLCCoindIso :
    (etaleSheafEquiv L' Ω).inverse ⋙ etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ≅
      katoLCCoind L L' Ω ⋙ (etaleSheafEquiv L Ω).inverse :=
  katoGBCCoindIsoField (katoLCPhi L L' Ω) (fun _ => rfl) (katoLCPhi_isOpenMap L L' Ω)

/-- `(E_L^{-1} ⋙ ε^{-1}) ⊣ (ε_* ⋙ E_L)`, transported to `Res ⋙ E_{L'}^{-1}`. -/
def katoLCAdjSheaf :
    katoLCRes L L' Ω ⋙ (etaleSheafEquiv L' Ω).inverse ⊣
      etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ⋙ (etaleSheafEquiv L Ω).functor :=
  ((etaleSheafEquiv L Ω).symm.toAdjunction.comp
    (etaleOrdinaryRestrictionAdjunction (katoLCEps L L') AddCommGrpCat.{u})).ofNatIsoLeft
    (katoLCPullbackIso L L' Ω)

/-- `(Res ⋙ E_{L'}^{-1}) ⊣ (E_{L'} ⋙ CoInd)`. -/
def katoLCAdjModule :
    katoLCRes L L' Ω ⋙ (etaleSheafEquiv L' Ω).inverse ⊣
      (etaleSheafEquiv L' Ω).functor ⋙ katoLCCoind L L' Ω :=
  (galCoindAdj (katoLCPhi L L' Ω) (katoLCPhi_continuous L L' Ω) (katoLCPhi_isOpenMap L L' Ω)).comp
    (etaleSheafEquiv L' Ω).symm.toAdjunction

/-- `ε_* ⋙ E_L ≅ E_{L'} ⋙ CoInd`, by uniqueness of right adjoints. -/
def katoLCRightAdjIso :
    etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ⋙ (etaleSheafEquiv L Ω).functor ≅
      (etaleSheafEquiv L' Ω).functor ⋙ katoLCCoind L L' Ω :=
  (katoLCAdjSheaf L L' Ω).rightAdjointUniq (katoLCAdjModule L L' Ω)

/-- **(L1), abstract form** (the field-level analogue of `katoGBCoindIso`):
`ε_* ∘ E_{L'}^{-1} ≅ E_L^{-1} ∘ CoInd`, obtained from uniqueness of right adjoints. -/
def katoLCCoindIsoAbs :
    (etaleSheafEquiv L' Ω).inverse ⋙ etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ≅
      katoLCCoind L L' Ω ⋙ (etaleSheafEquiv L Ω).inverse :=
  Functor.isoWhiskerLeft _ (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (etaleSheafEquiv L Ω).unitIso) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (katoLCRightAdjIso L L' Ω) _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleSheafEquiv L' Ω).counitIso _ ≪≫
    Functor.leftUnitor _

/-- `ε_* ε^{-1} ∘ E_L^{-1} ≅ E_L^{-1} ∘ CoInd ∘ Res`. -/
def katoLCInducedCoindIso :
    (etaleSheafEquiv L Ω).inverse ⋙ etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u} ⋙
        etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ≅
      (katoLCRes L L' Ω ⋙ katoLCCoind L L' Ω) ⋙ (etaleSheafEquiv L Ω).inverse :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoLCPullbackIso L L' Ω) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (katoLCCoindIso L L' Ω) ≪≫
    (Functor.associator _ _ _).symm

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (q : (Ω ≃ₐ[L] Ω) →* Γ) (hq : Continuous q) (hqs : Function.Surjective q)
  (hker : q.ker = (katoLCPhi L L' Ω).range)

/-- **(L1) The induced sheaf at the field level**:
`ε_* ε^{-1} (E_L^{-1} M) ≅ E_L^{-1} (M ⊗ ℤ[Γ])` with `M ⊗ ℤ[Γ]` realised as
functions `Γ → M` (`galCoindTensor q`), natural in `M`. -/
def katoLCInducedIso :
    (etaleSheafEquiv L Ω).inverse ⋙ etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u} ⋙
        etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ≅
      galCoindTensor (q) (hq) ⋙ (etaleSheafEquiv L Ω).inverse :=
  katoLCInducedCoindIso L L' Ω ≪≫
    Functor.isoWhiskerRight (galCoindResIso (katoLCPhi L L' Ω) (q)
      (hqs) (hker) (hq)
      (katoLCPhi_continuous L L' Ω) (katoLCPhi_isOpenMap L L' Ω)) _


section Shapiro

/-- The component of `katoLCInducedIso` at `M`. -/
def katoLCInducedIsoApp (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) :
    (etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj
          ((etaleSheafEquiv L Ω).inverse.obj M)) ≅
      (etaleSheafEquiv L Ω).inverse.obj
        ((galCoindTensor (q) (hq)).obj M) :=
  (katoLCInducedIso L L' Ω q hq hqs hker).app M

/-- **(L2) Coefficient form of local cohomology, derived version.**
`RΓ(Spec L', ε^{-1} E_L^{-1} M) ≅ RΓ(Spec L, E_L^{-1} (M ⊗ ℤ[Γ]))`: the Shapiro isomorphism for
the finite étale `ε`, followed by `katoLCInducedIso`. -/
def katoLCShapiro (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) :
    (etaleGamma (Spec (CommRingCat.of L'))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj
            ((etaleSheafEquiv L Ω).inverse.obj M)))) ≅
      (etaleGamma (Spec (CommRingCat.of L))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleSheafEquiv L Ω).inverse.obj
            ((galCoindTensor (q) (hq)).obj M)))) :=
  etaleR1Shapiro (katoLCEps L L') (katoLCDirectImage_preservesEpi L L')
      ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj
        ((etaleSheafEquiv L Ω).inverse.obj M)) ≪≫
    (etaleGamma (Spec (CommRingCat.of L))).rightDerivedFunctorPlus.mapIso
      (DerivedCategory.Plus.Q.mapIso ((etaleK16DegreeZeroFunctor (Spec (CommRingCat.of L))).mapIso
        (katoLCInducedIsoApp L L' Ω q hq hqs hker M)))

/-- **(L2) Coefficient form of local cohomology in degree `n`.**
`H^n(Spec L', ε^{-1} E_L^{-1} M) ≅ H^n(Spec L, E_L^{-1} (M ⊗ ℤ[Γ]))`. -/
def katoLCShapiroH (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℤ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of L'))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}).obj
            ((etaleSheafEquiv L Ω).inverse.obj M)))))) ≅
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj (DerivedCategory.Plus.ι.obj
        ((etaleGamma (Spec (CommRingCat.of L))).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
            ((etaleSheafEquiv L Ω).inverse.obj
              ((galCoindTensor (q) (hq)).obj M)))))) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).mapIso
    (DerivedCategory.Plus.ι.mapIso (katoLCShapiro L L' Ω q hq hqs hker M))

end Shapiro

section GaloisShapiro

/-- `Res ≅ E_L^{-1} ⋙ ε^{-1} ⋙ E_{L'}`. -/
def katoLCResIso :
    katoLCRes L L' Ω ≅ (etaleSheafEquiv L Ω).inverse ⋙
      etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u} ⋙ (etaleSheafEquiv L' Ω).functor :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (etaleSheafEquiv L' Ω).counitIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoLCPullbackIso L L' Ω).symm _ ≪≫
    Functor.associator _ _ _

/-- `CoInd ≅ E_{L'}^{-1} ⋙ ε_* ⋙ E_L`. -/
def katoLCCoindIsoSheaf :
    katoLCCoind L L' Ω ≅ (etaleSheafEquiv L' Ω).inverse ⋙
      etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ⋙ (etaleSheafEquiv L Ω).functor :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (etaleSheafEquiv L Ω).counitIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoLCCoindIso L L' Ω).symm _ ≪≫
    Functor.associator _ _ _

omit [(katoLCPhi L L' Ω).range.FiniteIndex] in
theorem katoLCRes_preservesFiniteLimits : PreservesFiniteLimits (katoLCRes L L' Ω) :=
  preservesFiniteLimits_of_natIso (katoLCResIso L L' Ω).symm

omit [(katoLCPhi L L' Ω).range.FiniteIndex] in
theorem katoLCRes_preservesFiniteColimits : PreservesFiniteColimits (katoLCRes L L' Ω) := by
  have : PreservesColimitsOfSize (etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u}) :=
    (etaleOrdinaryRestrictionAdjunction (katoLCEps L L') AddCommGrpCat.{u}).leftAdjoint_preservesColimits
  exact preservesFiniteColimits_of_natIso (katoLCResIso L L' Ω).symm

theorem katoLCCoind_preservesFiniteLimits : PreservesFiniteLimits (katoLCCoind L L' Ω) := by
  have : PreservesLimitsOfSize (etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u}) :=
    (etaleOrdinaryRestrictionAdjunction (katoLCEps L L') AddCommGrpCat.{u}).rightAdjoint_preservesLimits
  exact preservesFiniteLimits_of_natIso (katoLCCoindIsoSheaf L L' Ω).symm

theorem katoLCCoind_preservesFiniteColimits : PreservesFiniteColimits (katoLCCoind L L' Ω) := by
  have := etaleR1DirectImage_preservesFiniteColimits (katoLCEps L L')
    (katoLCDirectImage_preservesEpi L L')
  exact preservesFiniteColimits_of_natIso (katoLCCoindIsoSheaf L L' Ω).symm

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [FiniteDimensional L L']
  [Algebra.IsSeparable L L']
  [(katoLCPhi L L' Ω).range.FiniteIndex] in
theorem katoLCRes_additive : (katoLCRes L L' Ω).Additive where
  map_add := rfl

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L L']
  [Algebra.IsSeparable L' Ω] in
theorem katoLCCoind_additive : (katoLCCoind L L' Ω).Additive where
  map_add := by
    intro X Y f g
    ext F
    rfl

/-- `Res ⊣ CoInd` (Frobenius reciprocity). -/
def katoLCAdj : katoLCRes L L' Ω ⊣ katoLCCoind L L' Ω :=
  galCoindAdj (katoLCPhi L L' Ω) (katoLCPhi_continuous L L' Ω) (katoLCPhi_isOpenMap L L' Ω)

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [FiniteDimensional L L']
  [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω]
  [(katoLCPhi L L' Ω).range.FiniteIndex] in
/-- The restriction of the trivial module `ℤ` is the trivial module `ℤ`. -/
def katoLCResTrivialIso :
    (katoLCRes L L' Ω).obj (trivialZ (Ω ≃ₐ[L] Ω)) ≅ trivialZ (Ω ≃ₐ[L'] Ω) :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- **Shapiro's lemma for discrete modules**:
`H^n(Gal(Ω/L'), N) ≅ H^n(Gal(Ω/L), CoInd N)`, both sides being `Ext^n(ℤ, -)` in the categories
of discrete modules. -/
def katoLCGaloisShapiro (N : DiscreteGMod (Ω ≃ₐ[L'] Ω)) (n : ℕ) :
    Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) N n ≃+
      Abelian.Ext (trivialZ (Ω ≃ₐ[L] Ω)) ((katoLCCoind L L' Ω).obj N) n :=
  haveI := katoLCRes_preservesFiniteLimits L L' Ω
  haveI := katoLCRes_preservesFiniteColimits L L' Ω
  haveI := katoLCCoind_preservesFiniteLimits L L' Ω
  haveI := katoLCCoind_preservesFiniteColimits L L' Ω
  haveI := katoLCRes_additive L L' Ω
  haveI := katoLCCoind_additive L L' Ω
  (extIsoLeft (katoLCResTrivialIso L L' Ω).symm n).trans (katoLCAdj L L' Ω).extEquiv


/-- **(L2) Galois-cohomology form of the local coefficient isomorphism**:
`H^n(Gal(Ω/L'), Res M) ≅ H^n(Gal(Ω/L), M ⊗ ℤ[Γ])`, with `M ⊗ ℤ[Γ] = galCoindTensor q M`. -/
def katoLCGaloisCoefficient (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ) :
    Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) ((katoLCRes L L' Ω).obj M) n ≃+
      Abelian.Ext (trivialZ (Ω ≃ₐ[L] Ω))
        ((galCoindTensor (q) (hq)).obj M) n :=
  (katoLCGaloisShapiro L L' Ω ((katoLCRes L L' Ω).obj M) n).trans
    (katoLCExtIsoRight ((galCoindResIso (katoLCPhi L L' Ω) (q)
      (hqs) (hker) (hq)
      (katoLCPhi_continuous L L' Ω) (katoLCPhi_isOpenMap L L' Ω)).app M) n)

/-- Corestriction `H^n(Gal(Ω/L'), Res M) → H^n(Gal(Ω/L), M)`: Shapiro's isomorphism followed by
the trace `CoInd (Res M) ⟶ M`, `F ↦ ∑_{cosets} g⁻¹ • F g`. -/
def katoLCCor (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (e : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) ((katoLCRes L L' Ω).obj M) n) :
    Abelian.Ext (trivialZ (Ω ≃ₐ[L] Ω)) M n :=
  (katoLCGaloisShapiro L L' Ω ((katoLCRes L L' Ω).obj M) n e).comp
    (Abelian.Ext.mk₀ ((galCoindTrace (katoLCPhi L L' Ω) (katoLCPhi_continuous L L' Ω)
      (katoLCPhi_isOpenMap L L' Ω)).app M)) (add_zero n)

include hqs hker in
/-- **(L2) Corestriction is the augmentation**: under the coefficient isomorphism
`katoLCGaloisCoefficient`, corestriction is induced by `galCoindSum`, `f ↦ ∑_x f x`. -/
theorem katoLCCor_eq_sum (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (e : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) ((katoLCRes L L' Ω).obj M) n) :
    katoLCCor L L' Ω M n e =
      (katoLCGaloisCoefficient L L' Ω q hq hqs hker M n e).comp
        (Abelian.Ext.mk₀ ((galCoindSum (q) (hq)).app M))
        (add_zero n) := by
  have h := congrArg (fun τ => τ.app M) (galCoindResIso_hom_sum (katoLCPhi L L' Ω) (q)
      (hqs) (hker) (hq)
      (katoLCPhi_continuous L L' Ω) (katoLCPhi_isOpenMap L L' Ω))
  simp only [NatTrans.comp_app] at h
  rw [katoLCCor]
  refine Eq.trans ?_ (Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero n)).symm
  refine congrArg (fun x => (katoLCGaloisShapiro L L' Ω ((katoLCRes L L' Ω).obj M) n e).comp x
    (add_zero n)) ?_
  rw [Abelian.Ext.mk₀_comp_mk₀]
  exact congrArg Abelian.Ext.mk₀ h.symm

end GaloisShapiro

end Coind

section Normal

variable [Normal L L']

/-- `q : Gal(Ω/L) →* Gal(L'/L)`, restriction to `L'`. -/
abbrev katoLCQ : (Ω ≃ₐ[L] Ω) →* (L' ≃ₐ[L] L') :=
  AlgEquiv.restrictNormalHom L'

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L L']
  [Algebra.IsSeparable L' Ω] in
theorem katoLCQ_continuous : Continuous (katoLCQ L L' Ω) :=
  galOpen_q_continuous L L' Ω

omit [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω] in
theorem katoLCQ_surjective : Function.Surjective (katoLCQ L L' Ω) := by
  have : IsSepClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : Normal L Ω := (IsSepClosure.isGalois (k := L) (K := Ω)).to_normal
  exact galOpen_q_surjective L L' Ω

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [FiniteDimensional L L']
  [Algebra.IsSeparable L L'] [Algebra.IsSeparable L' Ω] in
theorem katoLCQ_ker : (katoLCQ L L' Ω).ker = (katoLCPhi L L' Ω).range :=
  galOpen_ker_eq L L' Ω

omit [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L L']
  [Algebra.IsSeparable L' Ω] in
/-- `Gal(Ω/L')` has finite index in `Gal(Ω/L)` for `L' / L` finite Galois. -/
theorem katoLCFiniteIndex : (katoLCPhi L L' Ω).range.FiniteIndex :=
  galCoind_range_finiteIndex (katoLCPhi L L' Ω) (katoLCQ L L' Ω) (katoLCQ_ker L L' Ω)

/-- **(L1), Galois case**: `ε_* ε^{-1} (E_L^{-1} M) ≅ E_L^{-1} (M ⊗ ℤ[Gal(L'/L)])`. -/
def katoLCInducedIsoGal :
    (etaleSheafEquiv L Ω).inverse ⋙ etaleOrdinaryRestriction (katoLCEps L L') AddCommGrpCat.{u} ⋙
        etaleDirectImage (katoLCEps L L') AddCommGrpCat.{u} ≅
      galCoindTensor (katoLCQ L L' Ω) (katoLCQ_continuous L L' Ω) ⋙ (etaleSheafEquiv L Ω).inverse :=
  haveI := katoLCFiniteIndex L L' Ω
  katoLCInducedIso L L' Ω (katoLCQ L L' Ω) (katoLCQ_continuous L L' Ω) (katoLCQ_surjective L L' Ω)
    (katoLCQ_ker L L' Ω)

end Normal

end Field

section Padic

open Polynomial

/-- **The cyclotomic polynomial `Φ_{2^{n+2}}` is irreducible over `ℚ₂`**: `Φ(X + 1)` is
Eisenstein at `2` over `ℤ₂`, and `ℤ₂` is integrally closed in `ℚ₂`. -/
theorem katoLCCyc_irreducible (n : ℕ) : Irreducible (cyclotomic (2 ^ (n + 2)) ℚ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt 2 (n + 1)
  have hgm : ((cyclotomic (2 ^ (n + 1 + 1)) ℤ).comp (X + 1)).Monic := by
    have := (cyclotomic.monic (2 ^ (n + 1 + 1)) ℤ).comp_X_add_C 1
    rwa [C_1] at this
  have h2 : ¬ IsUnit (2 : ℤ_[2]) := by
    have := (PadicInt.irreducible_p (p := 2)).not_isUnit
    simpa using this
  have hP : (Ideal.span {(2 : ℤ_[2])}).IsPrime := by
    have := (PadicInt.irreducible_p (p := 2)).prime
    rw [Ideal.span_singleton_prime (by norm_num)]
    simpa using this
  have hdeg : (((cyclotomic (2 ^ (n + 1 + 1)) ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[2])).natDegree =
      ((cyclotomic (2 ^ (n + 1 + 1)) ℤ).comp (X + 1)).natDegree := hgm.natDegree_map _
  have hfE : (((cyclotomic (2 ^ (n + 1 + 1)) ℤ).comp (X + 1)).map
      (Int.castRingHom ℤ_[2])).IsEisensteinAt (Ideal.span {(2 : ℤ_[2])}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [(hgm.map _).leadingCoeff]
      intro h
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · intro i hi
      rw [hdeg] at hi
      have hm := hE.mem hi
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 hm
      rw [coeff_map, hk]
      simp only [Nat.cast_ofNat, map_mul, eq_intCast, Int.cast_ofNat]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · have hc : ((cyclotomic (2 ^ (n + 1 + 1)) ℤ).comp (X + 1)).coeff 0 = 2 := by
        rw [coeff_zero_eq_eval_zero, eval_comp]
        simp only [eval_add, eval_X, eval_one, zero_add]
        rw [eval_one_cyclotomic_prime_pow]
        rfl
      rw [coeff_map, hc, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      apply h2
      have h4 : (2 : ℤ_[2]) * (1 - 2 * c) = 0 := by
        simp only [map_ofNat] at hc
        linear_combination hc
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h two_ne_zero
      · exact IsUnit.of_mul_eq_one c (by linear_combination -h)
  have hirr := hfE.irreducible hP (hgm.map _).isPrimitive (by
    rw [hdeg, natDegree_comp, natDegree_cyclotomic, show (X + 1 : ℤ[X]) = X + C 1 by rw [C_1],
      natDegree_X_add_C, mul_one]
    exact Nat.totient_pos.2 (by positivity))
  have hirrQ := (hgm.map (Int.castRingHom ℤ_[2])).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ_[2]) |>.1 hirr
  rw [Polynomial.map_map, map_comp, map_cyclotomic] at hirrQ
  simp only [Polynomial.map_add, map_X, Polynomial.map_one] at hirrQ
  rw [← MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℚ_[2])), algEquivAevalXAddC_apply,
    ← comp_eq_aeval, C_1]
  simpa using hirrQ

/-- `Ω₂`, an algebraic closure of `ℚ₂`. -/
abbrev katoLCOmega2 : Type := AlgebraicClosure ℚ_[2]

/-- `Ω₂ / ℚ₂` is separable (local instance). -/
local instance katoLCOmega2Separable : Algebra.IsSeparable ℚ_[2] katoLCOmega2 :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

variable (n : ℕ)

theorem katoLC_exists_zeta2 : ∃ z : katoLCOmega2, IsPrimitiveRoot z (2 ^ (n + 2)) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic (2 ^ (n + 2)) katoLCOmega2)
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 (by positivity)).ne')
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩

/-- A primitive `2^{n+2}`-th root of unity `ζ` in `Ω₂`. -/
def katoLCZeta2 : katoLCOmega2 := (katoLC_exists_zeta2 n).choose

theorem katoLCZeta2_spec : IsPrimitiveRoot (katoLCZeta2 n) (2 ^ (n + 2)) :=
  (katoLC_exists_zeta2 n).choose_spec

/-- `L'_n = ℚ₂(ζ_{2^{n+2}}) ⊆ Ω₂`, the local field of `K_n` at `2`. -/
abbrev katoLCLn : IntermediateField ℚ_[2] katoLCOmega2 :=
  IntermediateField.adjoin ℚ_[2] {katoLCZeta2 n}

/-- `L'_n / ℚ₂` is cyclotomic (local instance). -/
local instance katoLCLnCyclotomic : IsCyclotomicExtension {2 ^ (n + 2)} ℚ_[2] (katoLCLn n) :=
  (katoLCZeta2_spec n).intermediateField_adjoin_isCyclotomicExtension ℚ_[2]

/-- `L'_n / ℚ₂` is finite (local instance). -/
local instance katoLCLnFinite : FiniteDimensional ℚ_[2] (katoLCLn n) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

/-- `L'_n / ℚ₂` is normal (local instance). -/
local instance katoLCLnNormal : Normal ℚ_[2] (katoLCLn n) :=
  (IsCyclotomicExtension.isGalois {2 ^ (n + 2)} ℚ_[2] (katoLCLn n)).to_normal

/-- `L'_n / ℚ₂` is separable (local instance). -/
local instance katoLCLnSeparable : Algebra.IsSeparable ℚ_[2] (katoLCLn n) :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- `Ω₂ / L'_n` is separable (local instance). -/
local instance katoLCOmega2SeparableLn : Algebra.IsSeparable (katoLCLn n) katoLCOmega2 :=
  Algebra.isSeparable_tower_top_of_isSeparable ℚ_[2] (katoLCLn n) katoLCOmega2

/-- `Gal(Ω₂/L'_n)` has finite index (local instance). -/
local instance katoLCPadicFiniteIndex :
    (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2).range.FiniteIndex :=
  katoLCFiniteIndex ℚ_[2] (katoLCLn n) katoLCOmega2

/-- `Gal(L'_n/ℚ₂) ≃* G_n = Gal(K_n/ℚ)`, matching the cyclotomic characters (both are
`(ℤ/2^{n+2})^×` since `Φ_{2^{n+2}}` is irreducible over `ℚ₂` and over `ℚ`). -/
def katoLCGalEquiv : (katoLCLn n ≃ₐ[ℚ_[2]] katoLCLn n) ≃* katoTowG n :=
  (IsCyclotomicExtension.autEquivPow (katoLCLn n) (katoLCCyc_irreducible n)).trans
    (IsCyclotomicExtension.autEquivPow (Kn n) (cyclotomic.irreducible_rat (by positivity))).symm

/-- `q₂ : Gal(Ω₂/ℚ₂) ↠ G_n`: restriction to `L'_n` followed by `katoLCGalEquiv`. -/
def katoLCQ2 : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* katoTowG n :=
  (katoLCGalEquiv n).toMonoidHom.comp (katoLCQ ℚ_[2] (katoLCLn n) katoLCOmega2)

theorem katoLCQ2_continuous : Continuous (katoLCQ2 n) :=
  (continuous_of_discreteTopology (f := katoLCGalEquiv n)).comp
    (katoLCQ_continuous ℚ_[2] (katoLCLn n) katoLCOmega2)

theorem katoLCQ2_surjective : Function.Surjective (katoLCQ2 n) :=
  (katoLCGalEquiv n).surjective.comp (katoLCQ_surjective ℚ_[2] (katoLCLn n) katoLCOmega2)

theorem katoLCQ2_ker : (katoLCQ2 n).ker = (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2).range := by
  rw [← katoLCQ_ker ℚ_[2] (katoLCLn n) katoLCOmega2]
  ext σ
  simp only [MonoidHom.mem_ker, katoLCQ2, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]

/-- **(L1) at `2`**: for `ε : Spec L'_n ⟶ Spec ℚ₂`,
`ε_* ε^{-1} (E_{ℚ₂}^{-1} M) ≅ E_{ℚ₂}^{-1} (M ⊗ ℤ[G_n])`, natural in the discrete
`Gal(Ω₂/ℚ₂)`-module `M`. -/
def katoLCPadicInducedIso :
    (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse ⋙
        etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0} ≅
      galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n) ⋙
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse :=
  katoLCInducedIso ℚ_[2] (katoLCLn n) katoLCOmega2 (katoLCQ2 n) (katoLCQ2_continuous n)
    (katoLCQ2_surjective n) (katoLCQ2_ker n)

/-- **(L2) at `2`, sheaf form**: `RΓ(Spec L'_n, ε^{-1} E^{-1} M) ≅ RΓ(Spec ℚ₂, E^{-1}(M ⊗ ℤ[G_n]))`. -/
def katoLCPadicShapiro (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
            ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M)))) ≅
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj
            ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M)))) :=
  katoLCShapiro ℚ_[2] (katoLCLn n) katoLCOmega2 (katoLCQ2 n) (katoLCQ2_continuous n)
    (katoLCQ2_surjective n) (katoLCQ2_ker n) M

/-- **(L2) at `2`, Galois form**: `H^q(G_{L'_n}, M) ≅ H^q(G_{ℚ₂}, M ⊗ ℤ[G_n])`. -/
def katoLCPadicGaloisCoefficient (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (q : ℕ) :
    Abelian.Ext (trivialZ (katoLCOmega2 ≃ₐ[katoLCLn n] katoLCOmega2))
        ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M) q ≃+
      Abelian.Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M) q :=
  katoLCGaloisCoefficient ℚ_[2] (katoLCLn n) katoLCOmega2 (katoLCQ2 n) (katoLCQ2_continuous n)
    (katoLCQ2_surjective n) (katoLCQ2_ker n) M q

/-- **(L2) at `2`: corestriction is the augmentation.** -/
theorem katoLCPadicCor_eq_sum (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (q : ℕ)
    (e : Abelian.Ext (trivialZ (katoLCOmega2 ≃ₐ[katoLCLn n] katoLCOmega2))
      ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M) q) :
    katoLCCor ℚ_[2] (katoLCLn n) katoLCOmega2 M q e =
      (katoLCPadicGaloisCoefficient n M q e).comp
        (Abelian.Ext.mk₀ ((galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app M))
        (add_zero q) :=
  katoLCCor_eq_sum ℚ_[2] (katoLCLn n) katoLCOmega2 (katoLCQ2 n) (katoLCQ2_continuous n)
    (katoLCQ2_surjective n) (katoLCQ2_ker n) M q e

section Ring

open NumberField TensorProduct

/-- `ℤ[1/2] ⟶ ℚ₂`, as an algebra (local instance; the same algebra as for `T'_n`). -/
local instance katoLCPadicAlgebraR : Algebra (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2] :=
  (IsLocalization.Away.lift (2 : 𝓞 ℚ) etaleFBCPadic_isUnit_two).toAlgebra

/-- `ℤ[1/2] ⟶ L'_n` through `ℚ₂` (local instance). -/
local instance katoLCPadicAlgebraRLn : Algebra (Localization.Away (2 : 𝓞 ℚ)) (katoLCLn n) :=
  ((algebraMap ℚ_[2] (katoLCLn n)).comp (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])).toAlgebra

/-- The tower `ℤ[1/2] ⟶ ℚ₂ ⟶ L'_n` (local instance). -/
local instance katoLCPadicScalarTowerLn :
    IsScalarTower (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2] (katoLCLn n) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The image of `ζ_{2^{n+2}}` under `K_n ⟶ ℚ̄ ⟶ Ω₂` is a primitive `2^{n+2}`-th root of unity. -/
theorem katoLC_zetaImage_isPrimitiveRoot :
    IsPrimitiveRoot (katoLEEmb (katoGTEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) :
      katoLCOmega2) (2 ^ (n + 2)) :=
  ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).map_of_injective
    (katoGTEmb n).toRingHom.injective).map_of_injective katoLEEmb.toRingHom.injective

theorem katoLC_zetaImage_mem :
    (katoLEEmb (katoGTEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) : katoLCOmega2) ∈
      katoLCLn n := by
  obtain ⟨i, -, hi⟩ := (katoLCZeta2_spec n).eq_pow_of_pow_eq_one
    (katoLC_zetaImage_isPrimitiveRoot n).pow_eq_one
  rw [← hi]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[2] (katoLCZeta2 n)) i

/-- The primitive root `ζ_L` of `L'_n`: the image of `ζ_{2^{n+2}}` under `K_n ⟶ ℚ̄ ⟶ Ω₂`
(`katoGTEmb n`, then `katoLEEmb`), so that the roots of the tower levels are compatible. -/
def katoLCZetaRaw : katoLCLn n :=
  ⟨katoLEEmb (katoGTEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))),
    katoLC_zetaImage_mem n⟩

theorem katoLCZetaRaw_eq : katoLCZetaRaw n =
    ⟨katoLEEmb (katoGTEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))),
      katoLC_zetaImage_mem n⟩ :=
  rfl

attribute [irreducible] katoLCZetaRaw

theorem katoLCZetaRaw_val : (katoLCZetaRaw n : katoLCOmega2) =
    katoLEEmb (katoGTEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) := by
  rw [katoLCZetaRaw_eq]

/-- The chosen primitive root `ζ_L` of `L'_n` (`katoLCZetaRaw`). -/
abbrev katoLCZetaL : katoLCLn n := katoLCZetaRaw n

theorem katoLCZetaL_spec : IsPrimitiveRoot (katoLCZetaL n) (2 ^ (n + 2)) :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (by
    rw [katoLCZetaRaw_val]
    exact katoLC_zetaImage_isPrimitiveRoot n)

theorem katoLC_aeval_zetaL :
    aeval (katoLCZetaL n) (minpoly ℚ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) = 0 := by
  rw [← cyclotomic_eq_minpoly_rat (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n))
    (by positivity), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact (katoLCZetaL_spec n).isRoot_cyclotomic (by positivity)

/-- `K_n ⟶ L'_n`, `ζ ↦ ζ_L`. -/
def katoLCKnHom : Kn n →ₐ[ℚ] katoLCLn n :=
  ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).lift (katoLCZetaL n)
    (katoLC_aeval_zetaL n)

theorem katoLCKnHom_zeta :
    katoLCKnHom n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) = katoLCZetaL n :=
  PowerBasis.lift_gen _ _ _

/-- `𝓞_{K_n} ⟶ L'_n`. -/
def katoLCIntHom : 𝓞 (Kn n) →+* katoLCLn n :=
  (katoLCKnHom n).toRingHom.comp (algebraMap (𝓞 (Kn n)) (Kn n))

theorem katoLCIntHom_two_isUnit : IsUnit (katoLCIntHom n 2) := by
  rw [map_ofNat]
  exact isUnit_iff_ne_zero.mpr two_ne_zero

/-- `𝓞_{K_n}[1/2] ⟶ L'_n`. -/
def katoLCLocHom : Localization.Away (2 : 𝓞 (Kn n)) →+* katoLCLn n :=
  IsLocalization.Away.lift (2 : 𝓞 (Kn n)) (katoLCIntHom_two_isUnit n)

theorem katoLC_ringHom_ext_away {C : Type*} [CommRing C] (f g : Localization.Away (2 : 𝓞 ℚ) →+* C) :
    f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 ℚ))
  have h : ∀ h₁ h₂ : 𝓞 ℚ →+* C, h₁ = h₂ := fun h₁ h₂ => by
    have hc : h₁.comp Rat.ringOfIntegersEquiv.symm.toRingHom =
        h₂.comp Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
    ext x
    have hx := RingHom.congr_fun hc (Rat.ringOfIntegersEquiv x)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply] at hx
    exact hx
  exact h _ _

/-- `𝓞_{K_n}[1/2] ⟶ L'_n` as a `ℤ[1/2]`-algebra map. -/
def katoLCLocAlg : Localization.Away (2 : 𝓞 (Kn n)) →ₐ[Localization.Away (2 : 𝓞 ℚ)] katoLCLn n :=
  { katoLCLocHom n with
    commutes' := fun r => RingHom.congr_fun
      (katoLC_ringHom_ext_away ((katoLCLocHom n).comp
        (algebraMap (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n)))))
        (algebraMap (Localization.Away (2 : 𝓞 ℚ)) (katoLCLn n))) r }

/-- `A_n = ℚ₂ ⊗_{ℤ[1/2]} 𝓞_{K_n}[1/2]`, the ring of `T'_n`. -/
abbrev katoLCPadicA : Type :=
  ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))

/-- `A_n ⟶ L'_n`, `a ⊗ b ↦ a · b`. -/
def katoLCPadicRingHom : katoLCPadicA n →ₐ[ℚ_[2]] katoLCLn n :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ_[2] (katoLCLn n)) (katoLCLocAlg n)
    (fun _ _ => Commute.all _ _)

theorem katoLCPadicRingHom_tmul (a : ℚ_[2]) (b : Localization.Away (2 : 𝓞 (Kn n))) :
    katoLCPadicRingHom n (a ⊗ₜ b) = algebraMap ℚ_[2] (katoLCLn n) a * katoLCLocHom n b :=
  rfl

theorem katoLCPadicRingHom_surjective : Function.Surjective (katoLCPadicRingHom n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff,
    ← IsCyclotomicExtension.adjoin_primitive_root_eq_top (katoLCZetaL_spec n), Algebra.adjoin_le_iff]
  rintro x rfl
  refine ⟨1 ⊗ₜ algebraMap (𝓞 (Kn n)) (Localization.Away (2 : 𝓞 (Kn n))) (katoCycZeta n), ?_⟩
  change katoLCPadicRingHom n (1 ⊗ₜ _) = _
  rw [katoLCPadicRingHom_tmul, map_one, one_mul]
  rw [katoLCLocHom, IsLocalization.Away.lift_eq]
  change katoLCKnHom n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) = katoLCZetaL n
  exact katoLCKnHom_zeta n

theorem katoLC_card_G : Fintype.card (katoTowG n) = (2 ^ (n + 2)).totient := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    IsCyclotomicExtension.finrank (Kn n) (cyclotomic.irreducible_rat (n := 2 ^ (n + 2))
      (by positivity))]

theorem katoLC_finrank_A : Module.finrank ℚ_[2] (katoLCPadicA n) = (2 ^ (n + 2)).totient := by
  have b := katoTowBasis (n := n) (s := 2) (u := 2) (map_ofNat _ 2)
  have : Module.Free (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n))) :=
    Module.Free.of_basis b
  rw [Module.finrank_baseChange, Module.finrank_eq_card_basis b, Fintype.card_fin,
    ← katoTow_card, katoLC_card_G]

theorem katoLC_finrank_Ln : Module.finrank ℚ_[2] (katoLCLn n) = (2 ^ (n + 2)).totient :=
  IsCyclotomicExtension.finrank (katoLCLn n) (katoLCCyc_irreducible n)

theorem katoLCPadicRingHom_bijective : Function.Bijective (katoLCPadicRingHom n) := by
  refine ⟨?_, katoLCPadicRingHom_surjective n⟩
  have : FiniteDimensional ℚ_[2] (katoLCPadicA n) := Module.Finite.base_change _ _ _
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((katoLC_finrank_A n).trans (katoLC_finrank_Ln n).symm)
    (f := (katoLCPadicRingHom n).toLinearMap)).2 (katoLCPadicRingHom_surjective n)

/-- **`ℚ₂ ⊗_{ℤ[1/2]} 𝓞_{K_n}[1/2] ≅ L'_n = ℚ₂(ζ_{2^{n+2}})`** as `ℚ₂`-algebras. -/
def katoLCPadicRingEquiv : katoLCPadicA n ≃ₐ[ℚ_[2]] katoLCLn n :=
  AlgEquiv.ofBijective (katoLCPadicRingHom n) (katoLCPadicRingHom_bijective n)

/-- **`ℚ₂ ⊗_{ℤ[1/2]} 𝓞_{K_n}[1/2]` is a field** (`2` is totally ramified in `K_n`). -/
theorem katoLCPadicA_isField : IsField (katoLCPadicA n) :=
  MulEquiv.isField (Field.toIsField (katoLCLn n)) (katoLCPadicRingEquiv n).toMulEquiv

/-- `τ_γ = (katoLCGalEquiv n)⁻¹ γ⁻¹ ∈ Gal(L'_n/ℚ₂)`, the automorphism by which `γ ∈ G_n` acts on
`Spec L'_n` (matching `act γ = Spec (γ⁻¹)` on `Spec 𝓞_{K_n}[1/2]`). -/
def katoLCTau (γ : katoTowG n) : katoLCLn n ≃ₐ[ℚ_[2]] katoLCLn n :=
  (katoLCGalEquiv n).symm γ⁻¹

theorem katoLCTau_pow (γ : katoTowG n) :
    ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ_[2] (katoLCLn n)).autToPow ℚ_[2]
        (katoLCTau n γ) : ZMod (2 ^ (n + 2))) =
      (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).autToPow ℚ γ⁻¹ := by
  have h : katoLCGalEquiv n (katoLCTau n γ) = γ⁻¹ := MulEquiv.apply_symm_apply _ _
  rw [katoLCGalEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_eq] at h
  have h' := congrArg (fun u : (ZMod (2 ^ (n + 2)))ˣ => (u : ZMod (2 ^ (n + 2)))) h
  simp only [IsCyclotomicExtension.autEquivPow_apply] at h'
  exact h'

/-- **The Galois actions match**: `ι (γ⁻¹ x) = τ_γ (ι x)` for `ι = katoLCKnHom n : K_n ⟶ L'_n`. -/
theorem katoLCKnHom_galois (γ : katoTowG n) (x : Kn n) :
    katoLCKnHom n (γ⁻¹ x) = katoLCTau n γ (katoLCKnHom n x) := by
  have key : (katoLCKnHom n).comp (γ⁻¹ : Kn n ≃ₐ[ℚ] Kn n).toAlgHom =
      RingHom.toRatAlgHom (((katoLCTau n γ : katoLCLn n ≃ₐ[ℚ_[2]] katoLCLn n) :
        katoLCLn n →+* katoLCLn n).comp (katoLCKnHom n).toRingHom) := by
    apply ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change katoLCKnHom n (γ⁻¹ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) =
      katoLCTau n γ (katoLCKnHom n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)))
    rw [← IsPrimitiveRoot.autToPow_spec ℚ (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)),
      map_pow, katoLCKnHom_zeta, ← IsPrimitiveRoot.autToPow_spec ℚ_[2] (katoLCZetaL_spec n),
      katoAutToPow_indep (katoLCZetaL_spec n)
        (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ_[2] (katoLCLn n)), katoLCTau_pow]
  exact AlgHom.congr_fun key x

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- On `𝓞_{K_n}[1/2]`, `A_n ⟶ L'_n` is `katoLCLocHom`. -/
theorem katoLCPadicRingHom_right (b : Localization.Away (2 : 𝓞 (Kn n))) :
    katoLCPadicRingHom n (algebraMap (Localization.Away (2 : 𝓞 (Kn n))) (katoLCPadicA n) b) =
      katoLCLocHom n b := by
  change katoLCPadicRingHom n (1 ⊗ₜ b) = _
  rw [katoLCPadicRingHom_tmul, map_one, one_mul]

/-- The ring-level form of the action: `Φ ∘ (1 ⊗ γ⁻¹) = τ_γ ∘ Φ` on `𝓞_{K_n}[1/2]`. -/
theorem katoLC_ring_act (γ : katoTowG n) :
    (katoLCPadicRingHom n).toRingHom.comp
        ((algebraMap (Localization.Away (2 : 𝓞 (Kn n))) (katoLCPadicA n)).comp
          (katoTowLocAut (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2) γ⁻¹)) =
      ((katoLCTau n γ : katoLCLn n ≃ₐ[ℚ_[2]] katoLCLn n) : katoLCLn n →+* katoLCLn n).comp
        ((katoLCPadicRingHom n).toRingHom.comp
          (algebraMap (Localization.Away (2 : 𝓞 (Kn n))) (katoLCPadicA n))) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 (Kn n)))
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    katoTowLocAut_algebraMap, katoLCPadicRingHom_right]
  rw [katoLCLocHom, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  exact katoLCKnHom_galois n γ (x : Kn n)

/-- `Θ : Spec L'_n ≅ T'_n = Spec (ℚ₂ ⊗_{ℤ[1/2]} 𝓞_{K_n}[1/2])`. -/
def katoLCThetaIso : Spec (CommRingCat.of (katoLCLn n)) ≅ etaleLGPadicT n :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (katoLCPadicRingEquiv n).toRingEquiv).op

theorem katoLCThetaIso_hom :
    (katoLCThetaIso n).hom = Spec.map (CommRingCat.ofHom (katoLCPadicRingHom n).toRingHom) :=
  rfl

/-- `Θ` lies over `Spec ℚ₂`: `Θ ≫ π'_n = ε`. -/
theorem katoLCThetaIso_hom_pi :
    (katoLCThetaIso n).hom ≫ etaleLGPadicPi n = katoLCEps ℚ_[2] (katoLCLn n) := by
  rw [katoLCThetaIso_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => (katoLCPadicRingHom n).commutes x

/-- **The generic fibre of `T'_n`**: `Spec L'_n ⟶ Spec ℚ₂` is the base change of
`Y_n ⟶ Y` along `Spec ℚ₂ ⟶ Y`, through `Θ`. -/
theorem katoLCPadic_isPullback :
    IsPullback ((katoLCThetaIso n).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap
        (Localization.Away (2 : 𝓞 (Kn n))) (katoLCPadicA n))))
      (katoLCEps ℚ_[2] (katoLCLn n)) (katoTowPi n)
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2]))) :=
  (etaleLGPadic_isPullback n).of_iso (katoLCThetaIso n).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by rw [← katoLCThetaIso_hom_pi]; simp) (by simp) (by simp)

/-- **The local Galois cover at `2` on the field `L'_n`**: `Spec L'_n ⟶ Spec ℚ₂` with the action
of `G_n` base-changed from `katoTowCover n`. -/
def katoLCCover : EtaleGaloisCover (katoLCEps ℚ_[2] (katoLCLn n)) (katoTowG n) :=
  etaleLGCover (katoTowCover n) (katoLCPadic_isPullback n)

/-- `γ ∈ G_n` acts on `Spec L'_n` by `Spec τ_γ`. -/
theorem katoLCCover_act (γ : katoTowG n) :
    (katoLCCover n).act γ = Spec.map (CommRingCat.ofHom
      ((katoLCTau n γ : katoLCLn n ≃ₐ[ℚ_[2]] katoLCLn n) : katoLCLn n →+* katoLCLn n)) := by
  refine (katoLCPadic_isPullback n).hom_ext ?_ ?_
  · rw [katoLCCover, etaleLGCover_act, etaleLGAct_fst, katoTowCover_act, katoTowAct,
      katoTowActOf, katoLCThetaIso_hom, Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, katoLC_ring_act]
  · rw [katoLCCover, etaleLGCover_act, etaleLGAct_snd, katoLCEps, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun x => ((katoLCTau n γ).commutes x).symm

/-- `ε : Spec L'_n ⟶ Spec ℚ₂` is surjective (local instance). -/
local instance katoLCEpsSurjective : Surjective (katoLCEps ℚ_[2] (katoLCLn n)) :=
  MorphismProperty.of_isPullback (P := @Surjective) (katoLCPadic_isPullback n) inferInstance

theorem katoLCTau_Q2 (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    katoLCTau n (katoLCQ2 n σ) = σ⁻¹.restrictNormal (katoLCLn n) := by
  rw [katoLCTau, katoLCQ2, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_inv,
    MulEquiv.symm_apply_apply, ← map_inv]
  rfl

/-- **The geometric point and the Galois action**: `Spec(σ⁻¹) ≫ x̄' = x̄' ≫ act (q₂ σ)` for the
geometric point `x̄' : Spec Ω₂ ⟶ Spec L'_n` (ring level: `σ⁻¹ ∘ ι = ι ∘ τ_{q₂ σ}`). -/
theorem katoLCPadic_key (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    (galOver σ⁻¹).left ≫ geomPt (katoLCLn n) katoLCOmega2 =
      geomPt (katoLCLn n) katoLCOmega2 ≫ (katoLCCover n).act (katoLCQ2 n σ) := by
  rw [katoLCCover_act, galOver_left]
  unfold geomPt
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun y => ?_
  rw [katoLCTau_Q2]
  exact (AlgEquiv.restrictNormal_commutes σ⁻¹ (katoLCLn n) y).symm

/-- **Section formula** for `katoLCPadicInducedIso`: for a section `s` of `ε_* ε^{-1} E^{-1} M`
over `W`, a `ℚ₂`-point `p` of `W` and `x ∈ G_n`, the image is `σ_x⁻¹ • s (σ_x • p, x̄')`,
`σ_x = surjInv x`. -/
theorem katoLCPadicInducedIso_apply (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (W : (Spec (.of ℚ_[2])).Etale)
    (s : (((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse ⋙
        etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj M).obj.obj (op W))
    (p : Fib ℚ_[2] katoLCOmega2 W) (x : katoTowG n) :
    (((((katoLCPadicInducedIso n).hom.app M).hom.app (op W)).hom s :
      (galAction ℚ_[2] katoLCOmega2).equivariantMaps
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M).obj W).1 p) x =
      (M.obj.ρ (Function.surjInv (katoLCQ2_surjective n) x)⁻¹).asHom.hom
        ((s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps M.obj _).1
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) W ((galAction ℚ_[2] katoLCOmega2).smul
            (Function.surjInv (katoLCQ2_surjective n) x) p)))) :=
  rfl

/-- **The point identity for the action**: `(1 × act (q₂ ρ)) (σ • p, x̄') = ρ⁻¹ • (ρσ • p, x̄')`. -/
theorem katoLCPadic_actPt (W : (Spec (.of ℚ_[2])).Etale) (p : Fib ℚ_[2] katoLCOmega2 W)
    (ρ σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    (point ℚ_[2] katoLCOmega2).fiber.map ((etaleGalAct (katoLCCover n) (katoLCQ2 n ρ)).app W)
        (etaleFRι _ (katoGBCLift (K' := katoLCLn n) W ((galAction ℚ_[2] katoLCOmega2).smul σ p))) =
      (galAction ℚ_[2] katoLCOmega2).smul ρ⁻¹
        (etaleFRι _ (katoGBCLift (K' := katoLCLn n) W
          ((galAction ℚ_[2] katoLCOmega2).smul (ρ * σ) p))) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleGalActLeft_fst (katoLCCover n) (katoLCQ2 n ρ) W)).trans (pullback.lift_fst _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver ρ⁻¹).left ≫ k)
      (pullback.lift_fst _ _ _))).symm
    refine Eq.trans ?_ (congrArg (fun k => (galOver ρ⁻¹).left ≫ k)
      (congrArg Over.Hom.left ((galAction ℚ_[2] katoLCOmega2).smul_mul ρ σ p))).symm
    exact ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (katoGBC_galOver_inv_mul ρ).symm)).trans (Category.assoc _ _ _)
  · refine ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleGalActLeft_snd (katoLCCover n) (katoLCQ2 n ρ) W)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ _)
          (pullback.lift_snd _ _ _))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver ρ⁻¹).left ≫ k)
      (pullback.lift_snd _ _ _))).symm
    exact (katoLCPadic_key n ρ).symm

/-- The coinduced element `g ↦ s (g • p, x̄')` attached to a section `s` of `ε_* ε^{-1} E^{-1} M`
over `W` and a `ℚ₂`-point `p` of `W` (the middle term of `katoLCPadicInducedIso`). -/
def katoLCPadicCoindElt (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (W : (Spec (.of ℚ_[2])).Etale)
    (s : (((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse ⋙
        etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj M).obj.obj (op W))
    (p : Fib ℚ_[2] katoLCOmega2 W) :
    galCoindSubgroup (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2)
      ((Action.res AddCommGrpCat.{0} (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2)).obj M.obj) :=
  (((((katoLCCoindIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app
      ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M)).hom.app (op W)).hom
    ((((katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M).hom.app
      (op ((etaleBaseChange (katoLCEps ℚ_[2] (katoLCLn n))).obj W))).hom s) :
    (galAction ℚ_[2] katoLCOmega2).equivariantMaps
      (galCoindObj (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2)
        ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M).obj) W).1 p)

theorem katoLCPadicCoindElt_eval (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (W : (Spec (.of ℚ_[2])).Etale)
    (s : (((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse ⋙
        etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj M).obj.obj (op W))
    (p : Fib ℚ_[2] katoLCOmega2 W) (g : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    galCoindResEval (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2) M.obj
        (katoLCPadicCoindElt n M W s p) g =
      (s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps M.obj _).1
        (etaleFRι _ (katoGBCLift (K' := katoLCLn n) W ((galAction ℚ_[2] katoLCOmega2).smul g p))) :=
  rfl

/-- **(L2) at `2`: the Galois action is translation.** Under `katoLCPadicInducedIso`, the action
`etaleGalSheafAct δ` of `δ ∈ G_n` on `ε_* ε^{-1} E^{-1} M` (restriction along `1 × act δ`)
corresponds to `E^{-1}` of the translation `f ↦ (x ↦ f (δ * x))` by the same `δ`. -/
theorem katoLCPadic_action (δ : katoTowG n)
    (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    etaleGalSheafAct (katoLCCover n) δ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M) ≫
        (katoLCPadicInducedIso n).hom.app M =
      (katoLCPadicInducedIso n).hom.app M ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) δ).app M) := by
  obtain ⟨ρ, rfl⟩ := katoLCQ2_surjective n δ
  ext1
  refine NatTrans.ext (funext fun W => ?_)
  induction W with | op W => ?_
  ext s
  apply Subtype.ext
  funext p
  funext x
  refine (katoLCPadicInducedIso_apply n M W _ p x).trans ?_
  refine Eq.trans ?_ (katoLCPadicInducedIso_apply n M W s p (katoLCQ2 n ρ * x)).symm
  have hpt := katoLCPadic_actPt n W p ρ (Function.surjInv (katoLCQ2_surjective n) x)
  have hs := (s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps M.obj _).2 ρ⁻¹
    (etaleFRι _ (katoGBCLift (K' := katoLCLn n) W ((galAction ℚ_[2] katoLCOmega2).smul
      (ρ * Function.surjInv (katoLCQ2_surjective n) x) p)))
  change (M.obj.ρ (Function.surjInv (katoLCQ2_surjective n) x)⁻¹).asHom.hom
      ((s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps M.obj _).1
        ((point ℚ_[2] katoLCOmega2).fiber.map ((etaleGalAct (katoLCCover n) (katoLCQ2 n ρ)).app W)
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) W ((galAction ℚ_[2] katoLCOmega2).smul
            (Function.surjInv (katoLCQ2_surjective n) x) p))))) = _
  rw [hpt]
  refine (congrArg (M.obj.ρ (Function.surjInv (katoLCQ2_surjective n) x)⁻¹).asHom.hom hs).trans ?_
  refine (rho_mul_apply _ _ _ _).symm.trans ?_
  rw [← mul_inv_rev]
  have hq : katoLCQ2 n (Function.surjInv (katoLCQ2_surjective n) (katoLCQ2 n ρ * x)) =
      katoLCQ2 n (ρ * Function.surjInv (katoLCQ2_surjective n) x) := by
    rw [Function.surjInv_eq (katoLCQ2_surjective n), map_mul,
      Function.surjInv_eq (katoLCQ2_surjective n)]
  exact galCoind_rho_inv_eq (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2) (katoLCQ2 n)
    (katoLCQ2_ker n) M.obj (katoLCPadicCoindElt n M W s p) hq

/-- **(L2) at `2`: the coefficient isomorphism is Galois-equivariant.** Under
`katoLCPadicShapiro`, the action of `δ ∈ G_n` on `RΓ(Spec L'_n, ε^{-1} E^{-1} M)` (pullback along
the automorphism `act δ` of the cover) is `RΓ(Spec ℚ₂, E^{-1}(-))` of the translation by `δ` on
`M ⊗ ℤ[G_n]`. -/
theorem katoLCPadicShapiro_equivariant (δ : katoTowG n)
    (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    etaleGEqAct (katoLCCover n) δ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M) ≫
        (katoLCPadicShapiro n M).hom =
      (katoLCPadicShapiro n M).hom ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
              ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) δ).app M)))) := by
  have hS := etaleGEqAct_shapiro (katoLCCover n) (katoLCDirectImage_preservesEpi ℚ_[2] (katoLCLn n))
    δ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M)
  have hA := katoLCPadic_action n δ M
  have e : (katoLCPadicShapiro n M).hom =
      (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n))
        (katoLCDirectImage_preservesEpi ℚ_[2] (katoLCLn n))
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M))).hom ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((katoLCPadicInducedIso n).hom.app M))) := rfl
  rw [e, ← Category.assoc, hS, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← etaleFBC_sheafInDegreeZeroMap_comp, hA, etaleFBC_sheafInDegreeZeroMap_comp,
    Functor.map_comp, Functor.map_comp]

/-- Evaluation at `x ∈ G_n`, `Res (M ⊗ ℤ[G_n]) ⟶ Res M`, `f ↦ f x` (equivariant since `q₂` kills
`Gal(Ω₂/L'_n)`). -/
def katoLCEval (x : katoTowG n) (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M) ⟶
      (katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : katoTowG n => M.obj.V) x)
      comm := fun τ => by
        ext f
        change (M.obj.ρ (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2 τ)).asHom.hom
            (f (x * katoLCQ2 n (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2 τ))) =
          (M.obj.ρ (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2 τ)).asHom.hom (f x)
        rw [galCoind_q_phi (katoLCPhi ℚ_[2] (katoLCLn n) katoLCOmega2) (katoLCQ2 n)
          (katoLCQ2_ker n) τ, mul_one] }

/-- **The point identity for the graph**: `σ⁻¹ • (σ • t, x̄') = (t, act (q₂ σ) t)`. -/
theorem katoLCPadic_graphPt (V : (Spec (.of (katoLCLn n))).Etale)
    (t : Fib (katoLCLn n) katoLCOmega2 V) (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    (galAction ℚ_[2] katoLCOmega2).smul σ⁻¹
        (etaleFRι _ (katoGBCLift (K' := katoLCLn n) _
          ((galAction ℚ_[2] katoLCOmega2).smul σ (etaleFRι V t)))) =
      (point ℚ_[2] katoLCOmega2).fiber.map ((etaleGalGraph (katoLCCover n) (katoLCQ2 n σ)).app V)
        (etaleFRι V t) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver σ⁻¹).left ≫ k)
      (pullback.lift_fst _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleGalGraphLeft_fst (katoLCCover n) (katoLCQ2 n σ) V)).trans (Category.comp_id _))).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (katoGBC_galOver_inv_mul σ))).trans
      (Category.id_comp _)
  · refine ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver σ⁻¹).left ≫ k)
      (pullback.lift_snd _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleGalGraphLeft_snd (katoLCCover n) (katoLCQ2 n σ) V)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w t))))).symm
    exact katoLCPadic_key n σ

/-- **(c) at `2`, componentwise.** After `ε^{-1}` and the pullback isomorphism, evaluation at
`x ∈ G_n` of `katoLCPadicInducedIso` is the `x`-th component `etaleGalComponent x` of the
decomposition of the cover `Spec L'_n ⟶ Spec ℚ₂` (restriction along the graph of `act x`). -/
theorem katoLCPadic_component (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (x : katoTowG n) :
    (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
        ((katoLCPadicInducedIso n).hom.app M) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M) ≫
        (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.map (katoLCEval n x M) =
    etaleGalComponent (katoLCCover n) x ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext s
  apply Subtype.ext
  funext t
  refine (katoLCPadicInducedIso_apply n M _ s (etaleFRι V t) x).trans ?_
  refine ((s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps M.obj _).2 _ _).symm.trans ?_
  exact congrArg (s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps M.obj _).1
    ((katoLCPadic_graphPt n V t _).trans (congrArg (fun γ => (point ℚ_[2] katoLCOmega2).fiber.map
      ((etaleGalGraph (katoLCCover n) γ).app V) (etaleFRι V t))
        (Function.surjInv_eq (katoLCQ2_surjective n) x)))

/-- The evaluation maps `E_{L'}^{-1}(Res (M ⊗ ℤ[G_n])) ⟶ ⨁_{x ∈ G_n} E_{L'}^{-1}(Res M)`. -/
def katoLCEvalLift (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.obj ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M)) ⟶
      ⨁ fun _ : katoTowG n => (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.obj ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M) :=
  biproduct.lift fun x => (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.map (katoLCEval n x M)

/-- **(c) at `2`, biproduct form.** -/
theorem katoLCPadic_decomp (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map ((katoLCPadicInducedIso n).hom.app M) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M) ≫ katoLCEvalLift n M =
    (etaleGalDecompApp (katoLCCover n) ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M)).hom ≫
      biproduct.map fun _ => (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M := by
  apply biproduct.hom_ext
  intro x
  have h1 : (biproduct.map fun _ : katoTowG n => (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M) ≫
      biproduct.π (fun _ : katoTowG n => (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.obj ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M)) x =
      biproduct.π (fun _ : katoTowG n => (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M)) x ≫ (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M :=
    biproduct.map_π _ _
  have h2 := etaleGalDecompApp_hom_π (katoLCCover n) x ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M)
  have h3 : katoLCEvalLift n M ≫ biproduct.π (fun _ : katoTowG n =>
      (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.obj ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj M)) x = (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.map (katoLCEval n x M) :=
    biproduct.lift_π _ _
  rw [Category.assoc, Category.assoc, h3, Category.assoc]
  erw [h1]
  exact (katoLCPadic_component n M x).trans
    ((congrArg (· ≫ (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M) h2.symm).trans (Category.assoc _ _ _))

/-- The evaluation maps form an isomorphism. -/
theorem katoLCEvalLift_isIso (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    IsIso (katoLCEvalLift n M) := by
  have h := katoLCPadic_decomp n M
  rw [← Category.assoc] at h
  have : IsIso (((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map ((katoLCPadicInducedIso n).hom.app M) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M)) ≫ katoLCEvalLift n M) := by
    rw [h]
    exact IsIso.comp_isIso' inferInstance
      (biproduct.mapIso fun _ : katoTowG n => (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).app M).isIso_hom
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ (katoLCEvalLift n M) _ this

/-- `E_{L'}^{-1}` of the restricted augmentation is the sum of the evaluations. -/
theorem katoLC_sum_eq (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.map ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).map ((galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app M)) =
      ∑ x, (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.map (katoLCEval n x M) := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext a
  refine Eq.trans ?_ (map_sum (katoGBCEvalAt V a)
    (fun x => (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.map (katoLCEval n x M)) Finset.univ).symm
  apply Subtype.ext
  funext t
  refine (finsum_eq_sum_of_fintype _).trans ?_
  erw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  rfl

/-- **(a) at `2`: corestriction is the augmentation.** The trace `ε_* ε^{-1} ⟶ 𝟭` of the cover
`Spec L'_n ⟶ Spec ℚ₂`, at `E^{-1} M`, is `E^{-1}` of the augmentation `M ⊗ ℤ[G_n] ⟶ M`,
`f ↦ ∑ x, f x`, under `katoLCPadicInducedIso`. -/
theorem katoLCPadic_trace (M : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (etaleGU_trace (katoLCCover n)).app ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M) =
      (katoLCPadicInducedIso n).hom.app M ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app M) := by
  apply etaleGal_restriction_faithful (katoLCEps ℚ_[2] (katoLCLn n))
  have h := etaleGU_trace_augmentation (katoLCCover n) ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M)
  rw [biproduct.desc_eq, Preadditive.comp_sum] at h
  have nat : (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app M)) ≫
        (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M =
      (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj M) ≫
        (etaleSheafEquiv (katoLCLn n) katoLCOmega2).inverse.map ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).map ((galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app M)) :=
    (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.naturality _
  rw [← h, Functor.map_comp,
    ← Iso.cancel_iso_hom_right _ _ ((katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).app M),
    Iso.app_hom,
    Preadditive.sum_comp, Category.assoc, nat, katoLC_sum_eq, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (congrArg (· ≫ (katoLCPullbackIso ℚ_[2] (katoLCLn n) katoLCOmega2).hom.app M)
    ((congrArg ((etaleGalDecompApp (katoLCCover n) ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj M)).hom ≫ ·)
      (Category.comp_id _)).trans (etaleGalDecompApp_hom_π _ x _))).trans
    (katoLCPadic_component n M x).symm

/-- `L'_n / ℚ₂` is étale (local instance). -/
local instance katoLCLnEtale : Algebra.Etale ℚ_[2] (katoLCLn n) where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℚ_[2] (katoLCLn n)
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- The discrete `Gal(Ω₂/ℚ₂)`-module `M₂ = (g^* F)_{x̄}` of the restriction of a sheaf `F` on
`Y = Spec ℤ[1/2]` to `Spec ℚ₂`. -/
abbrev katoLCLocalModule (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.obj ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F)

/-- `ε_* ε^{-1} g^* F ≅ E^{-1}(M₂ ⊗ ℤ[G_n])`. -/
def katoLCLocalCoeffIso (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F)) ≅
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCLocalModule F)) :=
  ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}) ⋙ (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0})).mapIso ((etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.app ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F)) ≪≫
    (katoLCPadicInducedIso n).app (katoLCLocalModule F)

/-- **(L3) The local restriction at `2` in coefficient form**:
`RΓ(Y, π_* π^{-1} F) ≅ RΓ(Y_n, π^{-1} F) ⟶ RΓ(Spec L'_n, ε^{-1} g^* F) ≅
RΓ(Spec ℚ₂, ε_* ε^{-1} g^* F) ≅ RΓ(Spec ℚ₂, E^{-1}(M₂ ⊗ ℤ[G_n]))`, the local Shapiro square
for the generic fibre `Spec L'_n` of `T'_n` (`katoLCPadic_isPullback`). -/
def katoLCLocalRes (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)))) ⟶
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCLocalModule F))))) :=
  etaleLGShapiroRes (katoLCPadic_isPullback n)
      (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
        (S := Localization.Away (2 : 𝓞 (Kn n))))
      (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n)) F ≫
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ (katoLCLocalCoeffIso n F).hom))

/-- **(L3) The local restriction at `2` is `G_n`-equivariant in coefficient form**: the action of
`γ ∈ G_n` on `π_* π^{-1} F` goes to the translation by `γ` on `M₂ ⊗ ℤ[G_n]`. -/
theorem katoLCLocalRes_equivariant (γ : katoTowG n)
    (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY (etaleGalSheafAct (katoTowCover n) γ F))) ≫
      katoLCLocalRes n F =
    katoLCLocalRes n F ≫ (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
          (katoLCLocalModule F))))) := by
  have hE := etaleLG_shapiroRes_equivariant (katoTowCover n) (katoLCPadic_isPullback n)
    (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
      (S := Localization.Away (2 : 𝓞 (Kn n))))
    (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n)) γ F
  have hN := etaleGalSheafAct_naturality (katoLCCover n) γ
    ((etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.hom.app ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F))
  have hA := katoLCPadic_action n γ (katoLCLocalModule F)
  have hC : etaleGalSheafAct (katoLCCover n) γ ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F) ≫
      (katoLCLocalCoeffIso n F).hom = (katoLCLocalCoeffIso n F).hom ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
          (katoLCLocalModule F)) := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hN.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hA).trans (Category.assoc _ _ _).symm)))
  rw [katoLCLocalRes, ← Category.assoc, hE, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← etaleFBC_sheafInDegreeZeroMap_comp]
  change _ ≫ (etaleGamma _).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
    (etaleSheafInDegreeZeroMap _ (etaleGalSheafAct (katoLCCover n) γ _ ≫ _))) = _
  rw [hC, etaleFBC_sheafInDegreeZeroMap_comp, Functor.map_comp, Functor.map_comp]

open ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.IwasawaLimit in
/-- `M ↦ RΓ(Spec ℚ₂, E^{-1} M)`. -/
abbrev katoLCCoeffFun :
    DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) ⥤ DerivedCategory.Plus AddCommGrpCat.{0} :=
  (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse ⋙
    etaleK16DegreeZeroFunctor (Spec (CommRingCat.of ℚ_[2])) ⋙ DerivedCategory.Plus.Q ⋙
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus

theorem katoLCCoeffFun_additive : katoLCCoeffFun.Additive := by
  have : (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.Additive :=
    inferInstanceAs ((etaleSheafEquiv ℚ_[2] katoLCOmega2).symm.functor.Additive)
  have : (etaleK16DegreeZeroFunctor (Spec (CommRingCat.of ℚ_[2]))).Additive :=
    { map_add := fun {_ _ _ _} => by
        ext1
        exact (CochainComplex.singleFunctor (EtaleAb (Spec (CommRingCat.of ℚ_[2]))) 0).map_add }
  have : (DerivedCategory.Plus.Q (C := EtaleAb (Spec (CommRingCat.of ℚ_[2])))).Additive :=
    inferInstance
  have : (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.Additive :=
    inferInstance
  unfold katoLCCoeffFun
  infer_instance

open ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.IwasawaLimit in
/-- **(L3) Kernels of the local restriction on the `+`-part.** Let `δ ∈ G_n` be complex
conjugation and `p₊ = deltaCModProj : M₂ ⊗ ℤ[G_n] ⟶ M₂ ⊗ ℤ[Γ_n]` (`Γ_n = G_n/⟨δ⟩`, sum over the
fibres). If `2` is invertible on `RΓ(Y, π_* π^{-1} F)` and on `RΓ(Spec ℚ₂, E^{-1}(M₂ ⊗ ℤ[G_n]))`,
then on the `e₊`-part of `RΓ(Y, π_* π^{-1} F)` the kernel of the local restriction
`katoLCLocalRes` equals the kernel of its composite with `p₊`. -/
theorem katoLCLocalRes_plus_kernel (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0})
    (u : (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)))) ⟶
      (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)))))
    (hu : u + u = 𝟙 _)
    (v : katoLCCoeffFun.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
        (katoLCLocalModule F)) ⟶
      katoLCCoeffFun.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
        (katoLCLocalModule F)))
    (hv : v + v = 𝟙 _) {Z : DerivedCategory.Plus AddCommGrpCat.{0}}
    (z : Z ⟶ (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)))))
    (hz : z ≫ deltaCEPlus ((etaleGamma katoTowY).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap katoTowY
        (etaleGalSheafAct (katoTowCover n) (deltaCConj n) F)))) u = z) :
    z ≫ katoLCLocalRes n F = 0 ↔
      z ≫ katoLCLocalRes n F ≫ katoLCCoeffFun.map
        ((deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app
          (katoLCLocalModule F)) = 0 := by
  have := katoLCCoeffFun_additive
  have hps := congrArg (fun t => t.app (katoLCLocalModule F))
    (deltaCModProj_comp_norm (katoLCQ2 n) (π := deltaCPi n) (katoLCQ2_continuous n)
      (deltaCSetup_level n))
  simp only [NatTrans.comp_app, NatTrans.app_add, NatTrans.id_app] at hps
  have hps' := congrArg katoLCCoeffFun.map hps
  rw [Functor.map_comp, Functor.map_add, CategoryTheory.Functor.map_id] at hps'
  exact katoLC_plus_kernel _ _ _ _ _ hps' u hu v hv (katoLCLocalRes_equivariant n (deltaCConj n) F)
    z hz

/-- An embedding `j : ℚ̄ ⟶ Ω₂` over `ℚ` (local instance): the embedding ℚ̄ → Ω₂ is the Galois-group
package's fixed `qbarEmb (Ωp 2)` (`katoLEEmb`, `katoLEEmb_eq`), so the global and local sides use one
ℚ̄ → Ω₂ throughout; Kato's printed statements are independent of the choice of embedding, so the
faithfulness of the cited statements is unaffected. -/
local instance katoLCAlgebraQbar : Algebra katoGTOmega katoLCOmega2 :=
  katoLEEmb.toRingHom.toAlgebra

/-- The tower `ℚ ⟶ ℚ̄ ⟶ Ω₂` (local instance). -/
local instance katoLCScalarTowerQbar : IsScalarTower ℚ katoGTOmega katoLCOmega2 :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (katoLEEmb.commutes x).symm

/-- **The decomposition group at `2`**: `ι : Gal(Ω₂/ℚ₂) →* Gal(ℚ̄/ℚ)`, restriction to `j(ℚ̄)`. -/
def katoLCIota : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  (AlgEquiv.restrictNormalHom katoGTOmega).comp (AlgEquiv.restrictScalarsHom ℚ)

theorem katoLCIota_apply (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : katoGTOmega) :
    algebraMap katoGTOmega katoLCOmega2 (katoLCIota σ y) = σ (algebraMap katoGTOmega katoLCOmega2 y) :=
  AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalarsHom ℚ σ) katoGTOmega y

theorem katoLCIota_continuous : Continuous katoLCIota := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro s hs
  rw [Filter.mem_map]
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ℚ katoGTOmega s).1 hs
  let S : Set katoLCOmega2 := Set.range fun i : Fin (Module.finrank ℚ E) =>
    algebraMap katoGTOmega katoLCOmega2 (Module.finBasis ℚ E i : katoGTOmega)
  have hS : FiniteDimensional ℚ_[2] (IntermediateField.adjoin ℚ_[2] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine Filter.mem_of_superset
    ((IntermediateField.adjoin ℚ_[2] S).fixingSubgroup_isOpen.mem_nhds (one_mem _)) ?_
  intro σ hσ
  apply hEs
  refine ZInQ.Contrib.KatoGaloisOpenSubgroup.galOpen_mem_fixingSubgroup_of_basis katoGTOmega E _
    fun i => ?_
  apply (algebraMap katoGTOmega katoLCOmega2).injective
  rw [katoLCIota_apply]
  exact hσ ⟨_, IntermediateField.subset_adjoin ℚ_[2] S ⟨i, rfl⟩⟩

theorem katoLC_galKn_ext {γ₁ γ₂ : katoTowG n}
    (h : γ₁ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      γ₂ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) : γ₁ = γ₂ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen]
  exact h

/-- **The local and global cyclotomic restrictions agree**: `q_ℚ ∘ ι = q₂` on `Gal(Ω₂/ℚ₂)`
(both send `σ` to the element of `G_n` acting on `ζ_{2^{n+2}}` as `σ` does). -/
theorem katoLCQ2_eq_comp (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    katoGBQ n (katoLCIota σ) = katoLCQ2 n σ := by
  set ζ := IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) with hζdef
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)
  set e₁ : Kn n →+* katoLCOmega2 :=
    (algebraMap katoGTOmega katoLCOmega2).comp (algebraMap (Kn n) katoGTOmega) with he₁
  set e₂ : Kn n →+* katoLCOmega2 :=
    (algebraMap (katoLCLn n) katoLCOmega2).comp (katoLCKnHom n).toRingHom with he₂
  set γ₁ := katoGBQ n (katoLCIota σ)
  set γ₂ := katoLCQ2 n σ
  have h1 : ∀ x, σ (e₁ x) = e₁ (γ₁ x) := fun x => by
    change σ (algebraMap katoGTOmega katoLCOmega2 (algebraMap (Kn n) katoGTOmega x)) =
      algebraMap katoGTOmega katoLCOmega2 (algebraMap (Kn n) katoGTOmega
        ((katoLCIota σ).restrictNormal (Kn n) x))
    rw [AlgEquiv.restrictNormal_commutes, katoLCIota_apply]
  have h2 : ∀ x, σ (e₂ x) = e₂ (γ₂ x) := fun x => by
    have hg := katoLCKnHom_galois n γ₂ (γ₂ x)
    have e : γ₂⁻¹ (γ₂ x) = x := γ₂.symm_apply_apply x
    rw [e, show katoLCTau n γ₂ = σ⁻¹.restrictNormal (katoLCLn n) from katoLCTau_Q2 n σ] at hg
    change σ (algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n x)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n (γ₂ x))
    rw [hg, AlgEquiv.restrictNormal_commutes]
    exact σ.apply_symm_apply _
  have hp₁ : IsPrimitiveRoot (e₁ ζ) (2 ^ (n + 2)) := hζ.map_of_injective e₁.injective
  have hp₂ : IsPrimitiveRoot (e₂ ζ) (2 ^ (n + 2)) := hζ.map_of_injective e₂.injective
  obtain ⟨k, -, hk⟩ := hp₂.eq_pow_of_pow_eq_one hp₁.pow_eq_one
  have ha := IsPrimitiveRoot.autToPow_spec ℚ hζ γ₂
  apply katoLC_galKn_ext n
  apply e₁.injective
  rw [← h1, ← hk, map_pow, h2, ← ha, map_pow, ← pow_mul, mul_comm, pow_mul, hk, ← map_pow, ha]

/-- `Res_ι : Mod_{Gal(ℚ̄/ℚ)} ⥤ Mod_{Gal(Ω₂/ℚ₂)}`, restriction to the decomposition group. -/
abbrev katoLCResDecomp :
    DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) ⥤ DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  galCoindRes katoLCIota katoLCIota_continuous

/-- `Res_ι (N ⊗ ℤ[Γ']) = (Res_ι N) ⊗ ℤ[Γ']` for `a = b ∘ ι`, the identity on functions
`Γ' → N`. -/
def katoLCResTensorIsoOf {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ']
    [Finite Γ'] (a : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* Γ') (ha : Continuous a)
    (b : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Γ') (hb : Continuous b)
    (hab : ∀ σ, b (katoLCIota σ) = a σ) :
    katoLCResDecomp ⋙ galCoindTensor a ha ≅ galCoindTensor b hb ⋙ katoLCResDecomp :=
  NatIso.ofComponents
    (fun N => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun σ => by
      ext f
      funext x
      change (N.obj.ρ (katoLCIota σ)).asHom.hom (f (x * a σ)) =
        (N.obj.ρ (katoLCIota σ)).asHom.hom (f (x * b (katoLCIota σ)))
      rw [hab])))
    (fun _ => rfl)

/-- `Res_ι (N ⊗ ℤ[G_n]) = (Res_ι N) ⊗ ℤ[G_n]`. -/
def katoLCResTensorIso :
    katoLCResDecomp ⋙ galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n) ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙ katoLCResDecomp :=
  katoLCResTensorIsoOf _ _ _ _ (katoLCQ2_eq_comp n)

/-- **(L3) Restriction of coefficients commutes with the translation action.** -/
theorem katoLCResTensorIso_translate (γ : katoTowG n)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
        (katoLCResDecomp.obj N) ≫ (katoLCResTensorIso n).hom.app N =
      (katoLCResTensorIso n).hom.app N ≫
        katoLCResDecomp.map ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N) := by
  ext f
  rfl

/-- **(L3) Restriction of coefficients commutes with the augmentation.** -/
theorem katoLCResTensorIso_sum (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app (katoLCResDecomp.obj N) =
      (katoLCResTensorIso n).hom.app N ≫
        katoLCResDecomp.map ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N) := by
  ext f
  rfl

open ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.IwasawaLimit in
/-- **(L3) Restriction of coefficients commutes with `p₊`**: under `Res_ι`, the coefficient
projection `deltaCModProj : N ⊗ ℤ[G_n] ⟶ N ⊗ ℤ[Γ_n]` for `q_ℚ` is the one for `q₂`. -/
theorem katoLCResTensorIso_proj (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app (katoLCResDecomp.obj N) ≫
        (katoLCResTensorIsoOf ((deltaCPi n).comp (katoLCQ2 n))
          (deltaC_continuous_comp (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n))
          ((deltaCPi n).comp (katoGBQ n))
          (deltaC_continuous_comp (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n))
          (fun σ => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, katoLCQ2_eq_comp])).hom.app N =
      (katoLCResTensorIso n).hom.app N ≫
        katoLCResDecomp.map ((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N) := by
  ext f
  rfl

end Ring

end Padic

end ZInQ.Manuscript.RC.KatoSupport

import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericCounit
import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImageComp

/-! # The generic-point comparison at the `ℚ₂`-point

Notation: `Y = Spec ℤ[1/2]`, `U = Spec ℤ[1/(2M)]`, `j : U ⟶ Y` (`katoFullOpen ℚ M`),
`η : Spec ℚ ⟶ U` the generic point (`katoGTEtaQ M`), `ℚ̄ = katoGTOmega`, `Ω₂ = katoLCOmega2`
(an algebraic closure of `ℚ₂`) with the embedding `ℚ̄ ⟶ Ω₂` and the decomposition map
`ι : Gal(Ω₂/ℚ₂) →* Gal(ℚ̄/ℚ)` (`katoLCIota`), `g : Spec ℚ₂ ⟶ Y` along `ℤ[1/2] ⟶ ℚ₂`.

Main result, **(P1)** `katoGPIso`:
`galoisSheaf η ℚ̄ ⋙ j_* ⋙ g^* ⋙ E_{ℚ₂} ≅ Res_ι`, natural in the discrete `Gal(ℚ̄/ℚ)`-module.

Proof.
* `katoGP_g_eq`, `katoGP_etaQ_comp`: `g = ε ≫ η_Y` and `η ≫ j = η_Y`, where
  `η_Y : Spec ℚ ⟶ Y` is the generic point of `Y` and `ε : Spec ℚ₂ ⟶ Spec ℚ`.
* Hence `g^* j_* η_* ≅ ε^* η_Y^* (η_Y)_* ≅ ε^*` (`katoGPGlobalStep`), by composition of direct
  and inverse images and the generic counit `η_Y^* (η_Y)_* ≅ 𝟭` (`etaleGenericCounitIso`).
* Field level (`katoGPStalkIso`, `katoGPFieldIso`): the stalk of `ε^* F` at `Spec Ω₂` is the
  stalk of `F` at the induced point of `(Spec ℚ)_ét` (comparison of stalks for the inverse image,
  `katoGP_comap_germ`), whose fibres are those of `Spec ℚ̄` via `u ↦ Spec(ℚ̄ ⟶ Ω₂) ≫ u`
  (`katoGPFibMap_bijective`: injective since `ℚ̄ ⟶ Ω₂` is injective, by
  `Scheme.SpecToEquivOfField`; surjective since an étale `ℚ`-algebra is finite, so its image in
  `Ω₂` is algebraic over `ℚ` and lies in `ℚ̄`). The comparison is `ι`-equivariant
  (`katoGPFibIso'_smul`, `katoGPTheta_act`).

**(P2, coefficient form)** `katoGPLocRes M N : RΓ(Y, j_* Ñ) ⟶ RΓ(Spec ℚ₂, (Res_ι N)~)`: restriction of
derived sections along `g` followed by `g^* j_* galoisSheaf N ≅ E₂^{-1}(Res_ι N)` (`katoGPSheafIso`),
natural in `N` (`katoGPLocRes_naturality`). For `a = b ∘ ι`, `katoGPLocResOf` composes it with
`Res_ι (N ⊗ ℤ[Γ']) = (Res_ι N) ⊗ ℤ[Γ']` (`katoLCResTensorIsoOf`); `katoGPLocResOf_comm`: it intertwines
coefficient maps that correspond under restriction. For `G_n` (`katoGPLocResT`): compatibility with
translation (`katoGPLocResT_translate`), augmentation (`katoGPLocResT_sum`) and `p₊`
(`katoGPLocResT_proj`), and the kernel statement on the `e₊`-part (`katoGPLocResT_plus_kernel`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleGenericStalk

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Rings

attribute [local instance] katoLCPadicAlgebraR

theorem katoGP_isUnit_two : IsUnit (algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ)) := by
  rw [map_ofNat]
  exact isUnit_iff_ne_zero.mpr two_ne_zero

/-- `ℤ[1/2] ⟶ ℚ` (local instance). -/
local instance katoGPAlgebraQ : Algebra (Localization.Away (2 : 𝓞 ℚ)) ℚ :=
  (IsLocalization.Away.lift (2 : 𝓞 ℚ) katoGP_isUnit_two).toAlgebra

theorem katoGP_isScalarTowerQ : IsScalarTower (𝓞 ℚ) (Localization.Away (2 : 𝓞 ℚ)) ℚ :=
  IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm

/-- `ℚ` is the fraction field of `ℤ[1/2]` (local instance). -/
local instance katoGPIsFractionRing : IsFractionRing (Localization.Away (2 : 𝓞 ℚ)) ℚ :=
  have := katoGP_isScalarTowerQ
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (2 : 𝓞 ℚ)) _ ℚ

/-- `g : Spec ℚ₂ ⟶ Y = Spec ℤ[1/2]`. -/
abbrev katoGPg : Spec (CommRingCat.of ℚ_[2]) ⟶ katoTowY :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2]))

/-- The generic point `η_Y : Spec ℚ ⟶ Y`. -/
abbrev katoGPEtaY : Spec (CommRingCat.of ℚ) ⟶ katoTowY :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ))

/-- `ε : Spec ℚ₂ ⟶ Spec ℚ`. -/
abbrev katoGPEps : Spec (CommRingCat.of ℚ_[2]) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[2]))

/-- `g = ε ≫ η_Y`: the point `Spec ℚ₂ ⟶ Y` factors through the generic point. -/
theorem katoGP_g_eq : katoGPg = katoGPEps ≫ katoGPEtaY := by
  rw [← Spec.map_comp]
  change Spec.map _ = Spec.map _
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 ℚ))
  ext x
  change IsLocalization.lift _ (algebraMap (𝓞 ℚ) (Localization.Away (2 : 𝓞 ℚ)) x) =
    algebraMap ℚ ℚ_[2] (IsLocalization.lift _ (algebraMap (𝓞 ℚ) (Localization.Away (2 : 𝓞 ℚ)) x))
  rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
  rfl

/-- `η_Y = η ≫ j` for the generic point `η` of `U = Spec ℤ[1/(2M)]` and `j : U ⟶ Y`. -/
theorem katoGP_etaQ_comp (M : ℕ) [NeZero M] :
    katoGTEtaQ M ≫ katoFullOpen ℚ M = katoGPEtaY := by
  simp only [katoGTEtaQ, k16GenericPoint, katoFullOpen]
  rw [← Spec.map_comp]
  change Spec.map _ = Spec.map _
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 ℚ))
  ext x
  change IsLocalization.lift _ (katoFullRingMap ℚ M
      (algebraMap (𝓞 ℚ) (Localization.Away (2 : 𝓞 ℚ)) x)) =
    IsLocalization.lift _ (algebraMap (𝓞 ℚ) (Localization.Away (2 : 𝓞 ℚ)) x)
  rw [katoFullRingMap_algebraMap, IsLocalization.lift_eq, IsLocalization.lift_eq]

end Rings

section Germ

universe u

/-- Germs under the comparison of stalks for the inverse image: the germ of `a ∈ F(W)` at a
point of `W ×_Y X` over the geometric point `s` goes to the germ of the unit image of `a`. -/
theorem katoGP_comap_germ {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (W : Y.Etale)
    (w : (comapPoint f s).fiber.obj W) :
    (comapPoint f s).toPresheafFiber W w F.obj ≫
        ((Scheme.pointSmallEtale s).sheafFiberComapIso (etaleBaseChange f)
          (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}).hom.app F =
      ((etaleInverseImageAdjunction f).unit.app F).hom.app (op W) ≫
        (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj W) w
          ((etaleInverseImage f).obj F).obj := by
  set adj := etaleInverseImageAdjunction f
  set Φ := Scheme.pointSmallEtale s
  set iso := Φ.sheafFiberComapIso (etaleBaseChange f)
    (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}
  have hTC := toPresheafFiber_comap_counit f s ((etaleInverseImage f).obj F) W w
  have hnat : (comapPoint f s).toPresheafFiber W w F.obj ≫
      (comapPoint f s).sheafFiber.map (adj.unit.app F) =
      (adj.unit.app F).hom.app (op W) ≫ (comapPoint f s).toPresheafFiber W w
        ((etaleDirectImage f AddCommGrpCat.{u}).obj ((etaleInverseImage f).obj F)).obj :=
    (comapPoint f s).toPresheafFiber_naturality (adj.unit.app F).hom W w
  have hiso : (comapPoint f s).sheafFiber.map (adj.unit.app F) ≫
      iso.hom.app ((etaleDirectImage f AddCommGrpCat.{u}).obj ((etaleInverseImage f).obj F)) =
      iso.hom.app F ≫ Φ.sheafFiber.map ((etaleInverseImage f).map (adj.unit.app F)) :=
    iso.hom.naturality (adj.unit.app F)
  have htri : (etaleInverseImage f).map (adj.unit.app F) ≫
      adj.counit.app ((etaleInverseImage f).obj F) = 𝟙 _ :=
    adj.left_triangle_components F
  have e1 : Φ.sheafFiber.map ((etaleInverseImage f).map (adj.unit.app F)) ≫
      Φ.sheafFiber.map (adj.counit.app ((etaleInverseImage f).obj F)) = 𝟙 _ :=
    (Φ.sheafFiber.map_comp _ _).symm.trans ((congrArg Φ.sheafFiber.map htri).trans
      (Φ.sheafFiber.map_id _))
  calc (comapPoint f s).toPresheafFiber W w F.obj ≫ iso.hom.app F
      = ((comapPoint f s).toPresheafFiber W w F.obj ≫ iso.hom.app F) ≫ 𝟙 _ :=
        (Category.comp_id _).symm
    _ = ((comapPoint f s).toPresheafFiber W w F.obj ≫ iso.hom.app F) ≫
          (Φ.sheafFiber.map ((etaleInverseImage f).map (adj.unit.app F)) ≫
            Φ.sheafFiber.map (adj.counit.app ((etaleInverseImage f).obj F))) :=
        congrArg _ e1.symm
    _ = (comapPoint f s).toPresheafFiber W w F.obj ≫
          ((iso.hom.app F ≫ Φ.sheafFiber.map ((etaleInverseImage f).map (adj.unit.app F))) ≫
            Φ.sheafFiber.map (adj.counit.app ((etaleInverseImage f).obj F))) :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = (comapPoint f s).toPresheafFiber W w F.obj ≫
          (((comapPoint f s).sheafFiber.map (adj.unit.app F) ≫
            iso.hom.app ((etaleDirectImage f AddCommGrpCat.{u}).obj ((etaleInverseImage f).obj F))) ≫
            Φ.sheafFiber.map (adj.counit.app ((etaleInverseImage f).obj F))) :=
        congrArg (fun k => (comapPoint f s).toPresheafFiber W w F.obj ≫
          (k ≫ Φ.sheafFiber.map (adj.counit.app ((etaleInverseImage f).obj F)))) hiso.symm
    _ = ((comapPoint f s).toPresheafFiber W w F.obj ≫
          (comapPoint f s).sheafFiber.map (adj.unit.app F)) ≫
          (iso.hom.app ((etaleDirectImage f AddCommGrpCat.{u}).obj ((etaleInverseImage f).obj F)) ≫
            Φ.sheafFiber.map (adj.counit.app ((etaleInverseImage f).obj F))) :=
        (congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
    _ = ((adj.unit.app F).hom.app (op W) ≫ (comapPoint f s).toPresheafFiber W w
          ((etaleDirectImage f AddCommGrpCat.{u}).obj ((etaleInverseImage f).obj F)).obj) ≫
          (iso.hom.app ((etaleDirectImage f AddCommGrpCat.{u}).obj ((etaleInverseImage f).obj F)) ≫
            Φ.sheafFiber.map (adj.counit.app ((etaleInverseImage f).obj F))) :=
        congrArg (· ≫ _) hnat
    _ = _ := (Category.assoc _ _ _).trans
        (congrArg (fun k => (adj.unit.app F).hom.app (op W) ≫ k) hTC)

/-- Germs under the stalk isomorphism induced by an isomorphism of fibre functors. -/
theorem katoGP_pointSheafFiberIso_germ {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {Φ₁ Φ₂ : J.Point.{u}} (e : Φ₁.fiber ≅ Φ₂.fiber) (F : Sheaf J AddCommGrpCat.{u}) (X : C)
    (x : Φ₁.fiber.obj X) :
    Φ₁.toPresheafFiber X x F.obj ≫ (pointSheafFiberIsoOfFiberIso e AddCommGrpCat.{u}).hom.app F =
      Φ₂.toPresheafFiber X (e.hom.app X x) F.obj := by
  simp only [pointSheafFiberIsoOfFiberIso, Functor.whiskerLeft_app,
    GrothendieckTopology.Point.Hom.presheafFiber_app]
  exact GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ X x

end Germ

section Field

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

/-- Morphisms from an affine scheme to `Spec ℚ` are unique. -/
theorem katoGP_toSpecQ_ext {A : Type} [CommRing A]
    (f g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℚ)) : f = g := by
  rw [← Spec.map_preimage f, ← Spec.map_preimage g]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

/-- Precomposition with `Spec(ℚ̄ ⟶ Ω₂)` is injective on morphisms `Spec ℚ̄ ⟶ X`. -/
theorem katoGP_spec_cancel {X : Scheme.{0}} {a b : Spec (CommRingCat.of katoGTOmega) ⟶ X}
    (h : Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ b) : a = b := by
  have hJ : Mono (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) :=
    ConcreteCategory.mono_of_injective _ (algebraMap katoGTOmega katoLCOmega2).injective
  obtain ⟨⟨x₁, φ₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField katoGTOmega X).symm.surjective a
  obtain ⟨⟨x₂, φ₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField katoGTOmega X).symm.surjective b
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h ⊢
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc] at h
  have h' := (Scheme.SpecToEquivOfField katoLCOmega2 X).symm.injective
    (a₁ := ⟨x₁, φ₁ ≫ CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)⟩)
    (a₂ := ⟨x₂, φ₂ ≫ CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)⟩) h
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h'
  have key : (⟨x₁, φ₁⟩ : Σ x, X.residueField x ⟶ CommRingCat.of katoGTOmega) = ⟨x₂, φ₂⟩ :=
    Scheme.SpecToEquivOfField_eq_iff.mpr ⟨e, (cancel_mono _).mp (he.trans (Category.assoc _ _ _).symm)⟩
  have hk := congrArg (Scheme.SpecToEquivOfField katoGTOmega X).symm key
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hk
  exact hk

/-- An element of `Ω₂` integral over `ℚ` lies in `ℚ̄`. -/
theorem katoGP_mem_range_of_isIntegral {x : katoLCOmega2} (hx : IsIntegral ℚ x) :
    x ∈ (algebraMap katoGTOmega katoLCOmega2).range := by
  have hx' : IsIntegral katoGTOmega x := hx.tower_top
  rw [← minpoly.natDegree_eq_one_iff]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (IsAlgClosed.degree_eq_one_of_irreducible katoGTOmega (minpoly.irreducible hx'))

/-- Every morphism `Spec Ω₂ ⟶ X`, `X` étale over `ℚ`, factors through `Spec(ℚ̄ ⟶ Ω₂)`. -/
theorem katoGP_exists_lift {X : (Spec (CommRingCat.of ℚ)).Etale}
    (t : Spec (CommRingCat.of katoLCOmega2) ⟶ X.left) :
    ∃ u : Spec (CommRingCat.of katoGTOmega) ⟶ X.left,
      Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ u = t ∧
        u ≫ X.hom = geomPt ℚ katoGTOmega := by
  obtain ⟨R, j, _, y', hy'⟩ : ∃ (R : CommRingCat) (j : Spec R ⟶ X.left)
      (_ : IsOpenImmersion j) (y' : Spec (.of katoLCOmega2) ⟶ Spec R), y' ≫ j = t := by
    obtain ⟨R, j, _, hj, _⟩ := X.left.exists_affine_mem_range_and_range_subset
      (x := t.base default) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j t ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  have : Etale X.hom := X.prop
  let φ := Spec.preimage (j ≫ X.hom)
  have hφ : Spec.map φ = j ≫ X.hom := Spec.map_preimage _
  have het : φ.hom.Etale := by
    have : Etale (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this
  let _ : Algebra ℚ R := φ.hom.toAlgebra
  have : Algebra.Etale ℚ R := het
  have : Module.Finite ℚ R := Algebra.FormallyUnramified.finite_of_free ℚ R
  let ψ := Spec.preimage y'
  have hψ : Spec.map ψ = y' := Spec.map_preimage _
  have hint : ∀ r : R, IsIntegral ℚ (ψ.hom r) := by
    intro r
    let ψa : R →ₐ[ℚ] katoLCOmega2 :=
      { ψ.hom with
        commutes' := fun q => congrArg (fun f : ℚ →+* katoLCOmega2 => f q)
          (RingHom.ext_rat (ψ.hom.comp φ.hom) (algebraMap ℚ katoLCOmega2)) }
    exact (Algebra.IsIntegral.isIntegral r).map ψa
  have hmem : ∀ r : R, ψ.hom r ∈ (algebraMap katoGTOmega katoLCOmega2).range :=
    fun r => katoGP_mem_range_of_isIntegral (hint r)
  let e : katoGTOmega ≃+* (algebraMap katoGTOmega katoLCOmega2).range :=
    RingEquiv.ofBijective (algebraMap katoGTOmega katoLCOmega2).rangeRestrict
      ⟨fun a b h => (algebraMap katoGTOmega katoLCOmega2).injective (congrArg Subtype.val h),
        (algebraMap katoGTOmega katoLCOmega2).rangeRestrict_surjective⟩
  let ψ' : R ⟶ CommRingCat.of katoGTOmega :=
    CommRingCat.ofHom (e.symm.toRingHom.comp (ψ.hom.codRestrict _ hmem))
  have hψ' : ψ' ≫ CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2) = ψ := by
    ext r
    exact congrArg Subtype.val (e.apply_symm_apply ⟨ψ.hom r, hmem r⟩)
  refine ⟨Spec.map ψ' ≫ j, ?_, katoGP_toSpecQ_ext _ _⟩
  rw [← Spec.map_comp_assoc, hψ', hψ, hy']

/-- The comparison of fibres `u ↦ Spec(ℚ̄ ⟶ Ω₂) ≫ u`, from the geometric point `Spec ℚ̄` of
`Spec ℚ` to the geometric point `Spec Ω₂ ⟶ Spec ℚ₂ ⟶ Spec ℚ`. -/
def katoGPFibMap (W : (Spec (CommRingCat.of ℚ)).Etale) (u : Fib ℚ katoGTOmega W) :
    (Scheme.pointSmallEtale (geomPt ℚ_[2] katoLCOmega2 ≫ katoGPEps)).fiber.obj W :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ u.left)
    (katoGP_toSpecQ_ext _ _)

theorem katoGPFibMap_left (W : (Spec (CommRingCat.of ℚ)).Etale) (u : Fib ℚ katoGTOmega W) :
    (katoGPFibMap W u).left =
      Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ u.left :=
  rfl

theorem katoGPFibMap_bijective (W : (Spec (CommRingCat.of ℚ)).Etale) :
    Function.Bijective (katoGPFibMap W) := by
  constructor
  · intro u₁ u₂ h
    apply Over.OverMorphism.ext
    exact katoGP_spec_cancel (congrArg CommaMorphism.left h)
  · intro t
    obtain ⟨u, hu, hu'⟩ := katoGP_exists_lift (X := W) t.left
    exact ⟨Over.homMk u hu', Over.OverMorphism.ext hu⟩

/-- The comparison of fibres as an isomorphism of fibre functors. -/
def katoGPFibIso : (point ℚ katoGTOmega).fiber ≅
    (Scheme.pointSmallEtale (geomPt ℚ_[2] katoLCOmega2 ≫ katoGPEps)).fiber :=
  NatIso.ofComponents (fun W => Equiv.toIso (Equiv.ofBijective _ (katoGPFibMap_bijective W)))
    (by
      intro W W' f
      ext u
      apply Over.OverMorphism.ext
      exact (Category.assoc _ _ _).symm)

/-- The point of `(Spec ℚ)_ét` induced by the geometric point `Spec Ω₂ ⟶ Spec ℚ₂` along `ε`. -/
abbrev katoGPPsi : (Spec (CommRingCat.of ℚ)).smallEtaleTopology.Point :=
  comapPoint katoGPEps (geomPt ℚ_[2] katoLCOmega2)

/-- The fibres of the geometric point `Spec ℚ̄` are the fibres of the induced point. -/
def katoGPFibIso' : (point ℚ katoGTOmega).fiber ≅ katoGPPsi.fiber :=
  katoGPFibIso ≪≫ (etaleComapFiberIso katoGPEps (geomPt ℚ_[2] katoLCOmega2)).symm

theorem katoGPFibIso'_hom_app_left (W : (Spec (CommRingCat.of ℚ)).Etale)
    (u : Fib ℚ katoGTOmega W) :
    (katoGPFibIso'.hom.app W u).left = pullback.lift
      (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ u.left)
      (geomPt ℚ_[2] katoLCOmega2) (katoGP_toSpecQ_ext _ _) :=
  rfl

theorem katoGP_lift_galois {V : Scheme.{0}} (h : V ⟶ Spec (CommRingCat.of ℚ))
    (u : Spec (CommRingCat.of katoGTOmega) ⟶ V) (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
    (w₁ : (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫
      Spec.map (CommRingCat.ofHom ((katoLCIota σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
        katoGTOmega →+* katoGTOmega)) ≫ u) ≫ h = geomPt ℚ_[2] katoLCOmega2 ≫ katoGPEps)
    (w₂ : (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ u) ≫ h =
      geomPt ℚ_[2] katoLCOmega2 ≫ katoGPEps) :
    pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫
        Spec.map (CommRingCat.ofHom ((katoLCIota σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
          katoGTOmega →+* katoGTOmega)) ≫ u) (geomPt ℚ_[2] katoLCOmega2) w₁ =
      Spec.map (CommRingCat.ofHom ((σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
          katoLCOmega2 →+* katoLCOmega2)) ≫
        pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ u)
          (geomPt ℚ_[2] katoLCOmega2) w₂ := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    congr 2
    ext y
    exact katoLCIota_apply σ y
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
    exact (Over.w (galOver σ)).symm

/-- `ι`-equivariance of the comparison of fibres. -/
theorem katoGPFibIso'_smul (W : (Spec (CommRingCat.of ℚ)).Etale) (u : Fib ℚ katoGTOmega W)
    (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    katoGPFibIso'.hom.app W (galOver (katoLCIota σ) ≫ u) =
      galOver σ ≫ katoGPFibIso'.hom.app W u := by
  apply Over.OverMorphism.ext
  change (katoGPFibIso'.hom.app W (galOver (katoLCIota σ) ≫ u)).left =
    (galOver σ).left ≫ (katoGPFibIso'.hom.app W u).left
  rw [katoGPFibIso'_hom_app_left, katoGPFibIso'_hom_app_left]
  exact katoGP_lift_galois W.hom u.left σ _ _

/-- The stalk comparison `θ : F_{ℚ̄} ≅ (ε^* F)_{Ω₂}` for sheaves `F` on `(Spec ℚ)_ét`. -/
def katoGPTheta : (point ℚ katoGTOmega).sheafFiber (A := AddCommGrpCat.{0}) ≅
    etaleInverseImage katoGPEps ⋙ (point ℚ_[2] katoLCOmega2).sheafFiber :=
  pointSheafFiberIsoOfFiberIso katoGPFibIso' AddCommGrpCat.{0} ≪≫
    (point ℚ_[2] katoLCOmega2).sheafFiberComapIso (etaleBaseChange katoGPEps)
      (etaleBaseChange_coverPreserving katoGPEps) AddCommGrpCat.{0}

theorem katoGPTheta_germ (F : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0})
    (W : (Spec (CommRingCat.of ℚ)).Etale) (u : Fib ℚ katoGTOmega W) :
    (point ℚ katoGTOmega).toPresheafFiber W u F.obj ≫ katoGPTheta.hom.app F =
      ((etaleInverseImageAdjunction katoGPEps).unit.app F).hom.app (op W) ≫
        (point ℚ_[2] katoLCOmega2).toPresheafFiber ((etaleBaseChange katoGPEps).obj W)
          (katoGPFibIso'.hom.app W u) ((etaleInverseImage katoGPEps).obj F).obj := by
  have h1 := katoGP_pointSheafFiberIso_germ katoGPFibIso' F W u
  have h2 := katoGP_comap_germ katoGPEps (geomPt ℚ_[2] katoLCOmega2) F W
    (katoGPFibIso'.hom.app W u)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)

/-- `θ` intertwines the action of `σ ∈ Gal(Ω₂/ℚ₂)` on `(ε^* F)_{Ω₂}` with the action of
`ι σ ∈ Gal(ℚ̄/ℚ)` on `F_{ℚ̄}`. -/
theorem katoGPTheta_act (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
    (F : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) :
    (GrothendieckTopology.Point.Hom.sheafFiber (galPointHom (katoLCIota σ))).app F ≫
        katoGPTheta.hom.app F =
      katoGPTheta.hom.app F ≫
        (GrothendieckTopology.Point.Hom.sheafFiber (galPointHom σ)).app
          ((etaleInverseImage katoGPEps).obj F) := by
  apply GrothendieckTopology.Point.presheafFiber_hom_ext
  intro W u
  have l1 := (galAction ℚ katoGTOmega).toPresheafFiber_comp_act F (katoLCIota σ) W u
  have l2 := (galAction ℚ_[2] katoLCOmega2).toPresheafFiber_comp_act
    ((etaleInverseImage katoGPEps).obj F) σ ((etaleBaseChange katoGPEps).obj W)
    (katoGPFibIso'.hom.app W u)
  have l3 := katoGPFibIso'_smul W u σ
  have g1 := (katoGPTheta_germ F W (galOver (katoLCIota σ) ≫ u)).trans
    (congrArg (fun t => ((etaleInverseImageAdjunction katoGPEps).unit.app F).hom.app (op W) ≫
      (point ℚ_[2] katoLCOmega2).toPresheafFiber ((etaleBaseChange katoGPEps).obj W) t
        ((etaleInverseImage katoGPEps).obj F).obj) l3)
  have g2 := katoGPTheta_germ F W u
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) l1)).trans (g1.trans
    ((congrArg _ l2.symm).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) g2.symm)).trans (Category.assoc _ _ _))))

/-- **Field-level comparison along `ε : Spec ℚ₂ ⟶ Spec ℚ`.** For an abelian sheaf `F` on
`(Spec ℚ)_ét`, the Galois module of `ε^* F` is the restriction along `ι` of the Galois module
of `F`. -/
def katoGPStalkIso : (etaleSheafEquiv ℚ katoGTOmega).functor ⋙ katoLCResDecomp ≅
    etaleInverseImage katoGPEps ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (Action.mkIso (katoGPTheta.app F) (fun σ =>
      katoGPTheta_act σ F)))
    (fun {F F'} φ => by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      exact katoGPTheta.hom.naturality φ)

end Field

section Global

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ katoGPIsFractionRing

variable (M : ℕ) [NeZero M]

/-- `j_* η_* ≅ (η_Y)_*`. -/
def katoGPDirectComp :
    etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ≅
      etaleDirectImage katoGPEtaY AddCommGrpCat.{0} :=
  etaleDirectImageComp _ _ _ ≪≫
    eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{0}) (katoGP_etaQ_comp M))

/-- `g^* ≅ ε^* η_Y^*`. -/
def katoGPInverseComp :
    etaleInverseImage katoGPg ≅ etaleInverseImage katoGPEtaY ⋙ etaleInverseImage katoGPEps :=
  eqToIso (congrArg etaleInverseImage katoGP_g_eq) ≪≫
    (etaleInverseImageComp katoGPEps katoGPEtaY).symm

/-- The counit at the generic point of `Y`: `η_Y^* (η_Y)_* ≅ 𝟭`. -/
def katoGPGenericCounit :
    etaleDirectImage katoGPEtaY AddCommGrpCat.{0} ⋙ etaleInverseImage katoGPEtaY ≅
      𝟭 (Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) :=
  etaleGenericCounitIso (Localization.Away (2 : 𝓞 ℚ)) ℚ

/-- `g^* j_* η_* ≅ ε^*`. -/
def katoGPGlobalStep :
    etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙ etaleInverseImage katoGPg ≅
      etaleInverseImage katoGPEps :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (katoGPDirectComp M) _ ≪≫
    Functor.isoWhiskerLeft _ katoGPInverseComp ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight katoGPGenericCounit _ ≪≫ Functor.leftUnitor _

/-- `E₂ ∘ ε^* ∘ E_ℚ^{-1} ≅ Res_ι`. -/
def katoGPFieldIso :
    (etaleSheafEquiv ℚ katoGTOmega).inverse ⋙ etaleInverseImage katoGPEps ⋙
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor ≅
      galCoindRes katoLCIota katoLCIota_continuous :=
  Functor.isoWhiskerLeft _ katoGPStalkIso.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleSheafEquiv ℚ katoGTOmega).counitIso _ ≪≫ Functor.leftUnitor _

/-- **(P1) The generic-point comparison at the `ℚ₂`-point.** For a discrete
`Gal(ℚ̄/ℚ)`-module `N`, the Galois module at `Spec Ω₂ ⟶ Spec ℚ₂` of
`g^* j_* η_* Ñ` is `N` restricted to the decomposition group along `ι`, naturally in `N`. -/
def katoGPIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙ etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleInverseImage katoGPg ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor ≅
      galCoindRes katoLCIota katoLCIota_continuous :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (etaleSheafEquiv ℚ katoGTOmega).inverse
      (Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (katoGPGlobalStep M) _) ≪≫
    katoGPFieldIso

end Global

section LocalRestriction

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ katoGPIsFractionRing

variable (M : ℕ) [NeZero M]

/-- `g^* j_* galoisSheaf ≅ E₂^{-1} ∘ Res_ι` (from `katoGPIso`). -/
def katoGPSheafIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙ etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleInverseImage katoGPg ≅
      katoLCResDecomp ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
        katoGPIso M) _

/-- **The local restriction at `2`** on derived sections of `j_* galoisSheaf N`: restriction of
derived sections along `g : Spec ℚ₂ ⟶ Y`, followed by `g^* j_* galoisSheaf N ≅ E₂^{-1}(Res_ι N)`:
`RΓ(Y, j_* Ñ) ⟶ RΓ(Spec ℚ₂, (Res_ι N)~)`. -/
def katoGPLocRes (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) ⟶
      katoLCCoeffFun.obj (katoLCResDecomp.obj N) :=
  (etaleDerivedPullbackSections katoGPg).app _ ≫
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      ((etaleFBCInverseImageDegreeZero katoGPg _).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((katoGPSheafIso M).hom.app N)))

/-- The local restriction is natural in the discrete `Gal(ℚ̄/ℚ)`-module. -/
theorem katoGPLocRes_naturality {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f : N ⟶ N') :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f)))) ≫
        katoGPLocRes M N' =
      katoGPLocRes M N ≫ katoLCCoeffFun.map (katoLCResDecomp.map f) := by
  have h1 := etaleDerivedPullbackSections_naturality katoGPg (DerivedCategory.Plus.Q.map
    (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
      AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f))))
  have h2 := etaleFBCInverseImageDegreeZero_naturality katoGPg ((etaleDirectImage
    (katoFullOpen ℚ M) AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f))
  have h3 : (etaleInverseImage katoGPg).map ((etaleDirectImage (katoFullOpen ℚ M)
      AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f)) ≫
        (katoGPSheafIso M).hom.app N' =
      (katoGPSheafIso M).hom.app N ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map (katoLCResDecomp.map f) :=
    (katoGPSheafIso M).hom.naturality f
  have h3' := congrArg (fun a => DerivedCategory.Plus.Q.map
    (etaleSheafInDegreeZeroMap (Spec (CommRingCat.of ℚ_[2])) a)) h3
  simp only [etaleFBC_sheafInDegreeZeroMap_comp, Functor.map_comp] at h3'
  unfold katoGPLocRes
  rw [reassoc_of% h1, ← Functor.map_comp, reassoc_of% h2]
  erw [h3']
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun k => (etaleDerivedPullbackSections katoGPg).app _ ≫ k)
    ((congrArg (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      (Category.assoc _ _ _).symm).trans
      ((etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map_comp _ _))

section Tensor

variable {Γ' Γ'' : Type} [Group Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ'] [Finite Γ']
  [Group Γ''] [TopologicalSpace Γ''] [DiscreteTopology Γ''] [Finite Γ'']

/-- **The local restriction in coefficient form**: for `a = b ∘ ι`,
`RΓ(Y, j_* (N ⊗ ℤ[Γ'])~) ⟶ RΓ(Spec ℚ₂, ((Res_ι N) ⊗ ℤ[Γ'])~)`, the local restriction followed by
`Res_ι (N ⊗ ℤ[Γ']) = (Res_ι N) ⊗ ℤ[Γ']` (`katoLCResTensorIsoOf`). -/
def katoGPLocResOf (a : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* Γ') (ha : Continuous a)
    (b : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Γ') (hb : Continuous b)
    (hab : ∀ σ, b (katoLCIota σ) = a σ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor b hb).obj N))))) ⟶
      katoLCCoeffFun.obj ((galCoindTensor a ha).obj (katoLCResDecomp.obj N)) :=
  katoGPLocRes M ((galCoindTensor b hb).obj N) ≫
    katoLCCoeffFun.map ((katoLCResTensorIsoOf a ha b hb hab).inv.app N)

/-- **Compatibility with coefficient maps.** If `f : - ⊗ ℤ[Γ'] ⟶ - ⊗ ℤ[Γ'']` (global) and
`f₂` (local) correspond under restriction of coefficients, the coefficient-form local
restrictions intertwine `RΓ(Y, j_* f)` and `RΓ(Spec ℚ₂, f₂)`. -/
theorem katoGPLocResOf_comm (a : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* Γ') (ha : Continuous a)
    (b : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Γ') (hb : Continuous b)
    (hab : ∀ σ, b (katoLCIota σ) = a σ)
    (a' : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* Γ'') (ha' : Continuous a')
    (b' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Γ'') (hb' : Continuous b')
    (hab' : ∀ σ, b' (katoLCIota σ) = a' σ)
    (f : galCoindTensor b hb ⟶ galCoindTensor b' hb')
    (f₂ : galCoindTensor a ha ⟶ galCoindTensor a' ha')
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (hf : f₂.app (katoLCResDecomp.obj N) ≫ (katoLCResTensorIsoOf a' ha' b' hb' hab').hom.app N =
      (katoLCResTensorIsoOf a ha b hb hab).hom.app N ≫ katoLCResDecomp.map (f.app N)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map (f.app N))))) ≫
        katoGPLocResOf M a' ha' b' hb' hab' N =
      katoGPLocResOf M a ha b hb hab N ≫ katoLCCoeffFun.map (f₂.app (katoLCResDecomp.obj N)) := by
  have hf' : katoLCResDecomp.map (f.app N) ≫ (katoLCResTensorIsoOf a' ha' b' hb' hab').inv.app N =
      (katoLCResTensorIsoOf a ha b hb hab).inv.app N ≫ f₂.app (katoLCResDecomp.obj N) := by
    rw [← cancel_epi ((katoLCResTensorIsoOf a ha b hb hab).hom.app N), Iso.hom_inv_id_app_assoc,
      ← reassoc_of% hf]
    simp
  unfold katoGPLocResOf
  rw [reassoc_of% (katoGPLocRes_naturality M (f.app N))]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun k => katoGPLocRes M ((galCoindTensor b hb).obj N) ≫ k)
    ((katoLCCoeffFun.map_comp _ _).symm.trans ((congrArg katoLCCoeffFun.map hf').trans
      (katoLCCoeffFun.map_comp _ _)))

end Tensor

variable (n : ℕ)

/-- The local restriction in the coefficient form of `G_n`:
`RΓ(Y, j_* (N ⊗ ℤ[G_n])~) ⟶ RΓ(Spec ℚ₂, ((Res_ι N) ⊗ ℤ[G_n])~)`. -/
abbrev katoGPLocResT (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  katoGPLocResOf M (katoLCQ2 n) (katoLCQ2_continuous n) (katoGBQ n) (katoGBQ_continuous n)
    (katoLCQ2_eq_comp n) N

/-- **Translation.** The coefficient-form local restriction intertwines the translation by
`γ ∈ G_n` on both sides. -/
theorem katoGPLocResT_translate (γ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
            ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N))))) ≫
        katoGPLocResT M n N =
      katoGPLocResT M n N ≫ katoLCCoeffFun.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app
          (katoLCResDecomp.obj N)) :=
  katoGPLocResOf_comm M _ _ _ _ _ _ _ _ _ _ _ _ N (katoLCResTensorIso_translate n γ N)

/-- **Augmentation.** Under the coefficient-form local restriction, the augmentation
`N ⊗ ℤ[G_n] ⟶ N` goes to the augmentation of `(Res_ι N) ⊗ ℤ[G_n]`. -/
theorem katoGPLocResT_sum (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
            ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N))))) ≫
        katoGPLocRes M N =
      katoGPLocResT M n N ≫ katoLCCoeffFun.map
        ((galCoindSum (katoLCQ2 n) (katoLCQ2_continuous n)).app (katoLCResDecomp.obj N)) := by
  have hs := katoLCResTensorIso_sum n N
  refine (katoGPLocRes_naturality M ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun k => katoGPLocRes M _ ≫ k)
    ((congrArg katoLCCoeffFun.map ((Iso.inv_hom_id_app_assoc (katoLCResTensorIso n) N _).symm.trans
      (congrArg _ hs.symm))).trans (katoLCCoeffFun.map_comp _ _))

open ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.IwasawaLimit in
/-- **`p₊`.** Under the coefficient-form local restrictions for `G_n` and `Γ_n = G_n/⟨δ⟩`, the
coefficient projection `deltaCModProj` (sum over the fibres of `G_n ↠ Γ_n`) on `N ⊗ ℤ[G_n]` goes
to the one on `(Res_ι N) ⊗ ℤ[G_n]`. -/
theorem katoGPLocResT_proj (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
            ((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N))))) ≫
        katoGPLocResOf M ((deltaCPi n).comp (katoLCQ2 n))
          (deltaC_continuous_comp (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n))
          ((deltaCPi n).comp (katoGBQ n))
          (deltaC_continuous_comp (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n))
          (fun σ => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, katoLCQ2_eq_comp]) N =
      katoGPLocResT M n N ≫ katoLCCoeffFun.map
        ((deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app
          (katoLCResDecomp.obj N)) :=
  katoGPLocResOf_comm M _ _ _ _ _ _ _ _ _ _ _ _ N (katoLCResTensorIso_proj n N)

open ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.IwasawaLimit in
/-- **Kernels on the `+`-part.** If `2` is invertible on `RΓ(Y, j_*(N ⊗ ℤ[G_n])~)` and on
`RΓ(Spec ℚ₂, ((Res_ι N) ⊗ ℤ[G_n])~)`, then on the `e₊`-part (`δ` = complex conjugation acting by
translation) the kernel of the coefficient-form local restriction equals the kernel of its
composite with `p₊ = deltaCModProj`. -/
theorem katoGPLocResT_plus_kernel (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (u : (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
            ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))))) ⟶
      (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
            ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))))))
    (hu : u + u = 𝟙 _)
    (v : katoLCCoeffFun.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
        (katoLCResDecomp.obj N)) ⟶
      katoLCCoeffFun.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
        (katoLCResDecomp.obj N)))
    (hv : v + v = 𝟙 _) {Z : DerivedCategory.Plus AddCommGrpCat.{0}}
    (z : Z ⟶ (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
            ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))))))
    (hz : z ≫ deltaCEPlus ((etaleGamma katoTowY).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap katoTowY
        ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
            ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (deltaCConj n)).app
              N)))))) u = z) :
    z ≫ katoGPLocResT M n N = 0 ↔
      z ≫ katoGPLocResT M n N ≫ katoLCCoeffFun.map
        ((deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app
          (katoLCResDecomp.obj N)) = 0 := by
  have := katoLCCoeffFun_additive
  have hps := congrArg (fun t => t.app (katoLCResDecomp.obj N))
    (deltaCModProj_comp_norm (katoLCQ2 n) (π := deltaCPi n) (katoLCQ2_continuous n)
      (deltaCSetup_level n))
  simp only [NatTrans.comp_app, NatTrans.app_add, NatTrans.id_app] at hps
  have hps' := congrArg katoLCCoeffFun.map hps
  rw [Functor.map_comp, Functor.map_add, CategoryTheory.Functor.map_id] at hps'
  exact katoLC_plus_kernel _ _ _ _ _ hps' u hu v hv
    (katoGPLocResT_translate M n (deltaCConj n) N) z hz

end LocalRestriction

end ZInQ.Manuscript.RC.KatoSupport

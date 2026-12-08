import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.DoublingOverlap
import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.ScalarRigidity
import ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.FiniteOverField
import ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.GlobalSections.Rank

/-! LP5. Canonical global functions and the k-valued specialization. Uncompiled. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace ZInQ.PazukiGlobalDescent

variable {k : Type} [Field k] (A : PkgI3.AbVar k)

/-- Pullback of global functions along the projection from a constant family. -/
theorem bijective_family_appTop (T : Over (Spec (.of k))) :
    Function.Bijective (snd A.X T).left.appTop := by
  haveI : IsIso (pushforwardUnitMap (pullback.snd A.X.hom T.hom)) :=
    PicDict.pushforwardUnitUniversal k A T
  exact bijective_appTop_of_isIso_pushforwardUnitMap (pullback.snd A.X.hom T.hom)

variable [CharZero k]

abbrev kernelRing := Γ((kernel A).left, ⊤)

instance kernelRingAlgebra : Algebra k (kernelRing A) := (kernel A).hom.ΓAlgebra

theorem kernelRing_finite : Module.Finite k (kernelRing A) := by
  haveI := kernel_finite A
  exact finite_globalSections_of_isFinite (kernel A).hom

private instance kernel_isAffine : IsAffine (kernel A).left := by
  haveI := kernel_finite A
  exact isAffine_of_isAffineHom (kernel A).hom

abbrev affineParameter (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

private def kernelAffineIso : kernel A ≅ affineParameter k (kernelRing A) :=
  Over.isoMk (kernel A).left.isoSpec (by
    change (kernel A).left.isoSpec.hom ≫
        Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ (kernel A).hom.appTop) = (kernel A).hom
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
      Category.assoc, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.hom_inv_id,
      Spec.map_id, Category.comp_id])

variable {R : Type} [CommRing R] [Algebra k R]

private def kernelProductIso (R : Type) [CommRing R] [Algebra k R] :
    (affineParameter k R ⊗ kernel A).left ≅ Spec (.of (R ⊗[k] kernelRing A)) :=
  (Over.forget _).mapIso (Iso.refl (affineParameter k R) ⊗ᵢ kernelAffineIso A) ≪≫
    pullbackSpecIso k R (kernelRing A)

private theorem kernelProductIso_fst :
    (kernelProductIso A R).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R
      (R ⊗[k] kernelRing A))) = (fst (affineParameter k R) (kernel A)).left := by
  change ((𝟙 (affineParameter k R) ⊗ₘ (kernelAffineIso A).hom).left ≫
    (pullbackSpecIso k R (kernelRing A)).hom) ≫ _ = _
  rw [Category.assoc, pullbackSpecIso_hom_fst']
  change (((𝟙 (affineParameter k R)) ⊗ₘ (kernelAffineIso A).hom) ≫
    fst (affineParameter k R) (affineParameter k (kernelRing A))).left = _
  simp

private theorem kernelProductIso_snd :
    (kernelProductIso A R).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : kernelRing A →ₐ[k] R ⊗[k] kernelRing A).toRingHom) =
    (snd (affineParameter k R) (kernel A)).left ≫ (kernel A).left.isoSpec.hom := by
  change ((𝟙 (affineParameter k R) ⊗ₘ (kernelAffineIso A).hom).left ≫
    (pullbackSpecIso k R (kernelRing A)).hom) ≫ _ = _
  rw [Category.assoc, pullbackSpecIso_hom_snd]
  change (((𝟙 (affineParameter k R)) ⊗ₘ (kernelAffineIso A).hom) ≫
    snd (affineParameter k R) (affineParameter k (kernelRing A))).left = _
  rw [tensorHom_snd, Over.comp_left] <;> rfl

private abbrev coordinateScheme (R : Type) [CommRing R] [Algebra k R] :
    (overlap A (affineParameter k R)).left ⟶ Spec (.of (R ⊗[k] kernelRing A)) :=
  (toKernelParameter A (affineParameter k R)).left ≫ (kernelProductIso A R).hom

/-- Pullback along the actual projection identifies the entire overlap's
global functions with the tensor algebra of the finite kernel. -/
def overlapFunctions (R : Type) [CommRing R] [Algebra k R] :
    (R ⊗[k] kernelRing A) ≃+* Γ((overlap A (affineParameter k R)).left, ⊤) :=
  RingEquiv.ofBijective ((Scheme.ΓSpecIso (.of (R ⊗[k] kernelRing A))).inv ≫
    (coordinateScheme A R).appTop).hom (by
      rw [Scheme.Hom.comp_appTop]
      exact (bijective_family_appTop A _).comp
        ((ConcreteCategory.bijective_of_isIso (kernelProductIso A R).hom.appTop).comp
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)))

/-- The chosen k-valued parameter, as a map in schemes over k. -/
def parameterPoint (t₀ : R →ₐ[k] k) :
    𝟙_ (Over (Spec (.of k))) ⟶ affineParameter k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom t₀.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom t₀.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = 𝟙 _
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom t₀.toRingHom = 𝟙 _ := by
      ext a
      simpa using t₀.commutes a
    rw [h, Spec.map_id])

private def kernelPoint (t₀ : R →ₐ[k] k) : kernel A ⟶ affineParameter k R ⊗ kernel A :=
  lift (toUnit _ ≫ parameterPoint t₀) (𝟙 _)

/-- The inclusion A → A_T of the k-valued fibre. -/
def specialFiber (t₀ : R →ₐ[k] k) : A.X ⟶ A.X ⊗ affineParameter k R :=
  lift (𝟙 _) (toUnit _ ≫ parameterPoint t₀)

/-- The corresponding map of whole overlaps, retaining the same kernel. -/
def overlapSpecialization (t₀ : R →ₐ[k] k) :
    A.X ⊗ kernel A ⟶ overlap A (affineParameter k R) :=
  𝟙 A.X ⊗ₘ kernelPoint A t₀

abbrev specialFirst : A.X ⊗ kernel A ⟶ A.X := fst _ _
abbrev specialSecond : A.X ⊗ kernel A ⟶ A.X :=
  specialFirst A * (snd _ _ ≫ kernelIncl A)

theorem special_overlap_condition :
    specialFirst A ≫ doubling A = specialSecond A ≫ doubling A := by
  rw [MonObj.mul_comp, Category.assoc, kernelIncl_doubling, MonObj.comp_one, mul_one]

theorem specialFiber_naturality (t₀ : R →ₐ[k] k) (g : A.X ⟶ A.X) :
    specialFiber A t₀ ≫ (g ⊗ₘ 𝟙 (affineParameter k R)) = g ≫ specialFiber A t₀ := by
  have h : g ≫ toUnit A.X ≫ parameterPoint t₀ = toUnit A.X ≫ parameterPoint t₀ := by
    rw [← Category.assoc, toUnit_unique (g ≫ toUnit A.X) (toUnit A.X)]
  simp [specialFiber, h]

theorem specialFiber_commutes (t₀ : R →ₐ[k] k) :
    specialFiber A t₀ ≫ cover A (affineParameter k R) = doubling A ≫ specialFiber A t₀ :=
  specialFiber_naturality A t₀ (doubling A)

private theorem special_parameter (t₀ : R →ₐ[k] k) :
    snd A.X (kernel A) ≫ (toUnit (kernel A) ≫ parameterPoint t₀) =
      toUnit (A.X ⊗ kernel A) ≫ parameterPoint t₀ := by
  rw [← Category.assoc, toUnit_unique (snd A.X (kernel A) ≫ toUnit (kernel A)) (toUnit _)]

theorem overlapSpecialization_first (t₀ : R →ₐ[k] k) :
    overlapSpecialization A t₀ ≫ firstProjection A (affineParameter k R) =
      specialFirst A ≫ specialFiber A t₀ := by
  have h : specialFirst A ≫ (toUnit A.X ≫ parameterPoint t₀) =
      toUnit (A.X ⊗ kernel A) ≫ parameterPoint t₀ := by
    rw [← Category.assoc, toUnit_unique (specialFirst A ≫ toUnit A.X) (toUnit _)]
  change (𝟙 A.X ⊗ₘ kernelPoint A t₀) ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) =
    specialFirst A ≫ lift (𝟙 _) (toUnit _ ≫ parameterPoint t₀)
  simp only [comp_lift, tensorHom_fst, Category.comp_id, tensorHom_snd_assoc, kernelPoint,
    lift_fst, h, special_parameter]

theorem overlapSpecialization_second (t₀ : R →ₐ[k] k) :
    overlapSpecialization A t₀ ≫ secondProjection A (affineParameter k R) =
      specialSecond A ≫ specialFiber A t₀ := by
  have h : specialSecond A ≫ (toUnit A.X ≫ parameterPoint t₀) =
      toUnit (A.X ⊗ kernel A) ≫ parameterPoint t₀ := by
    rw [← Category.assoc, toUnit_unique (specialSecond A ≫ toUnit A.X) (toUnit _)]
  change (𝟙 A.X ⊗ₘ kernelPoint A t₀) ≫
      lift (fst _ _ * ((snd _ _ ≫ snd _ _) ≫ kernelIncl A)) (snd _ _ ≫ fst _ _) =
    specialSecond A ≫ lift (𝟙 _) (toUnit _ ≫ parameterPoint t₀)
  simp only [comp_lift, Category.assoc, MonObj.comp_mul, tensorHom_fst, Category.comp_id,
    tensorHom_snd_assoc, kernelPoint, lift_fst, lift_snd_assoc, Category.id_comp,
    h, special_parameter]

private theorem kernelPoint_coordinates (t₀ : R →ₐ[k] k) :
    (kernelPoint A t₀).left ≫ (kernelProductIso A R).hom =
      (kernel A).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (specialize
        (C := kernelRing A) t₀).toRingHom) := by
  let e := pullbackSpecIso k R (kernelRing A)
  apply (cancel_mono e.inv).1
  apply pullback.hom_ext
  · have h : CommRingCat.ofHom (algebraMap R (R ⊗[k] kernelRing A)) ≫
        CommRingCat.ofHom (specialize t₀).toRingHom =
      CommRingCat.ofHom t₀.toRingHom ≫ CommRingCat.ofHom (algebraMap k (kernelRing A)) := by
        ext r
        change specialize t₀ (algebraMap R (R ⊗[k] kernelRing A) r) =
          algebraMap k (kernelRing A) (t₀ r)
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
          specialize_tmul, Algebra.smul_def, mul_one]
    simp only [Category.assoc, e, pullbackSpecIso_inv_fst', kernelProductIso_fst]
    rw [← Over.comp_left, kernelPoint, lift_fst,
      Over.comp_left, ← Spec.map_comp, h, Spec.map_comp, ← Category.assoc]
    exact congrArg (fun g => g ≫ (parameterPoint t₀).left)
      (Over.w (kernelAffineIso A).hom).symm
  · have h : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : kernelRing A →ₐ[k] R ⊗[k] kernelRing A).toRingHom ≫
        CommRingCat.ofHom (specialize t₀).toRingHom = 𝟙 _ := by
      ext x
      change specialize t₀ (1 ⊗ₜ[k] x) = x
      simp
    simp only [Category.assoc, e, pullbackSpecIso_inv_snd, kernelProductIso_snd]
    rw [← Category.assoc (kernelPoint A t₀).left, ← Over.comp_left, kernelPoint, lift_snd,
      Over.id_left, Category.id_comp, ← Spec.map_comp, h, Spec.map_id, Category.comp_id]

/-- The ring square is the one obtained by pulling the overlap functions back
along the chosen k-valued fibre. -/
theorem overlapFunctions_specialize (t₀ : R →ₐ[k] k) (x : R ⊗[k] kernelRing A) :
    (overlapSpecialization A t₀).left.appTop (overlapFunctions A R x) =
      (snd A.X (kernel A)).left.appTop (specialize t₀ x) := by
  have hscheme : (overlapSpecialization A t₀).left ≫ coordinateScheme A R =
      (snd A.X (kernel A)).left ≫ (kernel A).left.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (specialize t₀).toRingHom) := by
    rw [← Category.assoc, ← Over.comp_left, overlapSpecialization, tensorHom_snd,
      Over.comp_left, Category.assoc, kernelPoint_coordinates]
  have hcancel : (Scheme.ΓSpecIso (.of (kernelRing A))).inv ≫
      (kernel A).left.isoSpec.hom.appTop = 𝟙 _ := by
    change _ ≫ (kernel A).left.toSpecΓ.appTop = _
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  change (((Scheme.ΓSpecIso _).inv ≫ (coordinateScheme A R).appTop) ≫
    (overlapSpecialization A t₀).left.appTop) x = _
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, hscheme, Scheme.Hom.comp_appTop,
    Scheme.Hom.comp_appTop]
  have hΓ := (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (specialize (C := kernelRing A) t₀).toRingHom)).symm
  rw [← Category.assoc, ← Category.assoc, hΓ,
    Category.assoc (CommRingCat.ofHom (specialize (C := kernelRing A) t₀).toRingHom),
    hcancel, Category.comp_id] <;> rfl

end ZInQ.PazukiGlobalDescent

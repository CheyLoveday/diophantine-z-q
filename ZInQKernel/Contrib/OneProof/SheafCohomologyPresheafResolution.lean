module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-! Sections of a resolution compute Mathlib's sheaf cohomology presheaf.

Let `F` be an abelian sheaf on a site `(C, J)` and `F[0] ⟶ L` a quasi-isomorphism to a
K-injective complex of abelian sheaves (for example an injective resolution). For `T : C`,
morphisms out of the free abelian sheaf on `yoneda.obj T` are sections over `T`, and
`Ext X F n` is the degree `n` cohomology of the complex of morphisms from `X[0]` to `L`.
Combining both, `H^n(Γ(T, L^•)) ≅ (F.cohomologyPresheaf n).obj (op T)`, naturally in `T`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex HomComplex Abelian Localization

namespace ZInQ.Manuscript.RC.KatoSupport

universe w v u

section Ext

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {X Y : A} (L : CochainComplex A ℤ) [L.IsKInjective]
  (ι : (singleFunctor A 0).obj Y ⟶ L) [QuasiIso ι] (n : ℕ)

omit [L.IsKInjective] in
include ι in
lemma hasSmallLocalizedShiftedHom_single_of_quasiIso (Z : A) :
    HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso A (.up ℤ)) ℤ
      ((singleFunctor A 0).obj Z) L :=
  (hasSmallLocalizedShiftedHom_iff_target _ ℤ _ ι
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).1 inferInstance

omit [L.IsKInjective] in
include ι in
lemma hasSmallLocalizedShiftedHom_to_single_of_quasiIso :
    HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso A (.up ℤ)) ℤ
      L ((singleFunctor A 0).obj Y) :=
  (hasSmallLocalizedShiftedHom_iff_source _ ℤ ι
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance) _).1 inferInstance

omit [L.IsKInjective] in
include ι in
lemma hasSmallLocalizedShiftedHom_self_of_quasiIso :
    HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso A (.up ℤ)) ℤ L L :=
  (hasSmallLocalizedShiftedHom_iff_source _ ℤ ι
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance) _).1
    (hasSmallLocalizedShiftedHom_single_of_quasiIso L ι Y)

/-- `Ext X Y n` is the group of degree `n` cohomology classes from `X[0]` to a
K-injective complex `L` receiving a quasi-isomorphism `Y[0] ⟶ L`. -/
def extEquivCohomologyClassOfQuasiIso :
    Ext X Y n ≃ CohomologyClass ((singleFunctor A 0).obj X) L n :=
  haveI := hasSmallLocalizedShiftedHom_single_of_quasiIso L ι X
  haveI := hasSmallLocalizedShiftedHom_single_of_quasiIso L ι Y
  haveI := hasSmallLocalizedShiftedHom_to_single_of_quasiIso L ι
  haveI := hasSmallLocalizedShiftedHom_self_of_quasiIso L ι
  (SmallShiftedHom.postcompEquiv.{w} ι
      (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).trans
    CohomologyClass.equivOfIsKInjective.{w}.symm

lemma extEquivCohomologyClassOfQuasiIso_symm_mk_hom [HasDerivedCategory A]
    (x : Cocycle ((singleFunctor A 0).obj X) L n) :
    ((extEquivCohomologyClassOfQuasiIso L ι n).symm (.mk x)).hom =
      (ShiftedHom.mk₀ _ rfl ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X)).comp
        ((ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q).comp
        (.mk₀ _ rfl (inv (DerivedCategory.Q.map ι) ≫
          (DerivedCategory.singleFunctorIsoCompQ A 0).inv.app Y)) (zero_add _)) (add_zero _) := by
  have := hasSmallLocalizedShiftedHom_single_of_quasiIso L ι X
  have := hasSmallLocalizedShiftedHom_single_of_quasiIso L ι Y
  have := hasSmallLocalizedShiftedHom_to_single_of_quasiIso L ι
  have := hasSmallLocalizedShiftedHom_self_of_quasiIso L ι
  change SmallShiftedHom.equiv _ _ ((CohomologyClass.mk x).toSmallShiftedHom.comp _ _) = _
  simp only [SmallShiftedHom.equiv_comp, CohomologyClass.equiv_toSmallShiftedHom_mk,
    SmallShiftedHom.equiv_mk₀Inv, isoOfHom, asIso_inv,
    DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, NatTrans.id_app, Iso.refl_inv,
    ShiftedHom.mk₀_id_comp]
  congr
  cat_disch

lemma extEquivCohomologyClassOfQuasiIso_symm_add
    (x y : CohomologyClass ((singleFunctor A 0).obj X) L n) :
    (extEquivCohomologyClassOfQuasiIso L ι n).symm (x + y) =
      (extEquivCohomologyClassOfQuasiIso L ι n).symm x +
        (extEquivCohomologyClassOfQuasiIso L ι n).symm y := by
  have := HasDerivedCategory.standard A
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  ext
  simp [← CohomologyClass.mk_add, extEquivCohomologyClassOfQuasiIso_symm_mk_hom, ShiftedHom.map]

/-- The additive version of `extEquivCohomologyClassOfQuasiIso`. -/
def extAddEquivCohomologyClassOfQuasiIso :
    Ext X Y n ≃+ CohomologyClass ((singleFunctor A 0).obj X) L n :=
  AddEquiv.symm
    { toEquiv := (extEquivCohomologyClassOfQuasiIso (X := X) L ι n).symm
      map_add' := extEquivCohomologyClassOfQuasiIso_symm_add L ι n }

/-- Naturality in the first variable: precomposing with `g : X' ⟶ X` corresponds
to precomposing cocycles. -/
lemma mk₀_comp_extEquivCohomologyClassOfQuasiIso_symm {X' : A} (g : X' ⟶ X)
    (f : X ⟶ L.X n) (m : ℤ) (hm : (n : ℤ) + 1 = m) (hf : f ≫ L.d n m = 0) :
    (Ext.mk₀ g).comp ((extEquivCohomologyClassOfQuasiIso L ι n).symm
        (.mk (Cocycle.fromSingleMk f (zero_add _) m hm hf))) (zero_add _) =
      (extEquivCohomologyClassOfQuasiIso L ι n).symm
        (.mk (Cocycle.fromSingleMk (g ≫ f) (zero_add _) m hm (by simp [hf]))) := by
  have := HasDerivedCategory.standard A
  ext
  simp only [Ext.comp_hom, Int.cast_ofNat_Int, Ext.mk₀_hom,
    extEquivCohomologyClassOfQuasiIso_symm_mk_hom]
  rw [Cocycle.fromSingleMk_precomp g _ (zero_add _) _ hm hf,
    Cocycle.equivHomShift_symm_precomp, ← ShiftedHom.mk₀_comp 0 rfl,
    ShiftedHom.map_comp,
    ShiftedHom.comp_assoc _ _ _ (add_zero _) (zero_add _) (by simp),
    ← ShiftedHom.comp_assoc _ _ _ (add_zero _) (add_zero (n : ℤ)) (by simp)]
  simp

end Ext

section Free

variable {C : Type u} [Category.{v} C]

/-- Morphisms out of the free abelian presheaf on `yoneda.obj T` are sections at `T`. -/
def freeYonedaPresheafHomEquiv (T : C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    (yoneda.obj T ⋙ AddCommGrpCat.free ⟶ P) ≃ P.obj (op T) :=
  ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans yonedaEquiv

lemma freeYonedaPresheafHomEquiv_apply (T : C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (φ : yoneda.obj T ⋙ AddCommGrpCat.free ⟶ P) :
    freeYonedaPresheafHomEquiv T P φ = φ.app (op T) (FreeAbelianGroup.of (𝟙 T)) := by
  rfl

/-- The additive version of `freeYonedaPresheafHomEquiv`. -/
def freeYonedaPresheafHomAddEquiv (T : C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    (yoneda.obj T ⋙ AddCommGrpCat.free ⟶ P) ≃+ P.obj (op T) where
  toEquiv := freeYonedaPresheafHomEquiv T P
  map_add' φ ψ := by
    simp only [Equiv.toFun_as_coe, freeYonedaPresheafHomEquiv_apply, NatTrans.app_add,
      AddCommGrpCat.hom_add]
    rfl

lemma freeYonedaPresheafHomAddEquiv_apply (T : C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (φ : yoneda.obj T ⋙ AddCommGrpCat.free ⟶ P) :
    freeYonedaPresheafHomAddEquiv T P φ = φ.app (op T) (FreeAbelianGroup.of (𝟙 T)) := rfl

lemma freeYonedaPresheafHomAddEquiv_comp (T : C) {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (φ : yoneda.obj T ⋙ AddCommGrpCat.free ⟶ P) (ψ : P ⟶ Q) :
    freeYonedaPresheafHomAddEquiv T Q (φ ≫ ψ) =
      ψ.app (op T) (freeYonedaPresheafHomAddEquiv T P φ) :=
  rfl

lemma freeYonedaPresheafHomAddEquiv_precomp {T' T : C} (f : T' ⟶ T)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (φ : yoneda.obj T ⋙ AddCommGrpCat.free ⟶ P) :
    freeYonedaPresheafHomAddEquiv T' P
        (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free ≫ φ) =
      P.map f.op (freeYonedaPresheafHomAddEquiv T P φ) := by
  let x : (yoneda.obj T ⋙ AddCommGrpCat.free).obj (op T') := FreeAbelianGroup.of f
  have h₁ : (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free ≫ φ).app (op T')
      (FreeAbelianGroup.of (𝟙 T')) = φ.app (op T') x := by
    change φ.app (op T') (FreeAbelianGroup.map _ (FreeAbelianGroup.of (𝟙 T'))) = _
    simp [x, FreeAbelianGroup.map_of_apply]
  have h₂ : P.map f.op (φ.app (op T) (FreeAbelianGroup.of (𝟙 T))) = φ.app (op T') x := by
    change (φ.app (op T) ≫ P.map f.op) (FreeAbelianGroup.of (𝟙 T)) = _
    rw [← φ.naturality]
    change φ.app (op T') (FreeAbelianGroup.map _ (FreeAbelianGroup.of (𝟙 T))) = _
    simp [x, FreeAbelianGroup.map_of_apply]
  rw [freeYonedaPresheafHomAddEquiv_apply, freeYonedaPresheafHomAddEquiv_apply, h₁, h₂]

end Free

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

/-- The free abelian sheaf generated by `yoneda.obj T`. -/
abbrev freeYonedaSheaf (T : C) : Sheaf J AddCommGrpCat.{v} :=
  (presheafToSheaf J AddCommGrpCat.{v}).obj (yoneda.obj T ⋙ AddCommGrpCat.free)

/-- Morphisms out of the free abelian sheaf on `yoneda.obj T` are sections at `T`. -/
def freeYonedaSheafHomAddEquiv (T : C) (Y : Sheaf J AddCommGrpCat.{v}) :
    (freeYonedaSheaf (J := J) T ⟶ Y) ≃+ Y.obj.obj (op T) :=
  ((sheafificationAdjunction J AddCommGrpCat.{v}).homAddEquiv _ Y).trans
    (freeYonedaPresheafHomAddEquiv T Y.obj)

lemma freeYonedaSheafHomAddEquiv_comp (T : C) {Y Z : Sheaf J AddCommGrpCat.{v}}
    (φ : freeYonedaSheaf (J := J) T ⟶ Y) (ψ : Y ⟶ Z) :
    freeYonedaSheafHomAddEquiv T Z (φ ≫ ψ) =
      ψ.hom.app (op T) (freeYonedaSheafHomAddEquiv T Y φ) := by
  simp only [freeYonedaSheafHomAddEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_naturality_right]
  rfl

lemma freeYonedaSheafHomAddEquiv_precomp {T' T : C} (f : T' ⟶ T) (Y : Sheaf J AddCommGrpCat.{v})
    (φ : freeYonedaSheaf (J := J) T ⟶ Y) :
    freeYonedaSheafHomAddEquiv T' Y
        ((presheafToSheaf J AddCommGrpCat.{v}).map
          (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free) ≫ φ) =
      Y.obj.map f.op (freeYonedaSheafHomAddEquiv T Y φ) := by
  simp only [freeYonedaSheafHomAddEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_naturality_left]
  exact freeYonedaPresheafHomAddEquiv_precomp f Y.obj _

/-- An abelian sheaf `R` whose morphisms to any abelian sheaf `Y` are, additively and
naturally in `Y`, the sections of `Y` over `T`. -/
structure SectionsCorepresentation (R : Sheaf J AddCommGrpCat.{v}) (T : C) where
  /-- The identification of `R ⟶ Y` with `Y(T)`. -/
  equiv (Y : Sheaf J AddCommGrpCat.{v}) : (R ⟶ Y) ≃+ Y.obj.obj (op T)
  equiv_comp {Y Z : Sheaf J AddCommGrpCat.{v}} (φ : R ⟶ Y) (ψ : Y ⟶ Z) :
    equiv Z (φ ≫ ψ) = ψ.hom.app (op T) (equiv Y φ)

/-- The free abelian sheaf on `yoneda.obj T` corepresents sections over `T`. -/
def freeYonedaCorepresentation (T : C) :
    SectionsCorepresentation (freeYonedaSheaf (J := J) T) T where
  equiv := freeYonedaSheafHomAddEquiv T
  equiv_comp := freeYonedaSheafHomAddEquiv_comp T

lemma freeYonedaCorepresentation_equiv (T : C) (Y : Sheaf J AddCommGrpCat.{v}) :
    (freeYonedaCorepresentation (J := J) T).equiv Y = freeYonedaSheafHomAddEquiv T Y := rfl

end Site

section Comparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- The complex of abelian presheaves underlying a complex of abelian sheaves. -/
abbrev sheafPresheafComplex (L : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ) :
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℤ :=
  ((sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex _).obj L

/-- The complex of abelian groups `Γ(T, L^•)`. -/
abbrev sheafSectionsComplex (L : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ) (T : C) :
    CochainComplex AddCommGrpCat.{v} ℤ :=
  ((sheafToPresheaf J AddCommGrpCat.{v} ⋙ (evaluation _ _).obj (op T)).mapHomologicalComplex
    _).obj L

variable (F : Sheaf J AddCommGrpCat.{v}) (L : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ)
  [L.IsKInjective] (ι : (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj F ⟶ L) [QuasiIso ι]

/-- The cocycle from `R[0]` to `L` attached to a section of `L^n` over `T` killed by
the differential, for `R` corepresenting sections over `T`. -/
def sectionsCocycle {R : Sheaf J AddCommGrpCat.{v}} {T : C} (c : SectionsCorepresentation R T)
    (n : ℕ) (r : ℤ) (hr : (n : ℤ) + 1 = r)
    (x : AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom) :
    Cocycle ((singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj R) L n :=
  Cocycle.fromSingleMk ((c.equiv (L.X n)).symm x.1) (zero_add _) r hr (by
    apply (c.equiv (L.X r)).injective
    rw [c.equiv_comp, AddEquiv.apply_symm_apply, map_zero]
    exact x.2)

/-- The Ext class attached to a section of `L^n` over `T` killed by the differential. -/
def sectionsCycleToExt {R : Sheaf J AddCommGrpCat.{v}} {T : C}
    (c : SectionsCorepresentation R T) (n : ℕ) (r : ℤ) (hr : (n : ℤ) + 1 = r) :
    AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom →+ Ext R F n :=
  AddMonoidHom.mk' (fun x => (extEquivCohomologyClassOfQuasiIso L ι n).symm
    (.mk (sectionsCocycle L c n r hr x))) (by
      intro x y
      rw [← extEquivCohomologyClassOfQuasiIso_symm_add, ← CohomologyClass.mk_add]
      congr 2
      ext : 1
      simp [sectionsCocycle])

lemma sectionsCycleToExt_apply {R : Sheaf J AddCommGrpCat.{v}} {T : C}
    (c : SectionsCorepresentation R T) (n : ℕ) (r : ℤ) (hr : (n : ℤ) + 1 = r)
    (x : AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom) :
    sectionsCycleToExt F L ι c n r hr x =
      (extEquivCohomologyClassOfQuasiIso L ι n).symm (.mk (sectionsCocycle L c n r hr x)) := rfl

lemma sectionsCycleToExt_eq_zero_iff {R : Sheaf J AddCommGrpCat.{v}} {T : C}
    (c : SectionsCorepresentation R T) (n : ℕ) (r : ℤ) (hr : (n : ℤ) + 1 = r)
    (x : AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom) (p : ℤ) (hp : p + 1 = n) :
    sectionsCycleToExt F L ι c n r hr x = 0 ↔
      ∃ y : (L.X p).obj.obj (op T), (L.d p n).hom.app (op T) y = x.1 := by
  have h0 : (extEquivCohomologyClassOfQuasiIso (X := R) L ι n).symm 0 =
      0 :=
    (extAddEquivCohomologyClassOfQuasiIso (X := R) L ι n).symm.map_zero
  rw [sectionsCycleToExt_apply, ← h0,
    (extEquivCohomologyClassOfQuasiIso L ι n).symm.injective.eq_iff,
    CohomologyClass.mk_eq_zero_iff, sectionsCocycle,
    Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ p hp]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨c.equiv (L.X p) g, ?_⟩
    rw [← c.equiv_comp, hg, AddEquiv.apply_symm_apply]
  · rintro ⟨y, hy⟩
    refine ⟨(c.equiv (L.X p)).symm y, ?_⟩
    apply (c.equiv (L.X n)).injective
    rw [c.equiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hy]

lemma sectionsCycleToExt_surjective {R : Sheaf J AddCommGrpCat.{v}} {T : C}
    (c : SectionsCorepresentation R T) (n : ℕ) (r : ℤ) (hr : (n : ℤ) + 1 = r) :
    Function.Surjective (sectionsCycleToExt F L ι c n r hr) := by
  intro α
  obtain ⟨c, rfl⟩ := (extEquivCohomologyClassOfQuasiIso L ι n).symm.surjective α
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨φ, hφ, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add _) r hr
  refine ⟨⟨c.equiv (L.X n) φ, ?_⟩, ?_⟩
  · rw [AddMonoidHom.mem_ker]
    change ((L.d n r).hom.app (op T)) _ = 0
    rw [← c.equiv_comp, hφ, map_zero]
  · rw [sectionsCycleToExt_apply]
    congr 2
    ext : 1
    simp [sectionsCocycle]

/-- The differential into degree `n` of `Γ(T, L^•)`, landing in the cycles. -/
def sectionsToCycles (T : C) (p : ℤ) (n : ℕ) (r : ℤ) :
    (L.X p).obj.obj (op T) →+ AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom :=
  ((L.d p n).hom.app (op T)).hom.codRestrict _ (fun y =>
    AddMonoidHom.mem_ker.2 (((sheafSectionsComplex L T).sc' p n r).ab_zero_apply y))

lemma sectionsToCycles_comp_cycleToExt {R : Sheaf J AddCommGrpCat.{v}} {T : C}
    (c : SectionsCorepresentation R T) (n : ℕ) (p r : ℤ) (hp : p + 1 = n)
    (hr : (n : ℤ) + 1 = r) :
    AddCommGrpCat.ofHom (sectionsToCycles L T p n r) ≫
      AddCommGrpCat.ofHom (sectionsCycleToExt F L ι c n r hr) = 0 := by
  ext y
  exact (sectionsCycleToExt_eq_zero_iff F L ι c n r hr _ p hp).2 ⟨y, rfl⟩

lemma sectionsToCycles_exact {R : Sheaf J AddCommGrpCat.{v}} {T : C}
    (c : SectionsCorepresentation R T) (n : ℕ) (p r : ℤ) (hp : p + 1 = n)
    (hr : (n : ℤ) + 1 = r) :
    (ShortComplex.mk (AddCommGrpCat.ofHom (sectionsToCycles L T p n r))
      (AddCommGrpCat.ofHom (sectionsCycleToExt F L ι c n r hr))
      (sectionsToCycles_comp_cycleToExt F L ι c n p r hp hr)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := (sectionsCycleToExt_eq_zero_iff F L ι c n r hr x p hp).1 hx
  exact ⟨y, Subtype.ext hy⟩

/-- A left homology datum for `Γ(T, L^•)` in degree `n` whose homology group is
`Ext R F n`. -/
def sectionsLeftHomologyData {R : Sheaf J AddCommGrpCat.{v}} {T : C}
    (c : SectionsCorepresentation R T) (n : ℕ) (p r : ℤ) (hp : p + 1 = n)
    (hr : (n : ℤ) + 1 = r) :
    ((sheafSectionsComplex L T).sc' p n r).LeftHomologyData where
  K := ↧(AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom)
  H := ↧(Ext R F n)
  i := AddCommGrpCat.ofHom (AddMonoidHom.ker _).subtype
  π := AddCommGrpCat.ofHom (sectionsCycleToExt F L ι c n r hr)
  wi := by
    ext ⟨_, hx⟩
    exact hx
  hi := AddCommGrpCat.kernelIsLimit _
  wπ := sectionsToCycles_comp_cycleToExt F L ι c n p r hp hr
  hπ := by
    have : Epi (AddCommGrpCat.ofHom (sectionsCycleToExt F L ι c n r hr)) :=
      (AddCommGrpCat.epi_iff_surjective _).2 (sectionsCycleToExt_surjective F L ι c n r hr)
    exact (sectionsToCycles_exact F L ι c n p r hp hr).gIsCokernel

/-- The identification `H^n(Γ(T, L^•)) ≅ (F.cohomologyPresheaf n).obj (op T)` of the
homology of the complex of sections over `T` with Mathlib's sheaf cohomology presheaf. -/
def sheafSectionsHomologyIso (T : C) (n : ℕ) :
    (sheafSectionsComplex L T).homology n ≅ (F.cohomologyPresheaf n).obj (op T) :=
  (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T) n _ _ (by simp)
    (by simp)).homologyIso

/-- Restriction of cycles along `g : T' ⟶ T`. -/
def sectionsCyclesRestrict {T' T : C} (g : T' ⟶ T) (n : ℕ) (r : ℤ) :
    AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom →+
      AddMonoidHom.ker ((L.d n r).hom.app (op T')).hom :=
  (((L.X n).obj.map g.op).hom.comp (AddMonoidHom.ker _).subtype).codRestrict _ (fun x => by
    rw [AddMonoidHom.mem_ker]
    have hx := AddMonoidHom.mem_ker.1 x.2
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
    rw [← ConcreteCategory.comp_apply, (L.d n r).hom.naturality, ConcreteCategory.comp_apply]
    change ((L.X r).obj.map g.op).hom (((L.d n r).hom.app (op T)).hom x.1) = 0
    rw [hx, map_zero])

/-- Restriction of cycles, as a map between the cycles of the left homology data. -/
def sectionsCyclesRestrictHom {T' T : C} (g : T' ⟶ T) (n : ℕ) (p r : ℤ) (hp : p + 1 = n)
    (hr : (n : ℤ) + 1 = r) :
    (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T) n p r hp hr).K ⟶
      (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T') n p r hp hr).K :=
  AddCommGrpCat.ofHom (sectionsCyclesRestrict L g n r)

lemma sectionsCyclesRestrict_commi {T' T : C} (g : T' ⟶ T) (n : ℕ) (p r : ℤ) (hp : p + 1 = n)
    (hr : (n : ℤ) + 1 = r) :
    sectionsCyclesRestrictHom F L ι g n p r hp hr ≫
        (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T') n p r hp hr).i =
      (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T) n p r hp hr).i ≫
        (((sheafPresheafComplex L).sc' p n r).mapNatTrans
          ((evaluation Cᵒᵖ AddCommGrpCat.{v}).map g.op)).τ₂ := by
  ext x
  rfl

lemma sectionsCycleToExt_restrict {T' T : C} (g : T' ⟶ T) (n : ℕ) (r : ℤ)
    (hr : (n : ℤ) + 1 = r) (x : AddMonoidHom.ker ((L.d n r).hom.app (op T)).hom) :
    (Ext.mk₀ ((presheafToSheaf J AddCommGrpCat.{v}).map
        (Functor.whiskerRight (yoneda.map g) AddCommGrpCat.free))).comp
        (sectionsCycleToExt F L ι (freeYonedaCorepresentation T) n r hr x) (zero_add _) =
      sectionsCycleToExt F L ι (freeYonedaCorepresentation T') n r hr
        (sectionsCyclesRestrict L g n r x) := by
  rw [sectionsCycleToExt_apply, sectionsCycleToExt_apply, sectionsCocycle, sectionsCocycle,
    mk₀_comp_extEquivCohomologyClassOfQuasiIso_symm]
  congr 3
  simp only [freeYonedaCorepresentation_equiv]
  apply (freeYonedaSheafHomAddEquiv T' (L.X n)).injective
  rw [freeYonedaSheafHomAddEquiv_precomp, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]
  rfl

/-- Restriction along `g : T' ⟶ T` is computed on the left homology data by
precomposition of Ext classes. -/
def sectionsLeftHomologyMapData {T' T : C} (g : T' ⟶ T) (n : ℕ) (p r : ℤ) (hp : p + 1 = n)
    (hr : (n : ℤ) + 1 = r) :
    ShortComplex.LeftHomologyMapData
      (((sheafPresheafComplex L).sc' p n r).mapNatTrans
        ((evaluation Cᵒᵖ AddCommGrpCat.{v}).map g.op))
      (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T) n p r hp hr)
      (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T') n p r hp hr) where
  φK := sectionsCyclesRestrictHom F L ι g n p r hp hr
  φH := (F.cohomologyPresheaf n).map g.op
  commi := sectionsCyclesRestrict_commi F L ι g n p r hp hr
  commf' := by
    rw [← cancel_mono
      (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation T') n p r hp hr).i]
    have h := sectionsCyclesRestrict_commi F L ι g n p r hp hr
    simp only [Category.assoc]
    rw [h]
    simp only [ShortComplex.LeftHomologyData.f'_i_assoc, ShortComplex.LeftHomologyData.f'_i,
      ShortComplex.Hom.comm₁₂]
  commπ := by
    ext x
    exact sectionsCycleToExt_restrict F L ι g n r hr x

/-- The objectwise identification, phrased with the evaluation of the homology short
complex at `U : Cᵒᵖ`. -/
def presheafHomologyEvalIso (U : Cᵒᵖ) (n : ℕ) :
    (((sheafPresheafComplex L).sc n).map ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj U)).homology ≅
      (F.cohomologyPresheaf n).obj U :=
  (sectionsLeftHomologyData F L ι (freeYonedaCorepresentation U.unop) n _ _ (by simp)
    (by simp)).homologyIso

/-- **M1.** For a K-injective complex `L` of abelian sheaves with a quasi-isomorphism
`F[0] ⟶ L` (for example an injective resolution), the degree `n` homology presheaf
`T ↦ H^n(Γ(T, L^•))` is isomorphic to Mathlib's `F.cohomologyPresheaf n`, naturally in `T`. -/
def sheafHomologyPresheafIsoCohomologyPresheaf (n : ℕ) :
    (sheafPresheafComplex L).homology n ≅ F.cohomologyPresheaf n :=
  NatIso.ofComponents
    (fun U => (((sheafPresheafComplex L).sc n).mapHomologyIso
      ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj U)).symm ≪≫
        presheafHomologyEvalIso F L ι U n)
    (by
      intro U V g
      have e : ((sheafPresheafComplex L).homology n).map g =
          (((sheafPresheafComplex L).sc n).mapHomologyIso
              ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj U)).inv ≫
            ShortComplex.homologyMap (((sheafPresheafComplex L).sc n).mapNatTrans
              ((evaluation Cᵒᵖ AddCommGrpCat.{v}).map g)) ≫
            (((sheafPresheafComplex L).sc n).mapHomologyIso
              ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj V)).hom :=
        NatTrans.app_homology ((evaluation Cᵒᵖ AddCommGrpCat.{v}).map g)
          ((sheafPresheafComplex L).sc n)
      have h : ShortComplex.homologyMap (((sheafPresheafComplex L).sc n).mapNatTrans
            ((evaluation Cᵒᵖ AddCommGrpCat.{v}).map g)) =
          (presheafHomologyEvalIso F L ι U n).hom ≫ (F.cohomologyPresheaf n).map g ≫
            (presheafHomologyEvalIso F L ι V n).inv :=
        (sectionsLeftHomologyMapData F L ι g.unop n _ _ (by simp) (by simp)).homologyMap_eq
      rw [e, h]
      show ((((sheafPresheafComplex L).sc n).mapHomologyIso
            ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj U)).inv ≫
          ((presheafHomologyEvalIso F L ι U n).hom ≫ (F.cohomologyPresheaf n).map g ≫
            (presheafHomologyEvalIso F L ι V n).inv) ≫
          (((sheafPresheafComplex L).sc n).mapHomologyIso
            ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj V)).hom) ≫
          ((((sheafPresheafComplex L).sc n).mapHomologyIso
            ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj V)).inv ≫
          (presheafHomologyEvalIso F L ι V n).hom) =
        ((((sheafPresheafComplex L).sc n).mapHomologyIso
            ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj U)).inv ≫
          (presheafHomologyEvalIso F L ι U n).hom) ≫ (F.cohomologyPresheaf n).map g
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id])

/-- **M1** for a Mathlib injective resolution `R` of `F`: the homology presheaf of `R`
is `F.cohomologyPresheaf n`. -/
def injectiveResolutionHomologyPresheafIso (R : InjectiveResolution F) (n : ℕ) :
    (sheafPresheafComplex R.cochainComplex).homology n ≅ F.cohomologyPresheaf n :=
  sheafHomologyPresheafIsoCohomologyPresheaf F R.cochainComplex R.ι' n

end Comparison

end ZInQ.Manuscript.RC.KatoSupport

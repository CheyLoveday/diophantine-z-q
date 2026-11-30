module

public import ZInQKernel.Contrib.OneProof.KatoEtaleExcision

/-! The degree-two kernel statement against a finite family of local inflation
cones. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.Pretriangulated DerivedCategory CochainComplex.mappingCone

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section General

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- Exactness at `H²` from a square on second arrows whose comparison of third
objects is an iso and whose comparison map `ψ` is an iso on `H²`. -/
theorem H2_exact_of_square_general {G : Triangle (DerivedCategory C)} (hG : G ∈ distTriang _)
    {P R : DerivedCategory C} (φ₂ : G.obj₂ ⟶ P) (φ₃ : G.obj₃ ⟶ R) [IsIso φ₃] (ψ : P ⟶ R)
    [IsIso ((homologyFunctor C 2).map ψ)] (hc : G.mor₂ ≫ φ₃ = φ₂ ≫ ψ) :
    ∃ hzero : (homologyFunctor C 2).map G.mor₁ ≫ (homologyFunctor C 2).map φ₂ = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  let H := homologyFunctor C 2
  let e : H.obj G.obj₃ ≅ H.obj P := asIso (H.map φ₃) ≪≫ (asIso (H.map ψ)).symm
  have he : H.map G.mor₂ ≫ e.hom = H.map φ₂ := by
    change H.map G.mor₂ ≫ H.map φ₃ ≫ inv (H.map ψ) = H.map φ₂
    rw [← Category.assoc, ← H.map_comp, hc, H.map_comp, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hz : H.map G.mor₁ ≫ H.map φ₂ = 0 := by
    rw [← he, ← Category.assoc, ← H.map_comp, comp_distTriang_mor_zero₁₂ _ hG, H.map_zero,
      zero_comp]
  refine ⟨hz, ShortComplex.exact_of_iso ?_ (HomologySequence.exact₂ G hG 2)⟩
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_
  · simp
  · change 𝟙 _ ≫ H.map φ₂ = H.map G.mor₂ ≫ e.hom
    rw [Category.id_comp, he]

/-- An additive functor sends a biproduct map of morphisms inverted by it to an
isomorphism. -/
theorem isIso_map_biproduct_map {D : Type*} [Category D] [Preadditive D] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [HasFiniteBiproducts D] {E : Type*} [Category E] [Preadditive E]
    [HasFiniteBiproducts E] (F : D ⥤ E) [F.Additive] {X Y : ι → D} (f : ∀ v, X v ⟶ Y v)
    [∀ v, IsIso (F.map (f v))] : IsIso (F.map (biproduct.map f)) := by
  have : PreservesBiproduct X F := preservesBiproduct_of_additive _ _
  have : PreservesBiproduct Y F := preservesBiproduct_of_additive _ _
  have h' : F.map (biproduct.map f) ≫ (F.mapBiproduct Y).hom =
      (F.mapBiproduct X).hom ≫ biproduct.map (fun v => F.map (f v)) := by
    apply biproduct.hom_ext
    intro v
    simp only [Functor.mapBiproduct_hom, Category.assoc]
    erw [biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc]
    rw [← F.map_comp, ← F.map_comp, biproduct.map_π]
  have h : F.map (biproduct.map f) = (F.mapBiproduct X).hom ≫
      biproduct.map (fun v => F.map (f v)) ≫ (F.mapBiproduct Y).inv := by
    rw [← Category.assoc, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact (F.mapBiproduct X ≪≫ biproduct.mapIso (fun v => asIso (F.map (f v))) ≪≫
    (F.mapBiproduct Y).symm).isIso_hom

/-- The degree-two kernel statement against a finite family of local inflation
cones: if the third objects map isomorphically to the sum of the cones and the
second arrows commute, the image of `H²(G.mor₁)` is the kernel of `H²` of the
family of second comparisons. -/
theorem H2_exact_of_family_square {G : Triangle (DerivedCategory C)} (hG : G ∈ distTriang _)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A L : ι → CochainComplex C ℤ}
    (infl : ∀ v, A v ⟶ L v) (φ₂ : ∀ v, G.obj₂ ⟶ Q.obj (L v))
    (φ₃ : ∀ v, G.obj₃ ⟶ Q.obj (CochainComplex.mappingCone (infl v)))
    [IsIso (biproduct.lift φ₃)]
    (hc : ∀ v, G.mor₂ ≫ φ₃ v = φ₂ v ≫ Q.map (inr (infl v)))
    (h₂ : ∀ v, IsZero ((homologyFunctor C 2).obj (Q.obj (A v))))
    (h₃ : ∀ v, IsZero ((homologyFunctor C 3).obj (Q.obj (A v)))) :
    ∃ hzero : (homologyFunctor C 2).map G.mor₁ ≫ (homologyFunctor C 2).map (biproduct.lift φ₂) = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have : ∀ v, IsIso ((homologyFunctor C 2).map (Q.map (inr (infl v)))) :=
    fun v => isIso_H2_localInflationCone (infl v) (h₂ v) (h₃ v)
  have : IsIso ((homologyFunctor C 2).map (biproduct.map (fun v => Q.map (inr (infl v))))) :=
    isIso_map_biproduct_map _ _
  refine H2_exact_of_square_general hG (biproduct.lift φ₂) (biproduct.lift φ₃)
    (biproduct.map (fun v => Q.map (inr (infl v)))) ?_
  apply biproduct.hom_ext
  intro v
  simp [hc]

end General

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Assembly

variable {Y U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (F : EtaleAb U)
  {B : DerivedCategory.Plus (EtaleAb Y)}
  (g : (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) ⟶ B) (h : B ⟶ _)
  (hΔ : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
  {ι : Type u} [Fintype ι] [DecidableEq ι] {Z : ι → Scheme.{u}}
  (i : ∀ w, Z w ⟶ Y) (hc : ∀ w, IsClosed (Set.range (i w)))
  [∀ w, PreservesFiniteLimits (etaleDirectImage (i w) AddCommGrpCat.{u})]
  [∀ w, PreservesFiniteColimits (etaleDirectImage (i w) AddCommGrpCat.{u})]
  (G₀ : ∀ w, DerivedCategory.Plus (EtaleAb (Z w)))
  (σ : B ≅ ⨁ fun w => etaleExcisionSummand i G₀ w)
  {T TU : ι → Scheme.{u}} (t : ∀ v, T v ⟶ Y) (jT : ∀ v, TU v ⟶ T v)
  [∀ v, IsOpenImmersion (jT v)] (tU : ∀ v, TU v ⟶ U) (hsq : ∀ v, jT v ≫ t v = tU v ≫ j)
  (i'' : ∀ v, Z v ⟶ T v) (hsqZ : ∀ v, i'' v ≫ t v = 𝟙 (Z v) ≫ i v)
  (hdisjT : ∀ v w, w ≠ v → ∀ y : T v, t v y ∉ Set.range (i w))
  {BT : ∀ v, DerivedCategory.Plus (EtaleAb (T v))}
  (gT : ∀ v, (etaleDirectImage (jT v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero (TU v) ((etaleInverseImage (tU v)).obj F))) ⟶
      BT v)
  (hT : ∀ v, BT v ⟶ _)
  (hΔT : ∀ v, Triangle.mk (etaleLocalizationArrow (jT v) ((etaleInverseImage (tU v)).obj F))
    (gT v) (hT v) ∈ distTriang _)
  {A L : ι → CochainComplex AddCommGrpCat.{u} ℤ} (infl : ∀ v, A v ⟶ L v)
  (c : ∀ v, DerivedCategory.Plus.ι.mapTriangle.obj
    (etaleGlobalLocalizationTriangle (jT v) ((etaleInverseImage (tU v)).obj F) (gT v) (hT v)) ≅
      localInflationTriangle (infl v))

/-- The local comparison of second objects at `v`: restriction of derived sections
along `tU v`, followed by the trait comparison. -/
def etaleK16LocalHom₂ (v : ι) :
    (etaleGlobalLocalizationTriangleD j F g h).obj₂ ⟶ DerivedCategory.Q.obj (L v) :=
  DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ (tU v) F) ≫ (c v).hom.hom₂

/-- The local comparison of third objects at `v`. -/
def etaleK16LocalHom₃ (v : ι) :
    (etaleGlobalLocalizationTriangleD j F g h).obj₃ ⟶
      DerivedCategory.Q.obj (CochainComplex.mappingCone (infl v)) :=
  DerivedCategory.Plus.ι.map
    (etaleLocalSquareHom₃ j (t v) (jT v) (tU v) (hsq v) F g h hΔ (gT v) (hT v) (hΔT v)) ≫
      (c v).hom.hom₃

omit [Fintype ι] [DecidableEq ι] in
/-- The local square at `v`, composed with the trait comparison. -/
theorem etaleK16_local_square (v : ι) :
    (etaleGlobalLocalizationTriangleD j F g h).mor₂ ≫
        etaleK16LocalHom₃ (j := j) (F := F) (g := g) (h := h) (hΔ := hΔ) (t := t) (jT := jT)
          (tU := tU) (hsq := hsq) (gT := gT) (hT := hT) (hΔT := hΔT) (infl := infl) (c := c) v =
      etaleK16LocalHom₂ (j := j) (F := F) (g := g) (h := h) (jT := jT) (tU := tU) (gT := gT)
        (hT := hT) (infl := infl) (c := c) v ≫
        DerivedCategory.Q.map (inr (infl v)) := by
  have h1 := etaleLocalSquare_comm j (t v) (jT v) (tU v) (hsq v) F g h hΔ (gT v) (hT v) (hΔT v)
  have h1' := (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Plus.ι.map h1).trans (DerivedCategory.Plus.ι.map_comp _ _))
  have h2 : DerivedCategory.Plus.ι.map (etaleGlobalLocalizationTriangle (jT v)
      ((etaleInverseImage (tU v)).obj F) (gT v) (hT v)).mor₂ ≫ (c v).hom.hom₃ =
      (c v).hom.hom₂ ≫ DerivedCategory.Q.map (inr (infl v)) := (c v).hom.comm₂
  dsimp only [etaleK16LocalHom₃, etaleK16LocalHom₂, etaleGlobalLocalizationTriangleD,
    Functor.mapTriangle_obj, Triangle.mk_mor₂]
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [h1']
  refine (Category.assoc _ _ _).trans ?_
  erw [h2]
  exact (Category.assoc _ _ _).symm

include hΔ hΔT hc hdisjT σ in
/-- **K16 assembly.** For the actual global localization triangle, restriction to
the traits, excision over the closed points, and the trait comparisons with the
local inflation cones give the degree-two kernel statement: the image of
`H²(Y, j_* F) → H²(U, F)` is the kernel of the family of local restrictions.
The hypotheses `hb₁`, `hb₂` (stalks of base change at the closed points), the
closed base change isomorphisms, `hdisjT`, `σ`, and `c` with `h₂`, `h₃` are the
remaining inputs. -/
theorem etaleK16_H2_exact
    (hb₁ : ∀ v (q : ℤ) (y : T v), y ∉ Set.range (jT v) →
      IsIso ((etaleStalk (T v) y).map ((DerivedCategory.homologyFunctor (EtaleAb (T v)) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ j (t v) (jT v) (tU v) (hsq v)
          (etaleSheafInDegreeZero U F))))))
    (hb₂ : ∀ v (q : ℤ) (y : T v), y ∉ Set.range (jT v) →
      IsIso ((etaleStalk (T v) y).map ((DerivedCategory.homologyFunctor (EtaleAb (T v)) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ j (t v) (jT v) (tU v) (hsq v)
          (etaleSheafInDegreeZero U F))))))
    [∀ v, IsIso ((etaleDerivedBaseChange (i v) (t v) (i'' v) (𝟙 (Z v)) (hsqZ v)).app (G₀ v))]
    (h₂ : ∀ v, IsZero ((homologyFunctor AddCommGrpCat.{u} 2).obj (DerivedCategory.Q.obj (A v))))
    (h₃ : ∀ v, IsZero ((homologyFunctor AddCommGrpCat.{u} 3).obj (DerivedCategory.Q.obj (A v)))) :
    ∃ hzero : (homologyFunctor AddCommGrpCat.{u} 2).map
        (etaleGlobalLocalizationTriangleD j F g h).mor₁ ≫
      (homologyFunctor AddCommGrpCat.{u} 2).map
        (biproduct.lift (etaleK16LocalHom₂ (j := j) (F := F) (g := g) (h := h) (jT := jT)
          (tU := tU) (gT := gT) (hT := hT) (infl := infl) (c := c))) = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  let Gt := etaleGlobalLocalizationTriangleD j F g h
  have hG : Gt ∈ distTriang _ :=
    DerivedCategory.Plus.ι.map_distinguished _ (etaleGlobalLocalization_triangle j F g h hΔ)
  have hΦ : ∀ v, IsIso (etaleLocalBaseChangeTriangleHom j (t v) (jT v) (tU v) (hsq v) F g h hΔ
      (gT v) (hT v) (hΔT v)).hom₃ := fun v =>
    etaleBaseChangeTriangleHom_hom₃_isIso j (t v) (jT v) (tU v) (hsq v)
      (etaleSheafInDegreeZero U F) g
      (h ≫ (shiftFunctor _ (1 : ℤ)).map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j F).inv))
      (etaleUnitTriangle_distinguished j F g h hΔ)
      ((etaleTraitIso₂ (jT v) (tU v) F).hom ≫ gT v)
      (hT v ≫ (shiftFunctor _ (1 : ℤ)).map (etaleTraitIso₁ (jT v) (tU v) F).inv)
      (etaleTraitUnitTriangle_distinguished (jT v) (tU v) F (gT v) (hT v) (hΔT v))
      (hb₁ v) (hb₂ v)
  have hexc := etaleExcision_isIso i hc t i'' hsqZ hdisjT G₀ σ
  let P := fun v => (etaleDerivedInverseImage (t v) ⋙
    (etaleGamma (T v)).rightDerivedFunctorPlus).obj B
  have : PreservesBiproduct P (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})) :=
    preservesBiproduct_of_additive _ _
  let ρ := fun v => DerivedCategory.Plus.ι.map ((etaleGamma (T v)).rightDerivedFunctorPlus.map
    (etaleLocalBaseChangeTriangleHom j (t v) (jT v) (tU v) (hsq v) F g h hΔ
      (gT v) (hT v) (hΔT v)).hom₃) ≫ (c v).hom.hom₃
  have hρ : ∀ v, IsIso (ρ v) := fun v =>
    ((DerivedCategory.Plus.ι.mapIso ((etaleGamma (T v)).rightDerivedFunctorPlus.mapIso
      (@asIso _ _ _ _ _ (hΦ v)))) ≪≫ Triangle.π₃.mapIso (c v)).isIso_hom
  have hfun : (etaleK16LocalHom₃ (j := j) (F := F) (g := g) (h := h) (hΔ := hΔ)
      (t := t) (jT := jT) (tU := tU) (hsq := hsq) (gT := gT) (hT := hT) (hΔT := hΔT)
      (infl := infl) (c := c)) =
      fun v => DerivedCategory.Plus.ι.map ((etaleDerivedPullbackSections (t v)).app B) ≫ ρ v := by
    funext v
    dsimp only [etaleK16LocalHom₃, ρ, etaleLocalSquareHom₃]
    erw [Functor.map_comp, Category.assoc]
    rfl
  have hφ₃ : IsIso (biproduct.lift (etaleK16LocalHom₃ (j := j) (F := F) (g := g) (h := h)
      (hΔ := hΔ) (t := t) (jT := jT) (tU := tU) (hsq := hsq) (gT := gT) (hT := hT)
      (hΔT := hΔT) (infl := infl) (c := c))) := by
    have e2 : (DerivedCategory.Plus.ι.map (biproduct.lift fun v =>
        (etaleDerivedPullbackSections (t v)).app B) ≫
        (DerivedCategory.Plus.ι.mapBiproduct P).hom) ≫ biproduct.map ρ =
        biproduct.lift (fun v =>
          DerivedCategory.Plus.ι.map ((etaleDerivedPullbackSections (t v)).app B) ≫ ρ v) := by
      rw [biproduct.map_lift_mapBiprod, biproduct.lift_map]
    rw [hfun]
    have hiso := (((DerivedCategory.Plus.ι.mapIso (@asIso _ _ _ _ _ hexc)) ≪≫
      DerivedCategory.Plus.ι.mapBiproduct P) ≪≫
      biproduct.mapIso (fun v => @asIso _ _ _ _ (ρ v) (hρ v))).isIso_hom
    have hiso' : IsIso ((DerivedCategory.Plus.ι.map (biproduct.lift fun v =>
        (etaleDerivedPullbackSections (t v)).app B) ≫
        (DerivedCategory.Plus.ι.mapBiproduct P).hom) ≫ biproduct.map ρ) := hiso
    rw [e2] at hiso'
    exact hiso'
  exact H2_exact_of_family_square hG infl _ _
    (etaleK16_local_square j F g h hΔ t jT tU hsq gT hT hΔT infl c) h₂ h₃

end Assembly

end ZInQ.Manuscript.RC.KatoSupport

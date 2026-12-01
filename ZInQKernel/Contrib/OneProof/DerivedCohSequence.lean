import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # Long exact sequences of `H^q(RF(−[0]))` for short exact sequences

Let `C` be an abelian category with a derived category and enough injectives and
`F : C ⥤ Ab` additive. For `M : C` write `dTerm F q M := H^q(RF⁺(M[0]))`, computed in
`D⁺(C)` through `Plus.singleFunctor C 0`. A short exact sequence `0 → X₁ → X₂ → X₃ → 0` gives
a distinguished triangle in `D⁺(C)` (`plusTri`), hence by triangulatedness of `RF⁺` and the
homological functor `H^q`:

* `dTerm_exact₂`: exactness of `H^q(X₁) → H^q(X₂) → H^q(X₃)`;
* `dδ`: the connecting map `H^q(X₃) → H^{q+1}(X₁)`, with `dδ_exists_of` (exactness of
  `H^q(X₃) → H^{q+1}(X₁) → H^{q+1}(X₂)`) and `dδ_naturality` for morphisms of short exact
  sequences.

The same terms computed from the explicit one-term complexes
(`degreeZeroFunctor C : C ⥤ CochainComplex.Plus C` followed by `Plus.Q`) are naturally
isomorphic (`degreeZeroQIso`, `dTermIso`); the transported statements are `dTerm'_exact₂`,
`dδ'`, `dδ'_exists_of`, `dδ'_naturality`.
-/

universe w w' v v' u

open CategoryTheory Limits Pretriangulated DerivedCategory

noncomputable section

namespace ZInQ.Contrib.MjTorsionFree

section Triangle

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The triangle `X₁[0] → X₂[0] → X₃[0] → X₁[0][1]` in `D⁺(C)` of a short exact sequence. -/
def plusTri {S : ShortComplex C} (hS : S.ShortExact) : Triangle (Plus C) :=
  Triangle.mk ((Plus.singleFunctor _ 0).map S.f) ((Plus.singleFunctor _ 0).map S.g)
    (Plus.ι.preimage (X := (Plus.singleFunctor _ 0).obj S.X₃)
      (Y := ((Plus.singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧)
      (hS.singleδ ≫ ((Plus.ι (C := C)).commShiftIso (1 : ℤ)).inv.app
        ((Plus.singleFunctor _ 0).obj S.X₁)))

lemma plusTri_distinguished {S : ShortComplex C} (hS : S.ShortExact) :
    plusTri hS ∈ distTriang _ := by
  show Plus.ι.mapTriangle.obj (plusTri hS) ∈ distTriang _
  refine isomorphic_distinguished _ hS.singleTriangle_distinguished _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · dsimp
    erw [Category.comp_id]
    exact (Category.id_comp _).symm
  · dsimp
    erw [Category.comp_id]
    exact (Category.id_comp _).symm
  · show (Plus.ι.map (Plus.ι.preimage (X := (Plus.singleFunctor _ 0).obj S.X₃)
        (Y := ((Plus.singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧)
        (hS.singleδ ≫ ((Plus.ι (C := C)).commShiftIso (1 : ℤ)).inv.app
          ((Plus.singleFunctor _ 0).obj S.X₁))) ≫
        ((Plus.ι (C := C)).commShiftIso (1 : ℤ)).hom.app
          ((Plus.singleFunctor _ 0).obj S.X₁)) ≫
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).map
          (𝟙 ((singleFunctor C 0).obj S.X₁)) =
        𝟙 ((singleFunctor C 0).obj S.X₃) ≫ hS.singleδ
    rw [Functor.map_preimage]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]

/-- A morphism of short exact sequences gives a morphism of the triangles `plusTri`. -/
def plusTriMap {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact) (τ : S ⟶ S') :
    plusTri hS ⟶ plusTri hS' :=
  Triangle.homMk _ _ ((Plus.singleFunctor _ 0).map τ.τ₁) ((Plus.singleFunctor _ 0).map τ.τ₂)
    ((Plus.singleFunctor _ 0).map τ.τ₃)
    (by
      dsimp [plusTri]
      rw [← Functor.map_comp, ← Functor.map_comp, τ.comm₁₂])
    (by
      dsimp [plusTri]
      rw [← Functor.map_comp, ← Functor.map_comp, τ.comm₂₃])
    (by
      apply Plus.ι.map_injective
      have h := (ShortComplex.ShortExact.singleTriangle.map hS hS' τ).comm₃
      simp only [plusTri, Triangle.mk_mor₃, Functor.map_comp, Functor.map_preimage]
      have e1 := (Plus.ι (C := C)).commShiftIso_inv_naturality
        ((Plus.singleFunctor _ 0).map τ.τ₁) (1 : ℤ)
      have h' := reassoc_of% h
      exact (Category.assoc _ _ _).trans ((congrArg (hS.singleδ ≫ ·) e1.symm).trans (h' _)))

end Triangle

section Sequence

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}]
  (F : C ⥤ AddCommGrpCat.{v'}) [F.Additive]

/-- `M ↦ H^q(RF⁺(M[0]))`. -/
abbrev dTerm (q : ℤ) : C ⥤ AddCommGrpCat.{v'} :=
  Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.ι ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{v'} q

variable {S : ShortComplex C}

/-- `RF⁺` applied to `plusTri`, in `D(Ab)`. -/
def dTri (hS : S.ShortExact) : Triangle (DerivedCategory AddCommGrpCat.{v'}) :=
  Plus.ι.mapTriangle.obj (F.rightDerivedFunctorPlus.mapTriangle.obj (plusTri hS))

lemma dTri_distinguished (hS : S.ShortExact) : dTri F hS ∈ distTriang _ :=
  Plus.ι.map_distinguished _ (F.rightDerivedFunctorPlus.map_distinguished _ (plusTri_distinguished hS))

/-- The connecting map `H^q(X₃) ⟶ H^{q+1}(X₁)`. -/
def dδ (hS : S.ShortExact) (q : ℤ) : (dTerm F q).obj S.X₃ ⟶ (dTerm F (q + 1)).obj S.X₁ :=
  HomologySequence.δ (dTri F hS) q (q + 1)

/-- **Exactness of `H^q(X₁) → H^q(X₂) → H^q(X₃)`.** -/
lemma dTerm_exact₂ (hS : S.ShortExact) (q : ℤ) (x : (dTerm F q).obj S.X₂) (hx : ((dTerm F q).map S.g).hom x = 0) :
    ∃ y, ((dTerm F q).map S.f).hom y = x :=
  (ShortComplex.ab_exact_iff _).1 (HomologySequence.exact₂ (dTri F hS) (dTri_distinguished F hS) q)
    x hx

/-- **Exactness of `H^q(X₃) → H^{q+1}(X₁) → H^{q+1}(X₂)`.** -/
lemma dδ_exists_of (hS : S.ShortExact) (q : ℤ) (z : (dTerm F (q + 1)).obj S.X₁)
    (hz : ((dTerm F (q + 1)).map S.f).hom z = 0) : ∃ y, (dδ F hS q).hom y = z :=
  (ShortComplex.ab_exact_iff _).1 (HomologySequence.exact₁ (dTri F hS) (dTri_distinguished F hS) q
    (q + 1)) z hz

/-- **Naturality of the connecting map.** -/
theorem dδ_naturality (hS : S.ShortExact) {S' : ShortComplex C} (hS' : S'.ShortExact) (τ : S ⟶ S') (q : ℤ) :
    (dTerm F q).map τ.τ₃ ≫ dδ F hS' q = dδ F hS q ≫ (dTerm F (q + 1)).map τ.τ₁ :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{v'} 0).homologySequenceδ_naturality
    (Plus.ι.mapTriangle.map (F.rightDerivedFunctorPlus.mapTriangle.map
      (plusTriMap hS hS' τ))) q (q + 1) rfl

end Sequence

section DegreeZero

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- `M ↦ M[0]` as a bounded-below complex. -/
def degreeZeroFunctor : C ⥤ CochainComplex.Plus C where
  obj M := ⟨(CochainComplex.singleFunctor C 0).obj M, ⟨0, inferInstance⟩⟩
  map f := ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)
  map_id M := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor C 0).map_id M
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor C 0).map_comp f g

instance degreeZeroFunctor_additive : (degreeZeroFunctor C).Additive where
  map_add {_ _ f g} := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor C 0).map_add (f := f) (g := g)

/-- `degreeZeroFunctor` followed by the inclusion is the single functor. -/
def degreeZeroιIso :
    degreeZeroFunctor C ⋙ CochainComplex.Plus.ι C ≅ CochainComplex.singleFunctor C 0 :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    rfl)

/-- **`Q(M[0]) ≅ M[0]` in `D⁺(C)`**, naturally in `M`. -/
def degreeZeroQIso : degreeZeroFunctor C ⋙ Plus.Q ≅ Plus.singleFunctor C 0 :=
  ((Functor.FullyFaithful.ofFullyFaithful (Plus.ι (C := C))).whiskeringRight C).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Plus.QCompιIso C) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (degreeZeroιIso C) _ ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).symm ≪≫ (Plus.singleFunctorιIso C 0).symm)

end DegreeZero

section Transport

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}]
  (F : C ⥤ AddCommGrpCat.{v'}) [F.Additive]

/-- `M ↦ H^q(RF⁺(Q(M[0])))` from the explicit one-term complexes. -/
abbrev dTerm' (q : ℤ) : C ⥤ AddCommGrpCat.{v'} :=
  degreeZeroFunctor C ⋙ Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ Plus.ι ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{v'} q

/-- `dTerm' ≅ dTerm`. -/
def dTermIso (q : ℤ) : dTerm' F q ≅ dTerm F q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (degreeZeroQIso C) _

variable {S : ShortComplex C}

/-- The connecting map `H^q(X₃) ⟶ H^{q+1}(X₁)` for `dTerm'`. -/
def dδ' (hS : S.ShortExact) (q : ℤ) : (dTerm' F q).obj S.X₃ ⟶ (dTerm' F (q + 1)).obj S.X₁ :=
  (dTermIso F q).hom.app S.X₃ ≫ dδ F hS q ≫ (dTermIso F (q + 1)).inv.app S.X₁

lemma dTerm'_exact₂ (hS : S.ShortExact) (q : ℤ) (x : (dTerm' F q).obj S.X₂)
    (hx : ((dTerm' F q).map S.g).hom x = 0) : ∃ y, ((dTerm' F q).map S.f).hom y = x := by
  have hx' : ((dTerm F q).map S.g).hom (((dTermIso F q).hom.app S.X₂).hom x) = 0 := by
    rw [← AddCommGrpCat.comp_apply, ← (dTermIso F q).hom.naturality, AddCommGrpCat.comp_apply,
      hx, map_zero]
  obtain ⟨y, hy⟩ := dTerm_exact₂ F hS q _ hx'
  refine ⟨((dTermIso F q).inv.app S.X₁).hom y, ?_⟩
  rw [← AddCommGrpCat.comp_apply, ← (dTermIso F q).inv.naturality, AddCommGrpCat.comp_apply, hy,
    ← AddCommGrpCat.comp_apply, Iso.hom_inv_id_app, AddCommGrpCat.id_apply]

lemma dδ'_exists_of (hS : S.ShortExact) (q : ℤ) (z : (dTerm' F (q + 1)).obj S.X₁)
    (hz : ((dTerm' F (q + 1)).map S.f).hom z = 0) : ∃ y, (dδ' F hS q).hom y = z := by
  have hz' : ((dTerm F (q + 1)).map S.f).hom (((dTermIso F (q + 1)).hom.app S.X₁).hom z) = 0 := by
    rw [← AddCommGrpCat.comp_apply, ← (dTermIso F (q + 1)).hom.naturality, AddCommGrpCat.comp_apply,
      hz, map_zero]
  obtain ⟨y, hy⟩ := dδ_exists_of F hS q _ hz'
  refine ⟨((dTermIso F q).inv.app S.X₃).hom y, ?_⟩
  simp only [dδ', AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [← AddCommGrpCat.comp_apply ((dTermIso F q).inv.app S.X₃), Iso.inv_hom_id_app,
    AddCommGrpCat.id_apply, hy, ← AddCommGrpCat.comp_apply, Iso.hom_inv_id_app,
    AddCommGrpCat.id_apply]

theorem dδ'_naturality (hS : S.ShortExact) {S' : ShortComplex C} (hS' : S'.ShortExact) (τ : S ⟶ S') (q : ℤ) :
    (dTerm' F q).map τ.τ₃ ≫ dδ' F hS' q = dδ' F hS q ≫ (dTerm' F (q + 1)).map τ.τ₁ := by
  have h := dδ_naturality F hS hS' τ q
  have h1 := (dTermIso F q).hom.naturality τ.τ₃
  have h2 := (dTermIso F (q + 1)).inv.naturality τ.τ₁
  simp only [dδ']
  erw [← Category.assoc, h1, Category.assoc, reassoc_of% h, h2]
  simp only [Category.assoc]

end Transport

end ZInQ.Contrib.MjTorsionFree

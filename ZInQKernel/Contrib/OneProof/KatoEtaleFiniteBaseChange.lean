import ZInQKernel.Contrib.OneProof.KatoEtaleR1BaseChange
import ZInQKernel.Contrib.OneProof.KatoEtaleR1ShriekStar
import ZInQKernel.Contrib.OneProof.KatoEtaleR1Shapiro
import ZInQKernel.Contrib.OneProof.KatoEtaleLerayDerived
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointBaseChangeSections
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalSquare
import ZInQKernel.Contrib.OneProof.KatoEtaleCycTower
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! # Finite base change along an arbitrary morphism, and local Shapiro

Setting: a cartesian square `IsPullback g' π' π g` of schemes,
```
  T' --g'--> X
  |π'        |π
  v          v
  T  --g---> Y
```
with `π` étale and `g` arbitrary.

* `etaleFBCStar` (B1): `π^{-1} g_* ≅ g'_* π'^{-1}`, i.e. `g_* ⋙ π^{-1} ≅ π'^{-1} ⋙ g'_*`, from the
  canonical isomorphism `V ×_X T' ≅ V ×_Y T` of étale `T`-schemes.
* `etaleFBCShriek` (B2): `g^* π_! ≅ π'_! g'^*`, the conjugate of `etaleFBCStar` under
  `π_! g^* ⊣ g_* π^{-1}` and `g'^* π'_! ⊣ π'^{-1} g'_*`.
* `etaleFBCDirect` (B3): for `π`, `π'` finite étale (comparison `π_! ⟶ π_*` invertible),
  `g^* π_* ≅ π'_* g'^*`, the conjugate of `etaleFBCStar` under `π_* ⊣ π^{-1}`.
  `etaleFBCDirect_hom_eq`: it is the classical base-change map `etaleBaseChangeMap` (the mate of
  the composition square of direct images); the key input is `etaleFBC_unit_compat`: extension
  by zero along graphs base-changes.
* `etaleFBCInverseImageIso`: `g'^* π^{-1} ≅ π'^{-1} g^*`, the mate of `etaleFBCStar`.
  `etaleFBC_trace` (B4): `g^*(tr_π F)` corresponds to `tr_{π'}(g^* F)`.
* `etaleFBC_localShapiro` (B5): restriction `RΓ(X, G) ⟶ RΓ(T', g'^* G)` corresponds, under the
  Shapiro isomorphisms for `π`, `π'` and finite base change, to restriction
  `RΓ(Y, π_* G) ⟶ RΓ(T, g^* π_* G)`; `etaleFBC_localCorestriction`: local restriction commutes
  with corestriction (Shapiro followed by the trace).
* `etaleFBC_affine_localShapiro`, `etaleFBC_affine_localCorestriction`,
  `etaleFBC_padic_localShapiro` (B6): the affine case `Spec (A ⊗_R S)`, and its instance at
  `Spec ℚ₂ ⟶ Spec ℤ[1/2]` for the cyclotomic layer `Spec 𝓞_{K_n}[1/2]`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Étale morphisms are stable under base change along any morphism (local instance). -/
local instance etaleFBCIsStableUnderBaseChangeAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)


section Vanishing

variable {S : Scheme.{u}} (H : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})

open Opposite in
/-- A section vanishing on `C ⟶ B` vanishes on every `D ⟶ B` whose points all come from `C`:
the pullback `D ×_B C` covers `D`. -/
theorem etaleFBC_map_eq_zero {D B C : S.Etale} (k : D ⟶ B) (j : C ⟶ B)
    (t : H.obj.obj (op B)) (ht : H.obj.map j.op t = 0)
    (hk : ∀ d : D.left, ∃ c : C.left, j.left c = k.left d) :
    H.obj.map k.op t = 0 := by
  have hC : Etale C.hom := C.prop
  have hB : Etale B.hom := B.prop
  have hD : Etale D.hom := D.prop
  have hj : Etale j.left := by
    have : Etale (j.left ≫ B.hom) := by rw [MorphismProperty.Over.w j]; exact hC
    exact Etale.of_comp j.left B.hom
  let P : S.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst k.left j.left ≫ D.hom)
    (by
      have : Etale (pullback.fst k.left j.left) := inferInstance
      exact Etale.etale_comp _ _)
  let f : P ⟶ D := MorphismProperty.Over.homMk (pullback.fst k.left j.left) rfl trivial
  let s : P ⟶ C := MorphismProperty.Over.homMk (pullback.snd k.left j.left) (by
      change pullback.snd k.left j.left ≫ C.hom = pullback.fst k.left j.left ≫ D.hom
      rw [← MorphismProperty.Over.w j, ← MorphismProperty.Over.w k, ← Category.assoc,
        ← Category.assoc, pullback.condition]) trivial
  have hfs : f ≫ k = s ≫ j := MorphismProperty.Over.Hom.ext pullback.condition
  have hcov : ⋃ _ : Unit, Set.range f.left = Set.univ := by
    refine Set.eq_univ_of_forall fun d => Set.mem_iUnion.mpr ⟨(), ?_⟩
    obtain ⟨c, hc⟩ := hk d
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := k.left) (g := j.left)
      d c hc.symm
    exact ⟨z, hz⟩
  have hS := (Presieve.isSheafFor_arrows_iff _ _).mp
    (etaleSheaf_isSheafFor_ofArrows H (fun _ : Unit => f) hcov)
  obtain ⟨t₀, -, huniq⟩ := hS (fun _ => 0) (by
    intro _ _ W g₁ g₂ _
    change H.obj.map g₁.op 0 = H.obj.map g₂.op 0
    rw [map_zero, map_zero])
  have h1 : H.obj.map k.op t = t₀ := huniq _ (fun _ => by
    change H.obj.map f.op (H.obj.map k.op t) = 0
    rw [← ConcreteCategory.comp_apply, ← H.obj.map_comp, ← op_comp, hfs, op_comp,
      H.obj.map_comp, ConcreteCategory.comp_apply, ht, map_zero])
  have h2 : (0 : H.obj.obj (op D)) = t₀ := huniq _ (fun _ => by
    change H.obj.map f.op 0 = 0
    rw [map_zero])
  exact h1.trans h2.symm

/-- An isomorphism of étale schemes is injective on points. -/
theorem etaleFBC_injective_of_isIso {B₀ B : S.Etale} (ψ : B₀ ⟶ B) [IsIso ψ] :
    Function.Injective ψ.left := by
  intro x y hxy
  have h : ψ.left ≫ (inv ψ).left = 𝟙 _ := congrArg (fun φ => φ.left) (IsIso.hom_inv_id ψ)
  have hx : (inv ψ).left (ψ.left x) = x := by
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  have hy : (inv ψ).left (ψ.left y) = y := by
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  rw [← hx, ← hy, hxy]

open Opposite in
/-- Transport of an extension by zero along an isomorphism `ψ : B₀ ≅ B` matching the first
pieces, when the second piece of `B₀` avoids the first. -/
theorem etaleFBC_map_ext {A B C B₀ C₀ : S.Etale} {i : A ⟶ B} {j : C ⟶ B}
    (h : EtaleClopenPair i j) (i₀ : A ⟶ B₀) (j₀ : C₀ ⟶ B₀) (ψ : B₀ ⟶ B) [IsIso ψ]
    (hi : i₀ ≫ ψ = i) (hd : ∀ (c : C₀.left) (a : A.left), j₀.left c ≠ i₀.left a)
    (x : H.obj.obj (op A)) :
    H.obj.map i₀.op (H.obj.map ψ.op (h.ext H x)) = x ∧
      H.obj.map j₀.op (H.obj.map ψ.op (h.ext H x)) = 0 := by
  constructor
  · rw [← ConcreteCategory.comp_apply, ← H.obj.map_comp, ← op_comp, hi, h.ext_restrict]
  · rw [← ConcreteCategory.comp_apply, ← H.obj.map_comp, ← op_comp]
    refine etaleFBC_map_eq_zero H (j₀ ≫ ψ) j _ (h.ext_restrict_compl H x) (fun d => ?_)
    rcases h.cover ((j₀ ≫ ψ).left d) with ⟨a, ha⟩ | ⟨c, hc⟩
    · exfalso
      refine hd d a (etaleFBC_injective_of_isIso ψ ?_)
      have e1 : (j₀ ≫ ψ).left d = ψ.left (j₀.left d) := Scheme.Hom.comp_apply _ _ _
      have e2 : (i₀ ≫ ψ).left a = ψ.left (i₀.left a) := Scheme.Hom.comp_apply _ _ _
      exact e1.symm.trans (ha.symm.trans ((congrArg (fun φ => φ.left a) hi).symm.trans e2))
    · exact ⟨c, hc⟩

end Vanishing

section PlusIso

variable {C : Type*} [Category C] [Abelian C]

/-- Components of an isomorphism of bounded-below complexes obtained by full faithfulness. -/
theorem etaleFBC_preimageIso_hom_f {K L : CochainComplex.Plus C} (e : K.obj ≅ L.obj) (n : ℤ) :
    ((CochainComplex.Plus.fullyFaithfulι C).preimageIso e).hom.hom.f n = e.hom.f n := rfl

/-- Components of the inverse of such an isomorphism. -/
theorem etaleFBC_preimageIso_inv_f {K L : CochainComplex.Plus C} (e : K.obj ≅ L.obj) (n : ℤ) :
    ((CochainComplex.Plus.fullyFaithfulι C).preimageIso e).inv.hom.f n = e.inv.f n := rfl

/-- Degree-zero components of the comparison of single complexes, for a natural
transformation between composites of additive functors. -/
theorem etaleFBC_single_compat {A B B' D : Type*} [Category A] [Category B] [Category B']
    [Category D] [Abelian A] [Abelian B] [Abelian B'] [Abelian D]
    (J₁ : A ⥤ B) (P₁ : B ⥤ D) (J₂ : A ⥤ B') (P₂ : B' ⥤ D) [J₁.Additive] [P₁.Additive]
    [J₂.Additive] [P₂.Additive] (τ : J₁ ⋙ P₁ ⟶ J₂ ⋙ P₂) (M : A) :
    P₁.map (((HomologicalComplex.singleMapHomologicalComplex J₁ (ComplexShape.up ℤ) 0).app M).inv.f
        0) ≫
      τ.app (((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M).X 0) ≫
      P₂.map (((HomologicalComplex.singleMapHomologicalComplex J₂ (ComplexShape.up ℤ) 0).app M).hom.f
        0) ≫
      ((HomologicalComplex.singleMapHomologicalComplex P₂ (ComplexShape.up ℤ) 0).app
        (J₂.obj M)).hom.f 0 =
    ((HomologicalComplex.singleMapHomologicalComplex P₁ (ComplexShape.up ℤ) 0).app
        (J₁.obj M)).hom.f 0 ≫
      ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (τ.app M)).f 0 := by
  simp only [Iso.app_hom, Iso.app_inv, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc]
  have hn := τ.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, ← P₂.map_comp_assoc, ← J₂.map_comp, Iso.inv_hom_id, J₂.map_id, P₂.map_id,
    Category.id_comp, ← P₂.map_comp_assoc, Iso.inv_hom_id, P₂.map_id, Category.id_comp]
  exact whisker_eq _ (Iso.inv_hom_id_assoc _ _).symm

end PlusIso

section Square

variable {X Y T T' : Scheme.{u}} (π : X ⟶ Y) (g : T ⟶ Y) (π' : T' ⟶ T) (g' : T' ⟶ X)

/-- The base change of an étale morphism is étale. -/
theorem etaleFBC_etale [Etale π] (hsq : IsPullback g' π' π g) : Etale π' :=
  MorphismProperty.of_isPullback (P := @Etale) hsq ‹Etale π›

/-- The base change of a separated morphism is separated. -/
theorem etaleFBC_isSeparated [IsSeparated π] (hsq : IsPullback g' π' π g) : IsSeparated π' :=
  MorphismProperty.of_isPullback (P := @IsSeparated) hsq ‹IsSeparated π›

variable [Etale π] [Etale π']

/-- **(B1)** `π^{-1} g_* ≅ g'_* π'^{-1}` for étale `π` and arbitrary `g`. -/
def etaleFBCStar (hsq : IsPullback g' π' π g) :
    etaleDirectImage g AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{u} ≅
      etaleOrdinaryRestriction π' AddCommGrpCat.{u} ⋙ etaleDirectImage g' AddCommGrpCat.{u} :=
  etaleR1DirectImageBaseChange g π π' g' hsq.flip

/-- The adjunction `π_! ⋙ g^* ⊣ g_* ⋙ π^{-1}`. -/
def etaleFBCShriekAdjLeft :
    etaleExtensionByZero π ⋙ etaleInverseImage g ⊣
      etaleDirectImage g AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{u} :=
  (etaleExtensionByZeroAdjunction π).comp (etaleInverseImageAdjunction g)

/-- The adjunction `g'^* ⋙ π'_! ⊣ π'^{-1} ⋙ g'_*`. -/
def etaleFBCShriekAdjRight :
    etaleInverseImage g' ⋙ etaleExtensionByZero π' ⊣
      etaleOrdinaryRestriction π' AddCommGrpCat.{u} ⋙ etaleDirectImage g' AddCommGrpCat.{u} :=
  (etaleInverseImageAdjunction g').comp (etaleExtensionByZeroAdjunction π')

/-- **(B2)** `g^* π_! ≅ π'_! g'^*`: the conjugate of `etaleFBCStar`. -/
def etaleFBCShriek (hsq : IsPullback g' π' π g) :
    etaleExtensionByZero π ⋙ etaleInverseImage g ≅
      etaleInverseImage g' ⋙ etaleExtensionByZero π' :=
  (conjugateIsoEquiv (etaleFBCShriekAdjRight π' g') (etaleFBCShriekAdjLeft π g)).symm
    (etaleFBCStar π g π' g' hsq).symm

variable [IsSeparated π] [IsSeparated π']

/-- The adjunction `π_* ⋙ g^* ⊣ g_* ⋙ π^{-1}` for finite étale `π`. -/
def etaleFBCDirectAdjLeft (hπ : IsIso (etaleR1ShriekToStar π)) :
    etaleDirectImage π AddCommGrpCat.{u} ⋙ etaleInverseImage g ⊣
      etaleDirectImage g AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{u} :=
  (etaleR1DirectImageAdjunction π hπ).comp (etaleInverseImageAdjunction g)

/-- The adjunction `g'^* ⋙ π'_* ⊣ π'^{-1} ⋙ g'_*` for finite étale `π'`. -/
def etaleFBCDirectAdjRight (hπ' : IsIso (etaleR1ShriekToStar π')) :
    etaleInverseImage g' ⋙ etaleDirectImage π' AddCommGrpCat.{u} ⊣
      etaleOrdinaryRestriction π' AddCommGrpCat.{u} ⋙ etaleDirectImage g' AddCommGrpCat.{u} :=
  (etaleInverseImageAdjunction g').comp (etaleR1DirectImageAdjunction π' hπ')

/-- **(B3) Finite base change** `g^* π_* ≅ π'_* g'^*` for finite étale `π`, `π'`. -/
def etaleFBCDirect (hsq : IsPullback g' π' π g) (hπ : IsIso (etaleR1ShriekToStar π))
    (hπ' : IsIso (etaleR1ShriekToStar π')) :
    etaleDirectImage π AddCommGrpCat.{u} ⋙ etaleInverseImage g ≅
      etaleInverseImage g' ⋙ etaleDirectImage π' AddCommGrpCat.{u} :=
  (conjugateIsoEquiv (etaleFBCDirectAdjRight π' g' hπ') (etaleFBCDirectAdjLeft π g hπ)).symm
    (etaleFBCStar π g π' g' hsq).symm

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The base change of a map of étale schemes commutes with the first projections. -/
theorem etaleFBC_bc_map_fst {Z S : Scheme.{u}} (f : Z ⟶ S) {A B : S.Etale} (φ : A ⟶ B) :
    ((etaleBaseChange f).map φ).left ≫ pullback.fst B.hom f = pullback.fst A.hom f ≫ φ.left :=
  (etaleBaseChange_isPullback_fst f φ).w

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- Pointwise form of `etaleFBC_bc_map_fst`. -/
theorem etaleFBC_bc_map_fst_apply {Z S : Scheme.{u}} (f : Z ⟶ S) {A B : S.Etale} (φ : A ⟶ B)
    (p : ((etaleBaseChange f).obj A).left) :
    pullback.fst B.hom f (((etaleBaseChange f).map φ).left p) = φ.left (pullback.fst A.hom f p) := by
  have h := congrArg (fun k => k p) (etaleFBC_bc_map_fst f φ)
  simp only at h
  exact h

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- A morphism into a base change lies over the base. -/
theorem etaleFBC_baseChange_w {Z S : Scheme.{u}} (f : Z ⟶ S) {A : Z.Etale} {V : S.Etale}
    (φ : A ⟶ (etaleBaseChange f).obj V) : φ.left ≫ pullback.snd V.hom f = A.hom :=
  MorphismProperty.Over.w φ

omit [IsSeparated π] [IsSeparated π'] in
/-- The base change along `g'` of the graph of `W ⟶ W ×_Y X` is the graph of
`W ×_X T' ⟶ (W ×_X T') ×_T T'` followed by the canonical isomorphisms. -/
theorem etaleFBC_graph_eq (hsq : IsPullback g' π' π g) (W : X.Etale) :
    (etaleBaseChange g').map (etaleR1Graph π W) =
      etaleR1Graph π' ((etaleBaseChange g').obj W) ≫
        (etaleBaseChange π').map ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app W) ≫
        (etaleBaseChangeSquareIso π g π' g' hsq.w.symm).hom.app ((etalePostcompose π).obj W) := by
  have hLs : ((etaleBaseChange g').map (etaleR1Graph π W)).left ≫
      pullback.snd (etaleR1Fiber π W).hom g' = pullback.snd W.hom g' :=
    MorphismProperty.Over.w ((etaleBaseChange g').map (etaleR1Graph π W))
  have hc : pullback.fst (etaleR1Fiber π W).hom g' ≫ pullback.snd ((etalePostcompose π).obj W).hom π =
      pullback.snd (etaleR1Fiber π W).hom g' ≫ g' := pullback.condition
  have e1 := etaleSquareIso_hom_fst_fst π g π' g' hsq.w.symm ((etalePostcompose π).obj W)
  dsimp only [etaleSquareIso] at e1
  simp only [Iso.app_hom] at e1
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change _ = ((etaleR1Graph π' ((etaleBaseChange g').obj W)).left ≫
        ((etaleBaseChange π').map ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app W)).left ≫
        ((etaleBaseChangeSquareIso π g π' g' hsq.w.symm).hom.app ((etalePostcompose π).obj W)).left) ≫
        _ ≫ _
      simp only [Category.assoc]
      erw [e1]
      have h1 : ((etaleBaseChange g').map (etaleR1Graph π W)).left ≫
          pullback.fst (etaleR1Fiber π W).hom g' = pullback.fst W.hom g' ≫ (etaleR1Graph π W).left :=
        etaleFBC_bc_map_fst g' _
      have h2 : ((etaleBaseChange π').map
            ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app W)).left ≫
          pullback.fst ((etaleBaseChange g).obj ((etalePostcompose π).obj W)).hom π' =
          pullback.fst ((etalePostcompose π').obj ((etaleBaseChange g').obj W)).hom π' ≫
            ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app W).left :=
        etaleFBC_bc_map_fst π' _
      have h3 : ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app W).left ≫
          pullback.fst ((etalePostcompose π).obj W).hom g = pullback.fst W.hom g' :=
        IsPullback.isoPullback_hom_fst (etaleR1_isPullback_paste g π π' g' hsq.flip W.hom)
      refine ((congrArg (· ≫ pullback.fst ((etalePostcompose π).obj W).hom π) h1).trans ?_).trans
        (?_ : pullback.fst W.hom g' = _)
      · exact (Category.assoc _ _ _).trans ((whisker_eq _ (pullback.lift_fst _ _ _)).trans
          (Category.comp_id _))
      · have h2' := congrArg (fun k => (etaleR1Graph π' ((etaleBaseChange g').obj W)).left ≫ k ≫
          pullback.fst ((etalePostcompose π).obj W).hom g) h2
        refine Eq.trans ?_ h2'.symm
        exact ((whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ h3))).trans
          ((Category.assoc _ _ _).symm.trans ((pullback.lift_fst _ _ _ =≫ _).trans
            (Category.id_comp _)))).symm
    · have key : ∀ φ : (etaleBaseChange g').obj W ⟶ (etaleBaseChange g').obj (etaleR1Fiber π W),
          (φ.left ≫ pullback.fst (etaleR1Fiber π W).hom g') ≫
            pullback.snd ((etalePostcompose π).obj W).hom π = pullback.snd W.hom g' ≫ g' :=
        fun φ => (Category.assoc _ _ _).trans ((whisker_eq _ hc).trans
          ((Category.assoc _ _ _).symm.trans (etaleFBC_baseChange_w g' φ =≫ g')))
      exact (key _).trans (key _).symm
  · exact hLs.trans (etaleFBC_baseChange_w g' (A := (etaleBaseChange g').obj W)
      (V := etaleR1Fiber π W) _).symm

/-- **Unit compatibility.** Under `etaleFBCStar` and the composition square of direct
images, extension by zero along the graphs of `π'` is the base change of extension by zero
along the graphs of `π`. -/
theorem etaleFBC_unit_compat (hsq : IsPullback g' π' π g)
    (H : Sheaf T'.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleDirectImage g' AddCommGrpCat.{u}).map ((etaleR1Unit π').app H) ≫
      (etaleFBCStar π g π' g' hsq).inv.app ((etaleDirectImage π' AddCommGrpCat.{u}).obj H) =
    (etaleR1Unit π).app ((etaleDirectImage g' AddCommGrpCat.{u}).obj H) ≫
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map
        ((etaleDirectImageSquare π g π' g' hsq.w.symm).app H) := by
  ext W x
  let W₀ := W.unop
  let Φ : (etaleBaseChange π').obj ((etalePostcompose π').obj ((etaleBaseChange g').obj W₀)) ⟶
      (etaleBaseChange g').obj (etaleR1Fiber π W₀) :=
    (etaleBaseChange π').map ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app W₀) ≫
      (etaleBaseChangeSquareIso π g π' g' hsq.w.symm).hom.app ((etalePostcompose π).obj W₀)
  have hi : (etaleBaseChange g').map (etaleR1Graph π W₀) ≫ inv Φ =
      etaleR1Graph π' ((etaleBaseChange g').obj W₀) := by
    rw [etaleFBC_graph_eq π g π' g' hsq W₀]
    exact (Category.assoc _ _ _).trans ((whisker_eq _ (IsIso.hom_inv_id Φ)).trans
      (Category.comp_id _))
  have hd : ∀ (c : ((etaleBaseChange g').obj (etaleR1Compl π W₀)).left)
      (a : ((etaleBaseChange g').obj W₀).left),
      ((etaleBaseChange g').map (etaleR1ComplIncl π W₀)).left c ≠
        ((etaleBaseChange g').map (etaleR1Graph π W₀)).left a := by
    intro c a hca
    apply (etaleR1GraphPair π W₀).disjoint (pullback.fst W₀.hom g' a)
      (pullback.fst (etaleR1Compl π W₀).hom g' c)
    have h := congrArg (pullback.fst (etaleR1Fiber π W₀).hom g') hca
    rw [etaleFBC_bc_map_fst_apply, etaleFBC_bc_map_fst_apply] at h
    exact h.symm
  obtain ⟨h₁, h₂⟩ := etaleFBC_map_ext H (etaleR1GraphPair π' ((etaleBaseChange g').obj W₀))
    ((etaleBaseChange g').map (etaleR1Graph π W₀))
    ((etaleBaseChange g').map (etaleR1ComplIncl π W₀)) (inv Φ) hi hd x
  have key : (etaleR1GraphPair π W₀).ext ((etaleDirectImage g' AddCommGrpCat.{u}).obj H) x =
      H.obj.map (inv Φ).op ((etaleR1GraphPair π' ((etaleBaseChange g').obj W₀)).ext H x) :=
    ((etaleR1GraphPair π W₀).eq_ext _ h₁ h₂).symm
  change H.obj.map ((etaleBaseChange π').map
      ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).inv.app W₀)).op
      (H.obj.map ((etaleBaseChange π').map
        (𝟙 ((etalePostcompose π').obj ((etaleBaseChange g').obj W₀)))).op
      ((etaleR1GraphPair π' ((etaleBaseChange g').obj W₀)).ext H x)) =
    H.obj.map ((etaleBaseChangeSquareIso π g π' g' hsq.w.symm).hom.app
      ((etalePostcompose π).obj W₀)).op
      ((etaleR1GraphPair π W₀).ext ((etaleDirectImage g' AddCommGrpCat.{u}).obj H) x)
  rw [CategoryTheory.Functor.map_id, op_id, H.obj.map_id, ConcreteCategory.id_apply]
  rw [key, ← ConcreteCategory.comp_apply, ← H.obj.map_comp, ← op_comp]
  refine congrArg (fun (f : (etaleBaseChange π').obj ((etaleBaseChange g).obj
      ((etalePostcompose π).obj W₀)) ⟶ (etaleBaseChange π').obj ((etalePostcompose π').obj
        ((etaleBaseChange g').obj W₀))) =>
      H.obj.map f.op ((etaleR1GraphPair π' ((etaleBaseChange g').obj W₀)).ext H x)) ?_
  rw [IsIso.eq_comp_inv]
  simp only [Φ, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Under `π_* ⊣ π^{-1}` and `π'_* ⊣ π'^{-1}`, the composition square of direct images
`g'_* ⋙ π_* ⟶ π'_* ⋙ g_*` is the mate of the inverse of `etaleFBCStar`. -/
theorem etaleFBC_mate_directImageSquare (hsq : IsPullback g' π' π g)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π')) :
    (mateEquiv (etaleR1DirectImageAdjunction π' hπ') (etaleR1DirectImageAdjunction π hπ)).symm
      (etaleFBCStar π g π' g' hsq).inv = etaleDirectImageSquare π g π' g' hsq.w.symm := by
  refine NatTrans.ext (funext fun H => ?_)
  apply ((etaleR1DirectImageAdjunction π hπ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    etaleR1DirectImageAdjunction_unit]
  have h1 := unit_mateEquiv_symm (etaleR1DirectImageAdjunction π' hπ')
    (etaleR1DirectImageAdjunction π hπ) (etaleFBCStar π g π' g' hsq).inv H
  rw [etaleR1DirectImageAdjunction_unit, etaleR1DirectImageAdjunction_unit] at h1
  exact h1.symm.trans (etaleFBC_unit_compat π g π' g' hsq H)

/-- **Finite base change is the classical base-change map**: the isomorphism
`etaleFBCDirect` is the mate of the composition square of direct images. -/
theorem etaleFBCDirect_hom_eq (hsq : IsPullback g' π' π g)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π')) :
    (etaleFBCDirect π g π' g' hsq hπ hπ').hom = etaleBaseChangeMap π g π' g' hsq.w.symm := by
  have h := iterated_mateEquiv_conjugateEquiv_symm (etaleInverseImageAdjunction g')
    (etaleInverseImageAdjunction g) (etaleR1DirectImageAdjunction π hπ)
    (etaleR1DirectImageAdjunction π' hπ') (etaleFBCStar π g π' g' hsq).inv
  rw [etaleFBC_mate_directImageSquare π g π' g' hsq hπ hπ'] at h
  exact h.symm

/-- The comparison `g'^* π^{-1} ⟶ π'^{-1} g^*`: the mate of `etaleFBCStar` under
`g^* ⊣ g_*` and `g'^* ⊣ g'_*`. -/
def etaleFBCInverseImageMap (hsq : IsPullback g' π' π g) :
    etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙ etaleInverseImage g' ⟶
      etaleInverseImage g ⋙ etaleOrdinaryRestriction π' AddCommGrpCat.{u} :=
  (mateEquiv (etaleInverseImageAdjunction g) (etaleInverseImageAdjunction g')).symm
    (etaleFBCStar π g π' g' hsq).hom

/-- **(B4) Trace compatibility.** Under finite base change and `g'^* π^{-1} ⟶ π'^{-1} g^*`,
`g^*` of the trace of `π` is the trace of `π'` on `g^* F`. -/
theorem etaleFBC_trace (hsq : IsPullback g' π' π g) (hπ : IsIso (etaleR1ShriekToStar π))
    (hπ' : IsIso (etaleR1ShriekToStar π')) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImage g).map ((etaleR1Trace π hπ).app F) =
      (etaleFBCDirect π g π' g' hsq hπ hπ').hom.app
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
        (etaleDirectImage π' AddCommGrpCat.{u}).map ((etaleFBCInverseImageMap π g π' g' hsq).app F) ≫
        (etaleR1Trace π' hπ').app ((etaleInverseImage g).obj F) := by
  let a := etaleR1DirectImageAdjunction π hπ
  let a' := etaleR1DirectImageAdjunction π' hπ'
  let b := etaleInverseImageAdjunction g
  let b' := etaleInverseImageAdjunction g'
  let β := etaleFBCStar π g π' g' hsq
  let e := etaleFBCInverseImageMap π g π' g' hsq
  let A := (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F
  let Fg := (etaleInverseImage g).obj F
  apply ((etaleFBCDirectAdjLeft π g hπ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hB3 := unit_conjugateEquiv_symm (etaleFBCDirectAdjRight π' g' hπ')
    (etaleFBCDirectAdjLeft π g hπ) β.inv A
  have hmate := unit_mateEquiv_symm b b' β.hom F
  have hL : (etaleFBCDirectAdjLeft π g hπ).unit.app A ≫
      (etaleDirectImage g AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{u}).map
        ((etaleInverseImage g).map ((etaleR1Trace π hπ).app F)) =
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map (b.unit.app F) := by
    change (a.unit.app A ≫ (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map
      (b.unit.app ((etaleDirectImage π AddCommGrpCat.{u}).obj A))) ≫
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map ((etaleDirectImage g AddCommGrpCat.{u}).map
        ((etaleInverseImage g).map (a.counit.app F))) = _
    rw [Category.assoc, ← Functor.map_comp]
    have hn : b.unit.app ((etaleDirectImage π AddCommGrpCat.{u}).obj A) ≫
        (etaleDirectImage g AddCommGrpCat.{u}).map ((etaleInverseImage g).map (a.counit.app F)) =
        a.counit.app F ≫ b.unit.app F := (b.unit.naturality (a.counit.app F)).symm
    rw [hn, Functor.map_comp, ← Category.assoc, a.right_triangle_components]
    exact Category.id_comp _
  have hR : (etaleFBCDirectAdjRight π' g' hπ').unit.app A ≫
      (etaleOrdinaryRestriction π' AddCommGrpCat.{u} ⋙ etaleDirectImage g' AddCommGrpCat.{u}).map
        ((etaleDirectImage π' AddCommGrpCat.{u}).map (e.app F) ≫ (etaleR1Trace π' hπ').app Fg) =
      b'.unit.app A ≫ (etaleDirectImage g' AddCommGrpCat.{u}).map (e.app F) := by
    change (b'.unit.app A ≫ (etaleDirectImage g' AddCommGrpCat.{u}).map
      (a'.unit.app ((etaleInverseImage g').obj A))) ≫
      (etaleDirectImage g' AddCommGrpCat.{u}).map ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).map
        ((etaleDirectImage π' AddCommGrpCat.{u}).map (e.app F) ≫ a'.counit.app Fg)) = _
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    have hn : a'.unit.app ((etaleInverseImage g').obj A) ≫
        (etaleOrdinaryRestriction π' AddCommGrpCat.{u}).map
          ((etaleDirectImage π' AddCommGrpCat.{u}).map (e.app F)) =
        e.app F ≫ a'.unit.app ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj Fg) :=
      (a'.unit.naturality (e.app F)).symm
    rw [Functor.map_comp, ← Category.assoc, hn, Category.assoc, a'.right_triangle_components]
    exact Category.comp_id _
  have hD : (etaleFBCDirect π g π' g' hsq hπ hπ').hom =
      (conjugateEquiv (etaleFBCDirectAdjRight π' g' hπ') (etaleFBCDirectAdjLeft π g hπ)).symm
        β.inv := rfl
  rw [hL, hD, Functor.map_comp, ← Category.assoc, ← hB3, Category.assoc]
  have hn : β.inv.app ((etaleInverseImage g' ⋙ etaleDirectImage π' AddCommGrpCat.{u}).obj A) ≫
      (etaleDirectImage g AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{u}).map
        ((etaleDirectImage π' AddCommGrpCat.{u}).map (e.app F) ≫ (etaleR1Trace π' hπ').app Fg) =
      (etaleOrdinaryRestriction π' AddCommGrpCat.{u} ⋙ etaleDirectImage g' AddCommGrpCat.{u}).map
        ((etaleDirectImage π' AddCommGrpCat.{u}).map (e.app F) ≫ (etaleR1Trace π' hπ').app Fg) ≫
        β.inv.app Fg := (β.inv.naturality _).symm
  have hm : (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map (b.unit.app F) ≫ β.hom.app Fg =
      b'.unit.app A ≫ (etaleDirectImage g' AddCommGrpCat.{u}).map (e.app F) := hmate
  rw [hn, ← Category.assoc, hR, ← hm, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- On a sheaf in degree zero, a natural transformation `π_* ⋙ g^* ⟶ g'^* ⋙ π'_*` applied
degreewise is the transformation itself on the degree-zero term. -/
theorem etaleFBC_degreeZero_compat
    (τ : etaleDirectImage π AddCommGrpCat.{u} ⋙ etaleInverseImage g ⟶
      etaleInverseImage g' ⋙ etaleDirectImage π' AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImage g).mapCochainComplexPlus.map (etaleDirectImageDegreeZeroIso π G).inv ≫
      (etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage π AddCommGrpCat.{u})
        (etaleInverseImage g)).hom.app (etaleSheafInDegreeZero X G) ≫
      (NatTrans.mapCochainComplexPlus τ).app (etaleSheafInDegreeZero X G) ≫
      (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage g')
        (etaleDirectImage π' AddCommGrpCat.{u})).inv.app (etaleSheafInDegreeZero X G) ≫
      (etaleDirectImage π' AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleInverseImageDegreeZeroIso g' G).hom ≫
      (etaleDirectImageDegreeZeroIso π' ((etaleInverseImage g').obj G)).hom =
    (etaleInverseImageDegreeZeroIso g ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom ≫
      etaleSheafInDegreeZeroMap T (τ.app G) := by
  apply (CochainComplex.Plus.fullyFaithfulι _).map_injective
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    simp only [etaleDirectImageDegreeZeroIso, etaleInverseImageDegreeZeroIso,
      etaleSheafInDegreeZeroMap, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      HomologicalComplex.comp_f, NatTrans.mapCochainComplexPlus_app_hom,
      NatTrans.mapHomologicalComplex_app_f, Functor.mapCochainComplexPlus_map_hom,
      Functor.mapHomologicalComplex_map_f,
      etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f,
      etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f, Category.id_comp,
      Functor.mapCochainComplexSingleFunctor]
    erw [etaleFBC_preimageIso_inv_f, etaleFBC_preimageIso_hom_f, etaleFBC_preimageIso_hom_f,
      etaleFBC_preimageIso_hom_f]
    exact (whisker_eq _ (Category.id_comp _)).trans (etaleFBC_single_compat _ _ _ _ τ G)
  · apply IsZero.eq_of_tgt
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The derived inverse image of a sheaf in degree zero is the inverse image sheaf in
degree zero (the inverse image is exact). -/
def etaleFBCInverseImageDegreeZero {S S' : Scheme.{u}} (f : S' ⟶ S)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleDerivedInverseImage f).obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero S F)) ≅
      DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero S' ((etaleInverseImage f).obj F)) :=
  (asIso ((etaleInverseImage f).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero S F))).symm ≪≫
    DerivedCategory.Plus.Q.mapIso (etaleInverseImageDegreeZeroIso f F)

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- **Derived base change on a sheaf in degree zero.** For any commutative square, the
derived base change `g^* Rπ_* ⟶ Rπ'_* g'^*` evaluated on `G[0]` is, after the
degree-zero identifications, the sheaf-level base-change map in degree zero. -/
theorem etaleFBC_derivedBaseChange_degreeZero (hsq : IsPullback g' π' π g)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImage g).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).inv) ≫
      (etaleInverseImage g).rightDerivedFunctorPlus.map
        ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero X G)) ≫
      (etaleDerivedBaseChange π g π' g' hsq.w.symm).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G)) ≫
      (etaleDirectImage π' AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (etaleFBCInverseImageDegreeZero g' G).hom =
    (etaleFBCInverseImageDegreeZero g ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom ≫
      DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T
        ((etaleBaseChangeMap π g π' g' hsq.w.symm).app G)) ≫
      DerivedCategory.Plus.Q.map
        (etaleDirectImageDegreeZeroIso π' ((etaleInverseImage g').obj G)).inv ≫
      (etaleDirectImage π' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero T' ((etaleInverseImage g').obj G)) := by
  let K := etaleSheafInDegreeZero X G
  let Kπ := etaleSheafInDegreeZero Y ((etaleDirectImage π AddCommGrpCat.{u}).obj G)
  let ug := (etaleInverseImage g).rightDerivedFunctorPlusUnit
  let ug' := (etaleInverseImage g').rightDerivedFunctorPlusUnit
  let uπ' := (etaleDirectImage π' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit
  have hA := etaleFBC_degreeZero_compat π g π' g' (etaleBaseChangeMap π g π' g' hsq.w.symm) G
  have hsqr := etaleDerivedBaseChange_square' π g π' g' hsq.w.symm K
  rw [← cancel_epi (ug.app Kπ)]
  have h1 : ug.app Kπ ≫ (etaleInverseImage g).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).inv) =
      DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map
        (etaleDirectImageDegreeZeroIso π G).inv) ≫
        ug.app ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) :=
    (ug.naturality (etaleDirectImageDegreeZeroIso π G).inv).symm
  have h2 : ug'.app K ≫ (etaleFBCInverseImageDegreeZero g' G).hom =
      DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso g' G).hom := by
    simp only [etaleFBCInverseImageDegreeZero, Iso.trans_hom, Iso.symm_hom, asIso_inv,
      Functor.mapIso_hom]
    exact IsIso.hom_inv_id_assoc _ _
  have h3 : uπ'.app ((etaleInverseImage g').mapCochainComplexPlus.obj K) ≫
      (etaleDirectImage π' AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso g' G).hom) =
      DerivedCategory.Plus.Q.map ((etaleDirectImage π' AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleInverseImageDegreeZeroIso g' G).hom) ≫
        uπ'.app (etaleSheafInDegreeZero T' ((etaleInverseImage g').obj G)) :=
    (uπ'.naturality (etaleInverseImageDegreeZeroIso g' G).hom).symm
  have h4 : ug.app Kπ ≫ (etaleFBCInverseImageDegreeZero g
      ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom =
      DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso g
        ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom := by
    simp only [etaleFBCInverseImageDegreeZero, Iso.trans_hom, Iso.symm_hom, asIso_inv,
      Functor.mapIso_hom]
    exact IsIso.hom_inv_id_assoc _ _
  rw [reassoc_of% h1, reassoc_of% hsqr, reassoc_of% h4]
  rw [← Functor.map_comp, h2, h3]
  simp only [← Functor.map_comp_assoc]
  congr 1
  congr 1
  refine Eq.trans ?_ ((hA =≫ _).trans (Category.assoc _ _ _))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

omit [Etale π'] [IsSeparated π'] in
/-- For finite étale `π`, the direct image `π_*` is a left adjoint, hence preserves
epimorphisms (it is exact). -/
theorem etaleFBC_preservesEpi (hπ : IsIso (etaleR1ShriekToStar π)) :
    (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_adjunction (etaleR1DirectImageAdjunction π hπ)

/-- Derived form of finite base change on a sheaf in degree zero, solved for the derived
base change. -/
theorem etaleFBC_derivedBaseChange_finite (hsq : IsPullback g' π' π g)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π'))
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    have := etaleR1DirectImage_unit_isIso π (etaleFBC_preservesEpi π hπ)
      (etaleSheafInDegreeZero X G)
    have := etaleR1DirectImage_unit_isIso π' (etaleFBC_preservesEpi π' hπ')
      (etaleSheafInDegreeZero T' ((etaleInverseImage g').obj G))
    (etaleDerivedBaseChange π g π' g' hsq.w.symm).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G)) ≫
      (etaleDirectImage π' AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (etaleFBCInverseImageDegreeZero g' G).hom ≫
      inv ((etaleDirectImage π' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero T' ((etaleInverseImage g').obj G))) ≫
      DerivedCategory.Plus.Q.map
        (etaleDirectImageDegreeZeroIso π' ((etaleInverseImage g').obj G)).hom =
    (etaleInverseImage g).rightDerivedFunctorPlus.map
        (inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero X G)) ≫
        DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom) ≫
      (etaleFBCInverseImageDegreeZero g ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom ≫
      DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T
        ((etaleFBCDirect π g π' g' hsq hπ hπ').hom.app G)) := by
  intro _ _
  have hB := etaleFBC_derivedBaseChange_degreeZero π g π' g' hsq G
  rw [← etaleFBCDirect_hom_eq π g π' g' hsq hπ hπ'] at hB
  let Rg := (etaleInverseImage g).rightDerivedFunctorPlus
  let a := DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).inv ≫
    (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      (etaleSheafInDegreeZero X G)
  have ha : inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero X G)) ≫
        DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom = inv a := by
    apply IsIso.eq_inv_of_inv_hom_id
    simp only [a, Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      IsIso.inv_hom_id]
  rw [ha, ← cancel_epi (Rg.map a)]
  simp only [Rg, ← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  simp only [a, Functor.map_comp, Category.assoc] at hB ⊢
  rw [reassoc_of% hB]
  simp only [IsIso.hom_inv_id_assoc]
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- **(B5) Local Shapiro square.** For finite étale `π`, `π'` and a sheaf `G` on `X`, the
restriction `RΓ(X, G) ⟶ RΓ(T', g'^* G)` corresponds, under the Shapiro isomorphisms for `π`
and `π'` and finite base change `g^* π_* G ≅ π'_* g'^* G`, to the restriction
`RΓ(Y, π_* G) ⟶ RΓ(T, g^* π_* G)`. -/
theorem etaleFBC_localShapiro (hsq : IsPullback g' π' π g)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π'))
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleR1Shapiro π (etaleFBC_preservesEpi π hπ) G).inv ≫
      (etaleDerivedPullbackSections g').app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G)) ≫
      (etaleGamma T').rightDerivedFunctorPlus.map (etaleFBCInverseImageDegreeZero g' G).hom ≫
      (etaleR1Shapiro π' (etaleFBC_preservesEpi π' hπ') ((etaleInverseImage g').obj G)).hom =
    (etaleDerivedPullbackSections g).app (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage π AddCommGrpCat.{u}).obj G))) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map
        ((etaleFBCInverseImageDegreeZero g ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom ≫
          DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T
            ((etaleFBCDirect π g π' g' hsq hπ hπ').hom.app G))) := by
  have := etaleR1DirectImage_unit_isIso π (etaleFBC_preservesEpi π hπ)
    (etaleSheafInDegreeZero X G)
  have := etaleR1DirectImage_unit_isIso π' (etaleFBC_preservesEpi π' hπ')
    (etaleSheafInDegreeZero T' ((etaleInverseImage g').obj G))
  have hD := etaleFBC_derivedBaseChange_finite π g π' g' hsq hπ hπ' G
  have hLR := etaleLerayRestriction_app π g π' g' hsq.w.symm
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G))
  have hL' := (etaleLeray π').hom.naturality (etaleFBCInverseImageDegreeZero g' G).hom
  have hpb := etaleDerivedPullbackSections_naturality g
    (inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero X G)) ≫
      DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom)
  rw [Iso.inv_comp_eq, ← hLR]
  dsimp only [etaleR1Shapiro]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
    Category.assoc]
  rw [reassoc_of% hpb]
  have hL'' : (etaleLeray π').hom.app ((etaleInverseImage g').rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G))) ≫
      (etaleGamma T').rightDerivedFunctorPlus.map (etaleFBCInverseImageDegreeZero g' G).hom =
      (etaleGamma T).rightDerivedFunctorPlus.map
        ((etaleDirectImage π' AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (etaleFBCInverseImageDegreeZero g' G).hom) ≫
        (etaleLeray π').hom.app (DerivedCategory.Plus.Q.obj
          (etaleSheafInDegreeZero T' ((etaleInverseImage g').obj G))) := hL'.symm
  rw [reassoc_of% hL'', Iso.hom_inv_id_app_assoc]
  simp only [← Functor.map_comp]
  rw [hD]

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The degree-zero comparison for a direct image is natural in the sheaf. -/
theorem etaleFBC_directImageDegreeZero_naturality {S S' : Scheme.{u}} (f : S' ⟶ S)
    {F F' : Sheaf S'.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ F') :
    (etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap S' a) ≫ (etaleDirectImageDegreeZeroIso f F').hom =
      (etaleDirectImageDegreeZeroIso f F).hom ≫
        etaleSheafInDegreeZeroMap S ((etaleDirectImage f AddCommGrpCat.{u}).map a) := by
  apply (CochainComplex.Plus.fullyFaithfulι _).map_injective
  exact ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexSingleFunctor 0).hom.naturality a

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The degree-zero comparison for an inverse image is natural in the sheaf. -/
theorem etaleFBC_inverseImageDegreeZeroIso_naturality {S S' : Scheme.{u}} (f : S' ⟶ S)
    {F F' : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ F') :
    (etaleInverseImage f).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap S a) ≫ (etaleInverseImageDegreeZeroIso f F').hom =
      (etaleInverseImageDegreeZeroIso f F).hom ≫
        etaleSheafInDegreeZeroMap S' ((etaleInverseImage f).map a) := by
  apply (CochainComplex.Plus.fullyFaithfulι _).map_injective
  exact ((etaleInverseImage f).mapCochainComplexSingleFunctor 0).hom.naturality a

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The identification `Rf^*(F[0]) ≅ (f^* F)[0]` is natural in the sheaf. -/
theorem etaleFBCInverseImageDegreeZero_naturality {S S' : Scheme.{u}} (f : S' ⟶ S)
    {F F' : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ F') :
    (etaleDerivedInverseImage f).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap S a)) ≫
      (etaleFBCInverseImageDegreeZero f F').hom =
    (etaleFBCInverseImageDegreeZero f F).hom ≫
      DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap S' ((etaleInverseImage f).map a)) := by
  have hu := (etaleInverseImage f).rightDerivedFunctorPlusUnit.naturality
    (etaleSheafInDegreeZeroMap S a)
  have hz := congrArg DerivedCategory.Plus.Q.map
    (etaleFBC_inverseImageDegreeZeroIso_naturality f a)
  simp only [Functor.map_comp] at hz
  simp only [etaleFBCInverseImageDegreeZero, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    Functor.mapIso_hom]
  rw [← cancel_epi ((etaleInverseImage f).rightDerivedFunctorPlusUnit.app
    (etaleSheafInDegreeZero S F))]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  dsimp only [Functor.comp_map] at hu
  rw [← reassoc_of% hu, IsIso.hom_inv_id_assoc]
  exact hz

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The Shapiro isomorphism is natural in the sheaf. -/
theorem etaleFBC_shapiro_naturality {S S' : Scheme.{u}} (f : S' ⟶ S)
    (hf : (etaleDirectImage f AddCommGrpCat.{u}).PreservesEpimorphisms)
    {F F' : Sheaf S'.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ F') :
    (etaleR1Shapiro f hf F).hom ≫ (etaleGamma S).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap S
          ((etaleDirectImage f AddCommGrpCat.{u}).map a))) =
      (etaleGamma S').rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap S' a)) ≫
        (etaleR1Shapiro f hf F').hom := by
  have := etaleR1DirectImage_unit_isIso f hf (etaleSheafInDegreeZero S' F)
  have := etaleR1DirectImage_unit_isIso f hf (etaleSheafInDegreeZero S' F')
  have hL := (etaleLeray f).inv.naturality
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap S' a))
  have hu := (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
    (etaleSheafInDegreeZeroMap S' a)
  dsimp only [Functor.comp_map] at hu hL
  have hu' : inv ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero S' F)) ≫
      DerivedCategory.Plus.Q.map ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap S' a)) =
      (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap S' a)) ≫
      inv ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero S' F')) := by
    rw [IsIso.inv_comp_eq, ← reassoc_of% hu, IsIso.hom_inv_id, Category.comp_id]
  dsimp only [etaleR1Shapiro]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
    Category.assoc]
  rw [reassoc_of% hL]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [← reassoc_of% hu', Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (congrArg _ (etaleFBC_directImageDegreeZero_naturality f a).symm)

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- Sheaves in degree zero: functoriality. -/
theorem etaleFBC_sheafInDegreeZeroMap_comp {S : Scheme.{u}}
    {F₁ F₂ F₃ : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) :
    etaleSheafInDegreeZeroMap S (a ≫ b) =
      etaleSheafInDegreeZeroMap S a ≫ etaleSheafInDegreeZeroMap S b := by
  apply (CochainComplex.Plus.fullyFaithfulι _).map_injective
  exact (CochainComplex.singleFunctor _ 0).map_comp a b

omit [Etale π'] [IsSeparated π'] in
/-- The corestriction `RΓ(X, π^{-1} F) ≅ RΓ(Y, π_* π^{-1} F) ⟶ RΓ(Y, F)` of a finite étale `π`:
Shapiro followed by the trace. -/
def etaleFBCCorestriction (hπ : IsIso (etaleR1ShriekToStar π))
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleGamma X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ⟶
      (etaleGamma Y).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y F)) :=
  (etaleR1Shapiro π (etaleFBC_preservesEpi π hπ)
      ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
    (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap Y ((etaleR1Trace π hπ).app F)))

/-- **(B5, trace form) Local restriction commutes with corestriction.** For finite étale
`π`, `π'` and a sheaf `F` on `Y`: corestriction along `π` followed by restriction along `g`
equals restriction along `g'`, the comparison `g'^* π^{-1} F ⟶ π'^{-1} g^* F`, and
corestriction along `π'`. -/
theorem etaleFBC_localCorestriction (hsq : IsPullback g' π' π g)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π'))
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleFBCCorestriction π hπ F ≫
      (etaleDerivedPullbackSections g).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y F)) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map (etaleFBCInverseImageDegreeZero g F).hom =
    (etaleDerivedPullbackSections g').app (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleGamma T').rightDerivedFunctorPlus.map
        ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
          DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T'
            ((etaleFBCInverseImageMap π g π' g' hsq).app F))) ≫
      etaleFBCCorestriction π' hπ' ((etaleInverseImage g).obj F) := by
  let A := (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F
  have hpb := etaleDerivedPullbackSections_naturality g
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y ((etaleR1Trace π hπ).app F)))
  have hφ : (etaleDerivedInverseImage g).map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleR1Trace π hπ).app F))) ≫
        (etaleFBCInverseImageDegreeZero g F).hom =
      (etaleFBCInverseImageDegreeZero g ((etaleDirectImage π AddCommGrpCat.{u}).obj A)).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T
          ((etaleInverseImage g).map ((etaleR1Trace π hπ).app F))) :=
    etaleFBCInverseImageDegreeZero_naturality g ((etaleR1Trace π hπ).app F)
  have hB5 := etaleFBC_localShapiro π g π' g' hsq hπ hπ' A
  have hN := etaleFBC_shapiro_naturality π' (etaleFBC_preservesEpi π' hπ')
    ((etaleFBCInverseImageMap π g π' g' hsq).app F)
  rw [etaleFBC_trace π g π' g' hsq hπ hπ' F, etaleFBC_sheafInDegreeZeroMap_comp,
    etaleFBC_sheafInDegreeZeroMap_comp] at hφ
  rw [Iso.inv_comp_eq] at hB5
  dsimp only [etaleFBCCorestriction]
  simp only [Category.assoc]
  rw [reassoc_of% hpb, ← Functor.map_comp, hφ]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, ← reassoc_of% hB5, reassoc_of% hN]

omit [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The unit of `π^{-1} ⊣ π_*` is restriction along `W ×_Y X ⟶ W`. -/
theorem etaleFBC_ordinaryUnit_app (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (W : Y.Etaleᵒᵖ) :
    ((etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{u}).unit.app F).hom.app W =
      F.obj.map ((etaleR1GraphAdj π).counit.app W.unop).op := by
  dsimp only [etaleOrdinaryRestrictionAdjunction]
  have h := Adjunction.map_restrictFullyFaithful_unit_app (Adjunction.whiskerLeft AddCommGrpCat.{u}
    (etaleR1GraphAdj π).op)
    (fullyFaithfulSheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (L := etaleOrdinaryRestriction π AddCommGrpCat.{u}) (R := etaleDirectImage π AddCommGrpCat.{u})
    (Iso.refl _) (Iso.refl _) F
  have h2 := congrArg (fun φ => NatTrans.app φ W) h
  simp at h2
  exact h2

omit [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- The counit of `π^{-1} ⊣ π_*` is restriction along the graph `V ⟶ V ×_Y X`. -/
theorem etaleFBC_ordinaryCounit_app (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : X.Etaleᵒᵖ) :
    ((etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{u}).counit.app G).hom.app V =
      G.obj.map ((etaleR1GraphAdj π).unit.app V.unop).op := by
  dsimp only [etaleOrdinaryRestrictionAdjunction]
  have h := Adjunction.map_restrictFullyFaithful_counit_app (Adjunction.whiskerLeft AddCommGrpCat.{u}
    (etaleR1GraphAdj π).op)
    (fullyFaithfulSheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (L := etaleOrdinaryRestriction π AddCommGrpCat.{u}) (R := etaleDirectImage π AddCommGrpCat.{u})
    (Iso.refl _) (Iso.refl _) G
  have h2 := congrArg (fun φ => NatTrans.app φ V) h
  simp at h2
  exact h2

omit [IsSeparated π] [IsSeparated π'] in
/-- Components of `etaleFBCStar`. -/
theorem etaleFBCStar_hom_app (hsq : IsPullback g' π' π g)
    (M : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) (V : X.Etaleᵒᵖ) :
    ((etaleFBCStar π g π' g' hsq).hom.app M).hom.app V =
      M.obj.map ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app V.unop).op := by
  change (𝟙 _ ≫ M.obj.map ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app V.unop).op) ≫
      (M.obj.map (𝟙 ((etaleBaseChange g' ⋙ etalePostcompose π').obj V.unop)).op ≫ 𝟙 _) = _
  rw [op_id, M.obj.map_id, Category.id_comp, Category.id_comp, Category.comp_id]

omit [IsSeparated π] [IsSeparated π'] in
/-- The morphism identity behind `etaleFBC_mate_ordinary`. -/
theorem etaleFBC_graph_counit (hsq : IsPullback g' π' π g) (W : Y.Etale) :
    etaleR1Graph π' ((etaleBaseChange g').obj ((etaleBaseChange π).obj W)) ≫
      (etaleBaseChange π').map ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app
        ((etaleBaseChange π).obj W)) ≫
      (etaleBaseChange π').map ((etaleBaseChange g).map ((etaleR1GraphAdj π).counit.app W)) =
    (etaleBaseChangeSquareIso π g π' g' hsq.w.symm).inv.app W := by
  rw [← cancel_mono ((etaleBaseChangeSquareIso π g π' g' hsq.w.symm).hom.app W), Iso.inv_hom_id_app]
  have hn := (etaleBaseChangeSquareIso π g π' g' hsq.w.symm).hom.naturality
    ((etaleR1GraphAdj π).counit.app W)
  simp only [Functor.comp_map, Functor.id_obj] at hn
  have hg := etaleFBC_graph_eq π g π' g' hsq ((etaleBaseChange π).obj W)
  rw [Category.assoc, Category.assoc, hn]
  erw [← reassoc_of% hg]
  rw [← Functor.map_comp, (etaleR1GraphAdj π).right_triangle_components]
  exact (etaleBaseChange g').map_id _

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- Components of a direct image of a map of sheaves. -/
theorem etaleFBC_directImage_map_app {S S' : Scheme.{u}} (f : S' ⟶ S)
    {F F' : Sheaf S'.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ F') (W : S.Etaleᵒᵖ) :
    ((etaleDirectImage f AddCommGrpCat.{u}).map φ).hom.app W =
      φ.hom.app (Opposite.op ((etaleBaseChange f).obj W.unop)) := rfl

omit [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π'] in
/-- Restriction maps of a direct image. -/
theorem etaleFBC_directImage_obj_map {S S' : Scheme.{u}} (f : S' ⟶ S)
    (F : Sheaf S'.smallEtaleTopology AddCommGrpCat.{u}) {W W' : S.Etaleᵒᵖ} (h : W ⟶ W') :
    ((etaleDirectImage f AddCommGrpCat.{u}).obj F).obj.map h =
      F.obj.map ((etaleBaseChange f).map h.unop).op := rfl

omit [IsSeparated π] [IsSeparated π'] in
/-- Under the ordinary adjunctions `π^{-1} ⊣ π_*`, `π'^{-1} ⊣ π'_*`, the mate of
`etaleFBCStar` is the inverse of the composition square of direct images. -/
theorem etaleFBC_mate_ordinary (hsq : IsPullback g' π' π g) :
    mateEquiv (etaleOrdinaryRestrictionAdjunction π' AddCommGrpCat.{u})
      (etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{u}) (etaleFBCStar π g π' g' hsq).hom =
    (etaleDirectImageSquareIso π g π' g' hsq.w.symm).inv := by
  ext H W x
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.id_comp,
    ObjectProperty.FullSubcategory.comp_hom, ConcreteCategory.comp_apply]
  simp only [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
    Functor.comp_map, Functor.comp_obj, etaleFBC_directImage_map_app, etaleFBC_directImage_obj_map,
    etaleFBC_ordinaryUnit_app, etaleFBCStar_hom_app, etaleFBC_ordinaryCounit_app,
    AddCommGrpCat.hom_id, AddMonoidHom.id_apply, Quiver.Hom.unop_op]
  refine (ConcreteCategory.id_apply _).trans (Eq.trans ?_
    (congrArg (fun f => H.obj.map f.op x) (etaleFBC_graph_counit π g π' g' hsq W.unop)))
  simp only [op_comp, Functor.map_comp]
  rfl


omit [IsSeparated π] [IsSeparated π'] in
/-- The comparison `g'^* π^{-1} ⟶ π'^{-1} g^*` is an isomorphism: its conjugate under the
ordinary restriction adjunctions is the composition square of direct images. -/
theorem etaleFBCInverseImageMap_isIso (hsq : IsPullback g' π' π g) :
    IsIso (etaleFBCInverseImageMap π g π' g' hsq) := by
  have h := iterated_mateEquiv_conjugateEquiv (etaleInverseImageAdjunction g)
    (etaleInverseImageAdjunction g') (etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{u})
    (etaleOrdinaryRestrictionAdjunction π' AddCommGrpCat.{u}) (etaleFBCInverseImageMap π g π' g' hsq)
  have h2 : mateEquiv (etaleInverseImageAdjunction g) (etaleInverseImageAdjunction g')
      (etaleFBCInverseImageMap π g π' g' hsq) = (etaleFBCStar π g π' g' hsq).hom :=
    Equiv.apply_symm_apply _ _
  rw [h2, etaleFBC_mate_ordinary π g π' g' hsq] at h
  have : IsIso (conjugateEquiv ((etaleInverseImageAdjunction g).comp
      (etaleOrdinaryRestrictionAdjunction π' AddCommGrpCat.{u}))
      ((etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{u}).comp
        (etaleInverseImageAdjunction g')) (etaleFBCInverseImageMap π g π' g' hsq)) := by
    rw [← h]
    infer_instance
  exact conjugateEquiv_of_iso ((etaleInverseImageAdjunction g).comp
      (etaleOrdinaryRestrictionAdjunction π' AddCommGrpCat.{u}))
    ((etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{u}).comp
      (etaleInverseImageAdjunction g')) (etaleFBCInverseImageMap π g π' g' hsq)

omit [IsSeparated π] [IsSeparated π'] in
/-- **`g'^* π^{-1} ≅ π'^{-1} g^*`** for étale `π` and arbitrary `g`. -/
def etaleFBCInverseImageIso (hsq : IsPullback g' π' π g) :
    etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙ etaleInverseImage g' ≅
      etaleInverseImage g ⋙ etaleOrdinaryRestriction π' AddCommGrpCat.{u} :=
  have := etaleFBCInverseImageMap_isIso π g π' g' hsq
  asIso (etaleFBCInverseImageMap π g π' g' hsq)

end Square

section Affine

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- `Spec` of an étale algebra map is étale (local instance). -/
local instance etaleFBCSpecMapEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]

/-- The affine cartesian square `Spec (A ⊗_R S)` over `Spec S`, `Spec A`, `Spec R`. -/
theorem etaleFBC_affine_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S (A ⊗[R] S))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R A S (A ⊗[R] S))).flip

variable [IsDomain R] [Algebra.Etale R S] [Module.Finite R S] [IsDomain A]

/-- **(B6, affine form) Local Shapiro square** for a finite étale `Spec S ⟶ Spec R` over a
domain and its base change along `Spec A ⟶ Spec R` for a domain `A`. -/
theorem etaleFBC_affine_localShapiro
    (G : Sheaf (Spec (CommRingCat.of S)).smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleR1Shapiro (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (etaleFBC_preservesEpi _ (katoC2ShriekToStar_isIso (R := R) (S := S))) G).inv ≫
      (etaleDerivedPullbackSections (Spec.map (CommRingCat.ofHom (algebraMap S (A ⊗[R] S))))).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ G)) ≫
      (etaleGamma (Spec (CommRingCat.of (A ⊗[R] S)))).rightDerivedFunctorPlus.map
        (etaleFBCInverseImageDegreeZero _ G).hom ≫
      (etaleR1Shapiro (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
        (etaleFBC_preservesEpi _ (katoC2ShriekToStar_isIso (R := A) (S := A ⊗[R] S)))
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap S (A ⊗[R] S))))).obj G)).hom =
    (etaleDerivedPullbackSections (Spec.map (CommRingCat.ofHom (algebraMap R A)))).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u}).obj
            G))) ≫
      (etaleGamma (Spec (CommRingCat.of A))).rightDerivedFunctorPlus.map
        ((etaleFBCInverseImageDegreeZero _ _).hom ≫
          DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleFBCDirect _ _ _ _ (etaleFBC_affine_isPullback R S A)
              (katoC2ShriekToStar_isIso (R := R) (S := S))
              (katoC2ShriekToStar_isIso (R := A) (S := A ⊗[R] S))).hom.app G))) :=
  etaleFBC_localShapiro _ _ _ _ (etaleFBC_affine_isPullback R S A) _ _ G

/-- **(B6, affine form) Local restriction commutes with corestriction** for a finite étale
`Spec S ⟶ Spec R` over a domain and its base change along `Spec A ⟶ Spec R`, `A` a domain. -/
theorem etaleFBC_affine_localCorestriction
    (F : Sheaf (Spec (CommRingCat.of R)).smallEtaleTopology AddCommGrpCat.{u}) :
    etaleFBCCorestriction _ (katoC2ShriekToStar_isIso (R := R) (S := S)) F ≫
      (etaleDerivedPullbackSections (Spec.map (CommRingCat.ofHom (algebraMap R A)))).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ≫
      (etaleGamma (Spec (CommRingCat.of A))).rightDerivedFunctorPlus.map
        (etaleFBCInverseImageDegreeZero _ F).hom =
    (etaleDerivedPullbackSections (Spec.map (CommRingCat.ofHom (algebraMap S (A ⊗[R] S))))).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (Spec.map (CommRingCat.ofHom (algebraMap R S)))
            AddCommGrpCat.{u}).obj F))) ≫
      (etaleGamma (Spec (CommRingCat.of (A ⊗[R] S)))).rightDerivedFunctorPlus.map
        ((etaleFBCInverseImageDegreeZero _ _).hom ≫
          DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleFBCInverseImageMap _ _ _ _ (etaleFBC_affine_isPullback R S A)).app F))) ≫
      etaleFBCCorestriction _ (katoC2ShriekToStar_isIso (R := A) (S := A ⊗[R] S))
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap R A)))).obj F) :=
  etaleFBC_localCorestriction _ _ _ _ (etaleFBC_affine_isPullback R S A) _ _ F

section Padic

open NumberField

/-- The ring map `𝓞 ℚ ⟶ ℚ_[2]`. -/
def etaleFBCPadicRingHom : 𝓞 ℚ →+* ℚ_[2] :=
  (algebraMap ℚ ℚ_[2]).comp (algebraMap (𝓞 ℚ) ℚ)

/-- `2` is a unit in `ℚ_[2]`. -/
theorem etaleFBCPadic_isUnit_two : IsUnit (etaleFBCPadicRingHom (2 : 𝓞 ℚ)) := by
  rw [map_ofNat]
  exact isUnit_iff_ne_zero.mpr two_ne_zero

/-- `ℤ[1/2] ⟶ ℚ_[2]`, as an algebra (local instance). -/
local instance etaleFBCPadicAlgebra : Algebra (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2] :=
  (IsLocalization.Away.lift (2 : 𝓞 ℚ) etaleFBCPadic_isUnit_two).toAlgebra

/-- **(B6) Local Shapiro square at `2`** for the cyclotomic layer
`Y_n = Spec 𝓞_{K_n}[1/2] ⟶ Y = Spec ℤ[1/2]`, `K_n = ℚ(ζ_{2^{n+2}})`, along
`g : Spec ℚ₂ ⟶ Y`, with `T' = Spec (ℚ₂ ⊗ 𝓞_{K_n}[1/2])`. -/
theorem etaleFBC_padic_localShapiro (n : ℕ)
    (G : Sheaf (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 (Kn n))))).smallEtaleTopology
      AddCommGrpCat.{0}) :
    (etaleR1Shapiro (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ))
          (Localization.Away (2 : 𝓞 (Kn n))))))
        (etaleFBC_preservesEpi _ (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
          (S := Localization.Away (2 : 𝓞 (Kn n))))) G).inv ≫
      (etaleDerivedPullbackSections (Spec.map (CommRingCat.ofHom (algebraMap
          (Localization.Away (2 : 𝓞 (Kn n)))
          (ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))))))).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ G)) ≫
      (etaleGamma (Spec (CommRingCat.of
          (ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n)))))).rightDerivedFunctorPlus.map
        (etaleFBCInverseImageDegreeZero _ G).hom ≫
      (etaleR1Shapiro (Spec.map (CommRingCat.ofHom (algebraMap ℚ_[2]
          (ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))))))
        (etaleFBC_preservesEpi _ (katoC2ShriekToStar_isIso (R := ℚ_[2])
          (S := ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n)))))
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap
          (Localization.Away (2 : 𝓞 (Kn n)))
          (ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))))))).obj G)).hom =
    (etaleDerivedPullbackSections (Spec.map (CommRingCat.ofHom (algebraMap
        (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ))
            (Localization.Away (2 : 𝓞 (Kn n)))))) AddCommGrpCat.{0}).obj G))) ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        ((etaleFBCInverseImageDegreeZero _ _).hom ≫
          DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleFBCDirect _ _ _ _ (etaleFBC_affine_isPullback (Localization.Away (2 : 𝓞 ℚ))
                (Localization.Away (2 : 𝓞 (Kn n))) ℚ_[2])
              (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
                (S := Localization.Away (2 : 𝓞 (Kn n))))
              (katoC2ShriekToStar_isIso (R := ℚ_[2])
                (S := ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))))).hom.app
              G))) :=
  etaleFBC_affine_localShapiro _ _ _ G

end Padic

end Affine

end ZInQ.Manuscript.RC.KatoSupport

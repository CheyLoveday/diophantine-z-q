import ZInQKernel.Contrib.OneProof.HochschildSerreInflationCone

/-! # The cohomology of the local Hochschild–Serre cone as a functor of the coefficient

For `D`, a normal subgroup `I` and a discrete `D`-module `M`, the package's local cone is
`activeCone I M := (localInflationTriangle (hsInflationChainMap I M)).obj₃`, the cone of a
chain-level model of inflation `RΓ(D ⧸ I, M^I) → RΓ(D, M)` chosen separately for each `M`.
The chain models are not functorial in `M`, but the cone is canonically isomorphic
(`hsConeTriangleIso`) to the third term of the Hochschild–Serre truncation triangle
`RΓ(D ⧸ I, τ_{≥1} R(−)^I(M[0]))`, which is a functor of `M` (`hsConeFunctor`). Transporting
along these isomorphisms:

* `activeConeH I i : DiscMod D ⥤ AddCommGrpCat` with
  `(activeConeH I i).obj M = H^i(activeCone I M)` definitionally (`activeConeH_obj`), and
  `activeConeHIso : hsConeFunctor I ⋙ H^i ≅ activeConeH I i`; it is additive
  (`activeConeH_additive`);
* for a ring `Λ` acting on `M` by `D`-endomorphisms (`act : Λ →+* End M`), the induced
  `Λ`-module structure `activeConeHModule` on `H^i(activeCone I M)`, and for a morphism
  `f : M ⟶ M'` commuting with the actions the `Λ`-linear map `activeConeHLinearMap`.
-/

open CategoryTheory Limits Pretriangulated DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre

noncomputable section

universe w u v

namespace ZInQ.Contrib.K16LocalCone

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- `M ↦ RΓ(D ⧸ I, τ_{≥1} R(−)^I(M[0]))`, the third term of the Hochschild–Serre truncation
triangle, as a functor. -/
def hsConeFunctor : DiscMod D ⥤ DerivedCategory AddCommGrpCat.{u} :=
  Plus.singleFunctor (DiscMod D) 0 ⋙ derivedInvariantsSub I ⋙
    (Plus.TStructure.t (C := DiscMod (D ⧸ I))).truncGE 1 ⋙ derivedInvariants (D ⧸ I) ⋙ Plus.ι

instance hsConeFunctor_additive : (hsConeFunctor I).Additive := by
  unfold hsConeFunctor
  infer_instance

lemma hsConeFunctor_obj (M : DiscMod D) : (hsConeFunctor I).obj M = (hsTriangle I M).obj₃ :=
  rfl

/-- The package's local cone at the coefficient `M`: the third term of
`localInflationTriangle (hsInflationChainMap I M)`. -/
abbrev activeCone (M : DiscMod D) : DerivedCategory AddCommGrpCat.{u} :=
  (ZInQ.Manuscript.RC.KatoSupport.localInflationTriangle (hsInflationChainMap I M)).obj₃

/-- `hsConeFunctor I M ≅ activeCone I M`, from `hsConeTriangleIso`. -/
def activeConeIso (M : DiscMod D) : (hsConeFunctor I).obj M ≅ activeCone I M :=
  (Triangle.π₃.mapIso (hsConeTriangleIso I M)).symm

/-- **`H^i` of the local cone as a functor of the coefficient module.** On objects it is
literally `H^i(activeCone I M)`. -/
def activeConeH (i : ℤ) : DiscMod D ⥤ AddCommGrpCat.{u} :=
  (hsConeFunctor I ⋙ homologyFunctor AddCommGrpCat.{u} i).copyObj
    (fun M => (homologyFunctor AddCommGrpCat.{u} i).obj (activeCone I M))
    (fun M => (homologyFunctor AddCommGrpCat.{u} i).mapIso (activeConeIso I M))

lemma activeConeH_obj (i : ℤ) (M : DiscMod D) :
    (activeConeH I i).obj M = (homologyFunctor AddCommGrpCat.{u} i).obj (activeCone I M) := rfl

lemma activeConeH_map (i : ℤ) {M M' : DiscMod D} (f : M ⟶ M') :
    (activeConeH I i).map f =
      (homologyFunctor AddCommGrpCat.{u} i).map (activeConeIso I M).inv ≫
        (homologyFunctor AddCommGrpCat.{u} i).map ((hsConeFunctor I).map f) ≫
          (homologyFunctor AddCommGrpCat.{u} i).map (activeConeIso I M').hom := rfl

/-- `hsConeFunctor I ⋙ H^i ≅ activeConeH I i`. -/
def activeConeHIso (i : ℤ) :
    hsConeFunctor I ⋙ homologyFunctor AddCommGrpCat.{u} i ≅ activeConeH I i :=
  Functor.isoCopyObj _ _ _

instance activeConeH_additive (i : ℤ) : (activeConeH I i).Additive :=
  Functor.additive_of_iso (activeConeHIso I i)

omit [HasDerivedCategory AddCommGrpCat.{u}] in
/-- An object `X` with `2 • 𝟙 X = 0` has all elements killed by `2`. -/
lemma two_nsmul_of_two_nsmul_id {X : AddCommGrpCat.{u}} (h : 2 • 𝟙 X = 0) (x : X) :
    2 • x = 0 := by
  have hx := congrArg (fun f => f.hom x) h
  simpa using hx

section Lambda

variable {Λ : Type v} [Ring Λ]

/-- The `Λ`-module structure on `H^i(activeCone I M)` induced by a ring map
`act : Λ → End M` (an action of `Λ` on `M` by `D`-endomorphisms). Not an instance. -/
@[instance_reducible]
def activeConeHModule (i : ℤ) (M : DiscMod D) (act : Λ →+* End M) :
    Module Λ ((activeConeH I i).obj M) where
  smul a x := ((activeConeH I i).map (act a).asHom).hom x
  one_smul x := by
    change ((activeConeH I i).map (act 1).asHom).hom x = x
    rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id]
    rfl
  mul_smul a b x := by
    change ((activeConeH I i).map (act (a * b)).asHom).hom x =
      ((activeConeH I i).map (act a).asHom).hom (((activeConeH I i).map (act b).asHom).hom x)
    rw [map_mul, End.mul_asHom, CategoryTheory.Functor.map_comp]
    rfl
  smul_zero a := map_zero _
  smul_add a x y := map_add _ x y
  add_smul a b x := by
    change ((activeConeH I i).map (act (a + b)).asHom).hom x =
      ((activeConeH I i).map (act a).asHom).hom x + ((activeConeH I i).map (act b).asHom).hom x
    rw [map_add, End.add_asHom, CategoryTheory.Functor.map_add, AddCommGrpCat.hom_add,
      AddMonoidHom.add_apply]
  zero_smul x := by
    change ((activeConeH I i).map (act 0).asHom).hom x = 0
    rw [map_zero, End.zero_asHom, CategoryTheory.Functor.map_zero, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply]

lemma activeConeHModule_smul (i : ℤ) (M : DiscMod D) (act : Λ →+* End M) (a : Λ)
    (x : (activeConeH I i).obj M) :
    @HSMul.hSMul Λ _ _ (@instHSMul Λ _ (activeConeHModule I i M act).toSMul) a x =
      ((activeConeH I i).map (act a).asHom).hom x := rfl

/-- A morphism `f : M ⟶ M'` commuting with the `Λ`-actions induces a `Λ`-linear map on
`H^i` of the local cones. -/
def activeConeHLinearMap (i : ℤ) {M M' : DiscMod D} (act : Λ →+* End M) (act' : Λ →+* End M')
    (f : M ⟶ M') (hf : ∀ a, (act a).asHom ≫ f = f ≫ (act' a).asHom) :
    @LinearMap Λ Λ _ _ (RingHom.id Λ) _ _ _ _ (activeConeHModule I i M act)
      (activeConeHModule I i M' act') :=
  @LinearMap.mk Λ Λ _ _ (RingHom.id Λ) _ _ _ _ (activeConeHModule I i M act)
    (activeConeHModule I i M' act') ((activeConeH I i).map f).hom.toAddHom (fun a x => by
      change ((activeConeH I i).map f).hom (((activeConeH I i).map (act a).asHom).hom x) =
        ((activeConeH I i).map (act' a).asHom).hom (((activeConeH I i).map f).hom x)
      rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hf a])

lemma activeConeHLinearMap_apply (i : ℤ) {M M' : DiscMod D} (act : Λ →+* End M)
    (act' : Λ →+* End M') (f : M ⟶ M') (hf : ∀ a, (act a).asHom ≫ f = f ≫ (act' a).asHom)
    (x : (activeConeH I i).obj M) :
    activeConeHLinearMap I i act act' f hf x = ((activeConeH I i).map f).hom x := rfl

end Lambda

end ZInQ.Contrib.K16LocalCone

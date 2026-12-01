import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohShapiro

/-!
# Continuous cohomology of injective discrete modules

For a compact topological group `G`, every injective object `N` of the category `DiscMod G` of
discrete `G`-modules has `H^{n+1}_cts(G, N) = 0`. PROVED:

* `topRepAction`, `discModOfTopRep`: a smooth discrete topological representation as a discrete
  `G`-module, and `discModOfTopRepInv`, the identity map back into `discModToTopRep`;
* `topRepHomOfAddMonoidHom`: a morphism of `TopRep ℤ G` from a continuous equivariant additive map;
* `discModCoind`, `discModCoindι`: the coinduced discrete module `C(G, N)` and the embedding
  `x ↦ const x`, a monomorphism (`discModCoindι_mono`);
* **`subsingleton_continuousCohomology_of_injective`**: `N` is a retract of `C(G, N)`, whose
  positive-degree cohomology vanishes by `subsingleton_continuousCohomology_coind₁`.

No local instances.
-/

noncomputable section

universe u

open CategoryTheory ZInQ.Contrib.HochschildSerre

namespace ZInQ.Manuscript.RC.Even.AppE

section Back

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The `G`-module in `Action AddCommGrpCat G` underlying a topological representation. -/
def topRepAction (X : TopRep.{u} ℤ G) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of X.V
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun x => X.ρ g x) fun a b => map_add (X.ρ g) a b))
      map_one' := by
        apply congrArg End.of
        ext x
        simp
      map_mul' := fun g h => by
        apply congrArg End.of
        ext x
        simp }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem topRepAction_ρ_apply (X : TopRep.{u} ℤ G) (g : G) (x : X.V) :
    ((topRepAction X).ρ g).asHom.hom x = X.ρ g x := rfl

/-- A smooth discrete topological representation, as a discrete `G`-module. -/
def discModOfTopRep (X : TopRep.{u} ℤ G) (hX : TauCeti.IsSmoothDiscrete ℤ X) : DiscMod G :=
  DiscMod.mk (topRepAction X) fun x => hX.stabilizer_isOpen x

/-- A morphism of `TopRep ℤ G` from a continuous `G`-equivariant additive map. The `ℤ`-module
structures of `A` and `B` are passed explicitly: every additive map is `ℤ`-linear for them. -/
def topRepHomOfAddMonoidHom {A B : TopRep.{u} ℤ G} (f : A.V →+ B.V) (hc : Continuous f)
    (hf : ∀ (g : G) (x : A.V), f (A.ρ g x) = B.ρ g (f x)) : A ⟶ B :=
  ConcreteCategory.ofHom (C := TopRep.{u} ℤ G)
    (@ContIntertwiningMap.mk ℤ G A.V B.V _ _ _ _ _ A.hV2 _ _ _ B.hV2 A.ρ B.ρ
      (@ContinuousLinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) A.V _ _ B.V _ _ A.hV2 B.hV2
        (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) A.V B.V _ _ A.hV2 B.hV2 f.toAddHom
          (fun m x => by
            change f (@HSMul.hSMul ℤ A.V A.V (@instHSMul ℤ A.V A.hV2.toSMul) m x) =
              @HSMul.hSMul ℤ B.V B.V (@instHSMul ℤ B.V B.hV2.toSMul) m (f x)
            exact (congrArg f (int_smul_eq_zsmul A.hV2 m x)).trans
              ((map_zsmul f m x).trans (int_smul_eq_zsmul B.hV2 m (f x)).symm)))
        hc)
      (fun g => DFunLike.ext _ _ fun x => hf g x))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem topRepHomOfAddMonoidHom_apply {A B : TopRep.{u} ℤ G} (f : A.V →+ B.V) (hc : Continuous f)
    (hf : ∀ (g : G) (x : A.V), f (A.ρ g x) = B.ρ g (f x)) (x : A.V) :
    (topRepHomOfAddMonoidHom f hc hf).hom x = f x := rfl

/-- The identification `X ⟶ (discModToTopRep G).obj (discModOfTopRep X hX)`, the identity on
elements. -/
def discModOfTopRepInv (X : TopRep.{u} ℤ G) (hX : TauCeti.IsSmoothDiscrete ℤ X) :
    X ⟶ (discModToTopRep G).obj (discModOfTopRep X hX) :=
  topRepHomOfAddMonoidHom (B := (discModToTopRep G).obj (discModOfTopRep X hX))
    (AddMonoidHom.id X.V)
    (by
      have := hX.discreteTopology
      exact continuous_of_discreteTopology)
    (fun _ _ => rfl)

end Back

section Injective

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The coinduced discrete module `C(G, N)` of a discrete `G`-module `N`. -/
def discModCoind (N : DiscMod G) : DiscMod G :=
  discModOfTopRep ((discModToTopRep G).obj N).coind₁
    (TauCeti.IsSmoothDiscrete.coind₁ (discModToTopRep_isSmoothDiscrete G N))

/-- The embedding `N ⟶ C(G, N)`, `x ↦ const x`. -/
def discModCoindι (N : DiscMod G) : N ⟶ discModCoind N :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun x => (ContinuousMap.const G x : C(G, ((discModToTopRep G).obj N).V)))
          fun _ _ => rfl)
      comm := fun g => by
        ext x
        rfl }

theorem discModCoindι_injective (N : DiscMod G) :
    Function.Injective (discModCoindι N).hom.hom.hom := fun _ _ h =>
  congrArg (fun F : C(G, ((discModToTopRep G).obj N).V) => F 1) h

theorem discModCoindι_mono (N : DiscMod G) : Mono (discModCoindι N) :=
  (DiscMod.ι G).mono_of_mono_map (mono_of_injective _ (discModCoindι_injective N))

/-- In `TopRep`, the embedding `X ⟶ X.coind₁` followed by the identification of `X.coind₁` with
the image of `discModCoind N` is the image of `discModCoindι N`. -/
theorem coind₁ι_comp_discModOfTopRepInv (N : DiscMod G) :
    TopRep.coind₁ι.app ((discModToTopRep G).obj N) ≫
        discModOfTopRepInv ((discModToTopRep G).obj N).coind₁
          (TauCeti.IsSmoothDiscrete.coind₁ (discModToTopRep_isSmoothDiscrete G N)) =
      (discModToTopRep G).map (discModCoindι N) := by
  apply TopRep.hom_ext
  ext x
  rfl

/-- **Continuous cohomology vanishes on injective discrete modules** (PROVED): for a compact `G`
and an injective object `N` of `DiscMod G`, `H^{n+1}_cts(G, N) = 0`. `N` is a retract of its
coinduced module `C(G, N)` (injectivity), whose positive-degree cohomology vanishes (Shapiro). -/
theorem subsingleton_continuousCohomology_of_injective (N : DiscMod G) [Injective N] (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) ((discModToTopRep G).obj N)) := by
  have hN := discModToTopRep_isSmoothDiscrete G N
  have := hN.discreteTopology
  have hm : Mono (discModCoindι N) := discModCoindι_mono N
  have hS := subsingleton_continuousCohomology_coind₁ ((discModToTopRep G).obj N) n
  set F := TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ G (n + 1)
  set a := TopRep.coind₁ι.app ((discModToTopRep G).obj N)
  set b := discModOfTopRepInv ((discModToTopRep G).obj N).coind₁
      (TauCeti.IsSmoothDiscrete.coind₁ hN) ≫
    (discModToTopRep G).map (@Injective.factorThru _ _ _ _ _ _ (𝟙 N) (discModCoindι N) hm)
  have h2 : (discModToTopRep G).map (discModCoindι N) ≫
      (discModToTopRep G).map (@Injective.factorThru _ _ _ _ _ _ (𝟙 N) (discModCoindι N) hm) =
        𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Injective.comp_factorThru, CategoryTheory.Functor.map_id]
  have hab : a ≫ b = 𝟙 _ :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (discModToTopRep G).map
        (@Injective.factorThru _ _ _ _ _ _ (𝟙 N) (discModCoindι N) hm))
        (coind₁ι_comp_discModOfTopRepInv N))).trans h2
  have hF : F.map a ≫ F.map b = 𝟙 _ := by rw [← F.map_comp, hab, F.map_id]
  refine ⟨fun x y => ?_⟩
  have hx : (F.map b).hom ((F.map a).hom x) = x := ConcreteCategory.congr_hom hF x
  have hy : (F.map b).hom ((F.map a).hom y) = y := ConcreteCategory.congr_hom hF y
  have hxy : (F.map a).hom x = (F.map a).hom y := @Subsingleton.elim _ hS _ _
  rw [← hx, ← hy]
  exact congrArg _ hxy

end Injective

end ZInQ.Manuscript.RC.Even.AppE

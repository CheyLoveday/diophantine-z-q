module

public import ZInQKernel.Contrib.OneProof.HochschildSerreTwistedCoefficients
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! # The coefficient-twist isomorphism, natural in both variables

Let `D` be a topological group, `I` a normal subgroup and `P` a discrete `D ⧸ I`-module whose
underlying group is a finite free `ℤ`-module (inflated to `D`, so `I` acts trivially). This
file constructs, by an explicit computation with injective resolutions,

  `subgroupCohTensIsoN I P q N : H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P`

as discrete `D ⧸ I`-modules, and proves it natural in **both** variables:

* in `N` (`subgroupCohTensIsoN_naturality`, the same shape as `subgroupCohTensIso_naturality`);
* in `P` (`subgroupCohTensIsoN_naturality_right`, and the elementwise form
  `subgroupCohTensIsoN_natural_right`), for every morphism `f : P' ⟶ P` of such modules,
  e.g. multiplication by a group element on a group ring, or the reduction map between two
  group rings;
* the action of `g ∈ D ⧸ I` corresponds to `ρ_W(g) ⊗ ρ_P(g)` (`subgroupCohTensIsoN_frob`).

Construction: for an injective resolution `N[0] → K`, the complex `K ⊗ P` is an injective
resolution of `N ⊗ P` (`− ⊗ P ≅ Hom(P^∨, −)` is exact and preserves injectives),
`(K ⊗ P)^I ≅ K^I ⊗ P` (`invTensIso`), and `H^q(K^I ⊗ P) ≅ H^q(K^I) ⊗ P` because `− ⊗ P` is
exact (`mapHomologyIsoC`). Every step is natural in `N` and in `P`. (Serre, *Galois Cohomology*,
I.2.6; Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I.6, II.4.)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TensorProduct DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology

namespace ZInQ.Contrib.TwistedCoefficients

section Model

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [EnoughInjectives 𝒜]

/-- An injective model of `N`: a complex of injectives in degrees `≥ 0` with a
quasi-isomorphism from `N[0]`. -/
structure InjModel (N : 𝒜) where
  /-- the complex -/
  K : CochainComplex 𝒜 ℤ
  isStrictlyGE : K.IsStrictlyGE 0
  injective : ∀ n, Injective (K.X n)
  /-- the augmentation -/
  ι : (CochainComplex.singleFunctor 𝒜 0).obj N ⟶ K
  quasiIso : QuasiIso ι

attribute [instance] InjModel.isStrictlyGE InjModel.injective InjModel.quasiIso

namespace InjModel

variable {N : 𝒜} (m : InjModel N)

/-- The complex as a bounded-below complex. -/
abbrev plus : CochainComplex.Plus 𝒜 := ⟨m.K, ⟨0, m.isStrictlyGE⟩⟩

/-- The complex as a bounded-below complex of injective objects. -/
def plusInj : CochainComplex.Plus (InjectiveObject 𝒜) :=
  ⟨HomologicalComplex.liftObjectProperty _ m.K m.injective, ⟨0, by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact m.isStrictlyGE⟩⟩

omit [HasDerivedCategory 𝒜] [EnoughInjectives 𝒜] in
lemma plusInj_map : (InjectiveObject.ι 𝒜).mapCochainComplexPlus.obj m.plusInj = m.plus := rfl

instance isIso_unit_plus (G : 𝒜 ⥤ ℬ) [G.Additive] :
    IsIso (G.rightDerivedFunctorPlusUnit.app m.plus) := by
  rw [← m.plusInj_map]
  infer_instance

/-- `N[0] ≅ K` in `D⁺`. -/
def singleIso : (Plus.singleFunctor 𝒜 0).obj N ≅ Plus.Q.obj m.plus :=
  Plus.ι.preimageIso ((Plus.singleFunctorιIso 𝒜 0).app N ≪≫
    (DerivedCategory.singleFunctorIsoCompQ 𝒜 0).app N ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map m.ι)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso (φ := m.ι)).2 inferInstance) ≪≫
    ((Plus.QCompιIso 𝒜).app m.plus).symm)

variable (G : 𝒜 ⥤ ℬ) [G.Additive]

/-- `RG(N[0]) ≅ G(K)` in `D(ℬ)`. -/
def derivedIso :
    Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj N)) ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj m.K) :=
  Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso m.singleIso ≪≫
      (asIso (G.rightDerivedFunctorPlusUnit.app m.plus)).symm) ≪≫
    (Plus.QCompιIso ℬ).app (G.mapCochainComplexPlus.obj m.plus)

/-- **`H^q(RG(N[0])) ≅ H^q(G(K))`** for an injective model `K` of `N`. -/
def homologyIso (q : ℤ) :
    (homologyFunctor ℬ q).obj (Plus.ι.obj (G.rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor 𝒜 0).obj N))) ≅ ((G.mapHomologicalComplex _).obj m.K).homology q :=
  (homologyFunctor ℬ q).mapIso (m.derivedIso G) ≪≫
    (DerivedCategory.homologyFunctorFactors ℬ q).app _

lemma homologyIso_hom (q : ℤ) : (m.homologyIso G q).hom = (homologyFunctor ℬ q).map
      (Plus.ι.map (G.rightDerivedFunctorPlus.map m.singleIso.hom ≫
        inv (G.rightDerivedFunctorPlusUnit.app m.plus)) ≫
        (Plus.QCompιIso ℬ).hom.app (G.mapCochainComplexPlus.obj m.plus)) ≫
      (DerivedCategory.homologyFunctorFactors ℬ q).hom.app
        ((G.mapHomologicalComplex _).obj m.K) := rfl

/-- The model given by an injective resolution. -/
def ofResolution (R : InjectiveResolution N) : InjModel N where
  K := R.cochainComplex
  isStrictlyGE := inferInstance
  injective := inferInstance
  ι := R.ι'
  quasiIso := inferInstance

end InjModel

/-- A morphism of injective models over `f : N ⟶ N'`. -/
structure InjModel.Hom {N N' : 𝒜} (m : InjModel N) (m' : InjModel N') (f : N ⟶ N') where
  /-- the chain map -/
  φ : m.K ⟶ m'.K
  comm : m.ι ≫ φ = (CochainComplex.singleFunctor 𝒜 0).map f ≫ m'.ι

namespace InjModel.Hom

variable {N N' : 𝒜} {m : InjModel N} {m' : InjModel N'} {f : N ⟶ N'} (h : m.Hom m' f)

/-- The map of bounded-below complexes. -/
abbrev plusMap : m.plus ⟶ m'.plus := ObjectProperty.homMk h.φ

omit [EnoughInjectives 𝒜] in
lemma singleIso_naturality :
    (Plus.singleFunctor 𝒜 0).map f ≫ m'.singleIso.hom = m.singleIso.hom ≫ Plus.Q.map h.plusMap := by
  apply Plus.ι.map_injective
  have h1 : Plus.ι.map ((Plus.singleFunctor 𝒜 0).map f) ≫
      (Plus.singleFunctorιIso 𝒜 0).hom.app N' =
      (Plus.singleFunctorιIso 𝒜 0).hom.app N ≫ (DerivedCategory.singleFunctor 𝒜 0).map f :=
    (Plus.singleFunctorιIso 𝒜 0).hom.naturality f
  have h2 : (DerivedCategory.singleFunctor 𝒜 0).map f ≫
      (DerivedCategory.singleFunctorIsoCompQ 𝒜 0).hom.app N' =
      (DerivedCategory.singleFunctorIsoCompQ 𝒜 0).hom.app N ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor 𝒜 0).map f) :=
    (DerivedCategory.singleFunctorIsoCompQ 𝒜 0).hom.naturality f
  have h3 : DerivedCategory.Q.map ((CochainComplex.singleFunctor 𝒜 0).map f) ≫
      DerivedCategory.Q.map m'.ι = DerivedCategory.Q.map m.ι ≫ DerivedCategory.Q.map h.φ := by
    rw [← Functor.map_comp, ← Functor.map_comp, h.comm]
  have h4 : DerivedCategory.Q.map h.φ ≫ (Plus.QCompιIso 𝒜).inv.app m'.plus =
      (Plus.QCompιIso 𝒜).inv.app m.plus ≫ Plus.ι.map (Plus.Q.map h.plusMap) :=
    (Plus.QCompιIso 𝒜).inv.naturality h.plusMap
  simp only [InjModel.singleIso, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2]
  change _ ≫ _ ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor 𝒜 0).map f) ≫
      DerivedCategory.Q.map m'.ι ≫ (Plus.QCompιIso 𝒜).inv.app m'.plus = _ ≫ _ ≫
      DerivedCategory.Q.map m.ι ≫ (Plus.QCompιIso 𝒜).inv.app m.plus ≫
        Plus.ι.map (Plus.Q.map h.plusMap)
  rw [reassoc_of% h3, h4]

variable (G : 𝒜 ⥤ ℬ) [G.Additive]

lemma unitInv_naturality :
    G.rightDerivedFunctorPlus.map (Plus.Q.map h.plusMap) ≫
        inv (G.rightDerivedFunctorPlusUnit.app m'.plus) =
      inv (G.rightDerivedFunctorPlusUnit.app m.plus) ≫
        Plus.Q.map (G.mapCochainComplexPlus.map h.plusMap) := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact (G.rightDerivedFunctorPlusUnit.naturality h.plusMap).symm

/-- **Naturality of `homologyIso`** along a morphism of models. -/
lemma homologyIso_naturality (q : ℤ) :
    (homologyFunctor ℬ q).map (Plus.ι.map (G.rightDerivedFunctorPlus.map
        ((Plus.singleFunctor 𝒜 0).map f))) ≫ (m'.homologyIso G q).hom =
      (m.homologyIso G q).hom ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map h.φ) q := by
  have hA := h.singleIso_naturality
  have hB := h.unitInv_naturality G
  have hC : Plus.ι.map (Plus.Q.map (G.mapCochainComplexPlus.map h.plusMap)) ≫
      (Plus.QCompιIso ℬ).hom.app (G.mapCochainComplexPlus.obj m'.plus) =
      (Plus.QCompιIso ℬ).hom.app (G.mapCochainComplexPlus.obj m.plus) ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex _).map h.φ) :=
    (Plus.QCompιIso ℬ).hom.naturality _
  have hD : (homologyFunctor ℬ q).map
        (DerivedCategory.Q.map ((G.mapHomologicalComplex _).map h.φ)) ≫
      (DerivedCategory.homologyFunctorFactors ℬ q).hom.app
        ((G.mapHomologicalComplex _).obj m'.K) =
      (DerivedCategory.homologyFunctorFactors ℬ q).hom.app
        ((G.mapHomologicalComplex _).obj m.K) ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map h.φ) q :=
    (DerivedCategory.homologyFunctorFactors ℬ q).hom.naturality _
  have hE : Plus.ι.map (G.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map f)) ≫
      (Plus.ι.map (G.rightDerivedFunctorPlus.map m'.singleIso.hom ≫
        inv (G.rightDerivedFunctorPlusUnit.app m'.plus)) ≫
        (Plus.QCompιIso ℬ).hom.app (G.mapCochainComplexPlus.obj m'.plus)) =
      (Plus.ι.map (G.rightDerivedFunctorPlus.map m.singleIso.hom ≫
        inv (G.rightDerivedFunctorPlusUnit.app m.plus)) ≫
        (Plus.QCompιIso ℬ).hom.app (G.mapCochainComplexPlus.obj m.plus)) ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex _).map h.φ) := by
    have hA' : Plus.ι.map (G.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map f)) ≫
        Plus.ι.map (G.rightDerivedFunctorPlus.map m'.singleIso.hom) =
        Plus.ι.map (G.rightDerivedFunctorPlus.map m.singleIso.hom) ≫
          Plus.ι.map (G.rightDerivedFunctorPlus.map (Plus.Q.map h.plusMap)) := by
      simp only [← Functor.map_comp, hA]
    have hB' : Plus.ι.map (G.rightDerivedFunctorPlus.map (Plus.Q.map h.plusMap)) ≫
        Plus.ι.map (inv (G.rightDerivedFunctorPlusUnit.app m'.plus)) =
        Plus.ι.map (inv (G.rightDerivedFunctorPlusUnit.app m.plus)) ≫
          Plus.ι.map (Plus.Q.map (G.mapCochainComplexPlus.map h.plusMap)) := by
      simp only [← Functor.map_comp, hB]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hA', reassoc_of% hB', hC]
  rw [InjModel.homologyIso_hom, InjModel.homologyIso_hom]
  erw [← Functor.map_comp_assoc, hE, Functor.map_comp, Category.assoc, hD, Category.assoc]
  exact (Category.assoc _ _ _).symm

/-- The morphism of models given by a morphism of injective resolutions. -/
def ofResolution {R : InjectiveResolution N} {R' : InjectiveResolution N'}
    (φ : InjectiveResolution.Hom R R' f) :
    (InjModel.ofResolution R).Hom (InjModel.ofResolution R') f :=
  ⟨φ.hom', InjectiveResolution.Hom.ι'_comp_hom' φ⟩

end InjModel.Hom

/-- The morphism of the standard injective resolutions induced by `f`. -/
def resolutionHom {N N' : 𝒜} (f : N ⟶ N') :
    InjectiveResolution.Hom (InjectiveResolution.of N) (InjectiveResolution.of N') f where
  hom := InjectiveResolution.desc f (InjectiveResolution.of N') (InjectiveResolution.of N)
  ι_f_zero_comp_hom_f_zero := by
    have := congrArg (fun g => HomologicalComplex.Hom.f g 0)
      (InjectiveResolution.desc_commutes f (InjectiveResolution.of N') (InjectiveResolution.of N))
    exact (HomologicalComplex.comp_f _ _ 0).symm.trans (this.trans (HomologicalComplex.comp_f _ _ 0))

end Model

section ExactHomology

variable {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞]

/-- For a homology-preserving functor `E`, `H^q(E L) ≅ E(H^q L)`. -/
def mapHomologyIsoC (E : ℬ ⥤ 𝒞) [E.PreservesZeroMorphisms] [E.PreservesHomology]
    (L : CochainComplex ℬ ℤ) (q : ℤ) :
    ((E.mapHomologicalComplex _).obj L).homology q ≅ E.obj (L.homology q) :=
  (L.sc q).mapHomologyIso E

/-- Naturality of `mapHomologyIsoC` in the complex. -/
lemma mapHomologyIsoC_naturality (E : ℬ ⥤ 𝒞) [E.PreservesZeroMorphisms] [E.PreservesHomology]
    {L L' : CochainComplex ℬ ℤ} (φ : L ⟶ L') (q : ℤ) :
    HomologicalComplex.homologyMap ((E.mapHomologicalComplex _).map φ) q ≫
        (mapHomologyIsoC E L' q).hom =
      (mapHomologyIsoC E L q).hom ≫ E.map (HomologicalComplex.homologyMap φ q) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor ℬ (ComplexShape.up ℤ) q).map φ) E

/-- Naturality of `mapHomologyIsoC` in the functor. -/
lemma mapHomologyIsoC_naturality_functor {E E' : ℬ ⥤ 𝒞} [E.PreservesZeroMorphisms]
    [E.PreservesHomology] [E'.PreservesZeroMorphisms] [E'.PreservesHomology] (τ : E ⟶ E')
    (L : CochainComplex ℬ ℤ) (q : ℤ) :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app L) q ≫
        (mapHomologyIsoC E' L q).hom =
      (mapHomologyIsoC E L q).hom ≫ τ.app (L.homology q) := by
  have h := (L.sc q).homologyMap_mapNatTrans τ
  change ShortComplex.homologyMap ((L.sc q).mapNatTrans τ) ≫ ((L.sc q).mapHomologyIso E').hom =
    ((L.sc q).mapHomologyIso E).hom ≫ τ.app (L.sc q).homology
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ExactHomology

section TensModel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : DiscMod G) [Module.Free ℤ X.obj.V] [Module.Finite ℤ X.obj.V]

instance tensFunctor_isLeftAdjoint : (tensFunctor X).IsLeftAdjoint :=
  (tensIhomAdjunction X).isLeftAdjoint

instance tensFunctor_preservesFiniteColimits : PreservesFiniteColimits (tensFunctor X) :=
  have := (tensIhomAdjunction X).leftAdjoint_preservesColimits.{0, 0}
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

instance tensFunctor_preservesFiniteLimits : PreservesFiniteLimits (tensFunctor X) :=
  preservesFiniteLimits_of_natIso (tensIsoIhomDual X).symm

lemma tensFunctor_injective (J : DiscMod G) (hJ : Injective J) :
    Injective ((tensFunctor X).obj J) :=
  Injective.of_iso ((tensIsoIhomDual X).app J).symm (ihomFunctor_injective (dualObj X) J hJ)

/-- The tensored model: `K ⊗ X` is an injective model of `N ⊗ X`. -/
def InjModel.tens {N : DiscMod G} (m : InjModel N) : InjModel ((tensFunctor X).obj N) where
  K := ((tensFunctor X).mapHomologicalComplex _).obj m.K
  isStrictlyGE := inferInstance
  injective n := tensFunctor_injective X _ (m.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (tensFunctor X) (ComplexShape.up ℤ) 0).inv.app N ≫
    ((tensFunctor X).mapHomologicalComplex _).map m.ι
  quasiIso := inferInstance

/-- The map `f ⊗ X` of tensored models over `f ⊗ X`. -/
def InjModel.Hom.tens {N N' : DiscMod G} {m : InjModel N} {m' : InjModel N'} {f : N ⟶ N'}
    (h : m.Hom m' f) : (m.tens X).Hom (m'.tens X) ((tensFunctor X).map f) where
  φ := ((tensFunctor X).mapHomologicalComplex _).map h.φ
  comm := by
    have h1 := (HomologicalComplex.singleMapHomologicalComplex (tensFunctor X)
      (ComplexShape.up ℤ) 0).inv.naturality f
    change ((HomologicalComplex.singleMapHomologicalComplex (tensFunctor X) (ComplexShape.up ℤ) 0).inv.app N ≫
      ((tensFunctor X).mapHomologicalComplex _).map m.ι) ≫
        ((tensFunctor X).mapHomologicalComplex _).map h.φ =
      (HomologicalComplex.single _ _ 0).map ((tensFunctor X).map f) ≫
        ((HomologicalComplex.singleMapHomologicalComplex (tensFunctor X) (ComplexShape.up ℤ) 0).inv.app N' ≫
          ((tensFunctor X).mapHomologicalComplex _).map m'.ι)
    rw [Category.assoc, ← Functor.map_comp, h.comm, Functor.map_comp, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact h1.symm

end TensModel

section TensRight

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map `M ⊗ f : M ⊗ X ⟶ M ⊗ Y` (`id ⊗ f`). -/
def tensMapR (M : DiscMod G) {X Y : DiscMod G} (f : X ⟶ Y) : tensObj M X ⟶ tensObj M Y :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (f.hom.hom.hom.toIntLinearMap.lTensor M.obj.V).toAddMonoidHom
      comm := fun g => tens_hom_ext (A := M.obj.V) (B := X.obj.V) (fun m x => by
        change (M.obj.ρ g).asHom.hom m ⊗ₜ f.hom.hom.hom ((X.obj.ρ g).asHom.hom x) =
          (M.obj.ρ g).asHom.hom m ⊗ₜ (Y.obj.ρ g).asHom.hom (f.hom.hom.hom x)
        rw [hom_ρ_apply f.hom g x]) }

lemma tensMapR_tmul (M : DiscMod G) {X Y : DiscMod G} (f : X ⟶ Y) (m : M.obj.V)
    (x : X.obj.V) : (tensMapR M f).hom.hom.hom (m ⊗ₜ x) = m ⊗ₜ f.hom.hom.hom x := rfl

lemma tensMapR_apply (M : DiscMod G) {X Y : DiscMod G} (f : X ⟶ Y)
    (t : M.obj.V ⊗[ℤ] X.obj.V) :
    (tensMapR M f).hom.hom.hom t =
      TensorProduct.map LinearMap.id f.hom.hom.hom.toIntLinearMap t := rfl

/-- `id ⊗ f` as a natural transformation `− ⊗ X ⟶ − ⊗ Y`. -/
def tensNatR {X Y : DiscMod G} (f : X ⟶ Y) : tensFunctor X ⟶ tensFunctor Y where
  app M := tensMapR M f
  naturality _ _ _ := tensObj_hom_ext (fun _ _ => rfl)

lemma tensNatR_app {X Y : DiscMod G} (f : X ⟶ Y) (M : DiscMod G) :
    (tensNatR f).app M = tensMapR M f := rfl

variable (X Y : DiscMod G) [Module.Free ℤ X.obj.V] [Module.Finite ℤ X.obj.V]
  [Module.Free ℤ Y.obj.V] [Module.Finite ℤ Y.obj.V]

/-- The map of tensored models along `f : X ⟶ Y`. -/
def InjModel.tensRight {N : DiscMod G} (m : InjModel N) (f : X ⟶ Y) :
    (m.tens X).Hom (m.tens Y) ((tensNatR f).app N) where
  φ := (NatTrans.mapHomologicalComplex (tensNatR f) _).app m.K
  comm := by
    have h2 : (NatTrans.mapHomologicalComplex (tensNatR f) (ComplexShape.up ℤ)).app
          ((CochainComplex.singleFunctor (DiscMod G) 0).obj N) ≫
        (HomologicalComplex.singleMapHomologicalComplex (tensFunctor Y) (ComplexShape.up ℤ) 0).hom.app N =
        (HomologicalComplex.singleMapHomologicalComplex (tensFunctor X) (ComplexShape.up ℤ) 0).hom.app N ≫
          (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map ((tensNatR f).app N) := by
      apply HomologicalComplex.to_single_hom_ext
      simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← (tensNatR f).naturality_assoc]
    have h1 : (HomologicalComplex.singleMapHomologicalComplex (tensFunctor X)
        (ComplexShape.up ℤ) 0).inv.app N ≫
        (NatTrans.mapHomologicalComplex (tensNatR f) (ComplexShape.up ℤ)).app
          ((CochainComplex.singleFunctor (DiscMod G) 0).obj N) =
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map ((tensNatR f).app N) ≫
          (HomologicalComplex.singleMapHomologicalComplex (tensFunctor Y)
            (ComplexShape.up ℤ) 0).inv.app N := by
      rw [← cancel_mono ((HomologicalComplex.singleMapHomologicalComplex (tensFunctor Y)
        (ComplexShape.up ℤ) 0).hom.app N)]
      simp only [Category.assoc, h2, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id _).symm
    change ((HomologicalComplex.singleMapHomologicalComplex (tensFunctor X) (ComplexShape.up ℤ) 0).inv.app N ≫
      ((tensFunctor X).mapHomologicalComplex _).map m.ι) ≫
        (NatTrans.mapHomologicalComplex (tensNatR f) _).app m.K =
      (HomologicalComplex.single _ _ 0).map ((tensNatR f).app N) ≫
        ((HomologicalComplex.singleMapHomologicalComplex (tensFunctor Y) (ComplexShape.up ℤ) 0).inv.app N ≫
          ((tensFunctor Y).mapHomologicalComplex _).map m.ι)
    rw [Category.assoc, (NatTrans.mapHomologicalComplex (tensNatR f) _).naturality m.ι,
      ← Category.assoc, h1, Category.assoc]

end TensRight

end ZInQ.Contrib.TwistedCoefficients

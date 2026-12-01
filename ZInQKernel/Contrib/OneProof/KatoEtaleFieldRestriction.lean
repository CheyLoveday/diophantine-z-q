module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGalois
public import ZInQKernel.Contrib.OneProof.KatoEtaleOrdinaryRestriction
public import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-! # The field package under a finite separable extension

Let `K ⊆ K' ⊆ Ω` be fields with `K'/K` finite separable, `Ω` separably closed and
separable over `K`. Write `ε : Spec K' ⟶ Spec K` and
`φ : Gal(Ω/K') →* Gal(Ω/K)` for the inclusion (restriction of scalars).

Main result: `etaleFRResIso`. Under the equivalences
`Sh((Spec K)_ét) ≌ Mod_{Gal(Ω/K)}` and `Sh((Spec K')_ét) ≌ Mod_{Gal(Ω/K')}` of the field
package, ordinary restriction of sheaves along `ε` corresponds to restriction of the
action along `φ`:
`E_K⁻¹ ⋙ ε⁻¹ ≅ res_φ ⋙ E_{K'}⁻¹`.

Proof: the sections of the left side over `X` étale over `Spec K'` are the
`Gal(Ω/K)`-equivariant maps from the `K`-geometric points of `X` to `M`; those of the
right side are the `Gal(Ω/K')`-equivariant maps from the `K'`-geometric points. The
`K'`-points are the `K`-points lying over the fixed embedding `K' ⊆ Ω`; every
`K`-point is a `Gal(Ω/K)`-translate of a `K'`-point (any `K`-embedding `K' → Ω` extends
to an automorphism of `Ω`), and an element of `Gal(Ω/K)` carrying a `K'`-point to a
`K'`-point fixes `K'`. Hence restriction of equivariant maps to `K'`-points is
bijective (`EtaleFRFiberData.restrictEquiv`, an abstract statement about points with
group actions).

Consequence: `etaleFRGlobalSectionsEquiv`, `Γ(Spec K', ε⁻¹ E_K⁻¹ M) ≃ M^{Gal(Ω/K')}`.
-/

@[expose] public noncomputable section

universe w u₁ v₁ u₂ v₂ u

open CategoryTheory AlgebraicGeometry Opposite ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Contrib.EtaleGaloisComparison

section Abstract

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'}
  {Φ : J.Point.{w}} {Φ' : J'.Point.{w}} {G G' : Type w} [Group G] [Group G']

/-- Comparison data between two points with group actions, along a functor
`P : C' ⥤ C` and a group homomorphism `φ : G' →* G`: an equivariant natural map
`ι : Φ'.fiber ⟶ P ⋙ Φ.fiber` such that every point of `Φ.fiber (P X)` is a
`G`-translate of a point in the image of `ι`, and an element of `G` carrying a point
of the image to a point of the image comes from `G'`. -/
structure EtaleFRFiberData (A : PointAction Φ G) (A' : PointAction Φ' G') (P : C' ⥤ C)
    (φ : G' →* G) where
  /-- the comparison of fibers -/
  ι : ∀ X : C', Φ'.fiber.obj X → Φ.fiber.obj (P.obj X)
  ι_naturality : ∀ {X Y : C'} (f : X ⟶ Y) (t : Φ'.fiber.obj X),
    ι Y (Φ'.fiber.map f t) = Φ.fiber.map (P.map f) (ι X t)
  ι_smul : ∀ (τ : G') (X : C') (t : Φ'.fiber.obj X), ι X (A'.smul τ t) = A.smul (φ τ) (ι X t)
  exists_smul_ι : ∀ (X : C') (s : Φ.fiber.obj (P.obj X)),
    ∃ (σ : G) (t : Φ'.fiber.obj X), A.smul σ (ι X t) = s
  exists_of_smul_ι_eq : ∀ (X : C') (σ : G) (t t' : Φ'.fiber.obj X),
    A.smul σ (ι X t) = ι X t' → ∃ τ : G', φ τ = σ ∧ A'.smul τ t = t'

namespace EtaleFRFiberData

variable {A : PointAction Φ G} {A' : PointAction Φ' G'} {P : C' ⥤ C} {φ : G' →* G}
  (D : EtaleFRFiberData A A' P φ) (M : Action AddCommGrpCat.{w} G)

/-- Restriction of `G`-equivariant maps along `ι`. -/
def restrictHom (X : C') :
    A.equivariantMaps M (P.obj X) →+
      A'.equivariantMaps ((Action.res AddCommGrpCat.{w} φ).obj M) X where
  toFun f := ⟨fun t => f.1 (D.ι X t), fun τ t => by
    change f.1 (D.ι X (A'.smul τ t)) = (M.ρ (φ τ)).asHom.hom (f.1 (D.ι X t))
    rw [D.ι_smul]
    exact f.2 (φ τ) (D.ι X t)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma restrictHom_apply (X : C') (f : A.equivariantMaps M (P.obj X)) (t : Φ'.fiber.obj X) :
    (D.restrictHom M X f).1 t = f.1 (D.ι X t) := rfl

theorem restrictHom_injective (X : C') : Function.Injective (D.restrictHom M X) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  funext s
  obtain ⟨σ, t, rfl⟩ := D.exists_smul_ι X s
  have h0 : f.1 (D.ι X t) = 0 :=
    congrArg (fun g : A'.equivariantMaps ((Action.res AddCommGrpCat.{w} φ).obj M) X => g.1 t) hf
  change f.1 (A.smul σ (D.ι X t)) = 0
  rw [f.2 σ, h0]
  exact map_zero _

theorem restrictHom_surjective (X : C') : Function.Surjective (D.restrictHom M X) := by
  intro g
  let gv : Φ'.fiber.obj X → M.V := g.1
  have hgv : ∀ (τ : G') (t : Φ'.fiber.obj X),
      gv (A'.smul τ t) = (M.ρ (φ τ)).asHom.hom (gv t) := g.2
  choose σ t hσt using D.exists_smul_ι X
  have key : ∀ (σ₁ σ₂ : G) (t₁ t₂ : Φ'.fiber.obj X),
      A.smul σ₁ (D.ι X t₁) = A.smul σ₂ (D.ι X t₂) →
      (M.ρ σ₁).asHom.hom (gv t₁) = (M.ρ σ₂).asHom.hom (gv t₂) := by
    intro σ₁ σ₂ t₁ t₂ h
    obtain ⟨τ, hτ, hτt⟩ := D.exists_of_smul_ι_eq X (σ₂⁻¹ * σ₁) t₁ t₂ (by
      rw [A.smul_mul, h, ← A.smul_mul, inv_mul_cancel, A.smul_one])
    have hg : gv t₂ = (M.ρ (σ₂⁻¹ * σ₁)).asHom.hom (gv t₁) := by
      rw [← hτt, ← hτ]
      exact hgv τ t₁
    rw [hg, ← rho_mul_apply, mul_inv_cancel_left]
  refine ⟨⟨fun s => (M.ρ (σ s)).asHom.hom (gv (t s)), fun ρ s => ?_⟩, ?_⟩
  · change (M.ρ (σ (A.smul ρ s))).asHom.hom (gv (t (A.smul ρ s))) =
      (M.ρ ρ).asHom.hom ((M.ρ (σ s)).asHom.hom (gv (t s)))
    rw [← rho_mul_apply]
    apply key
    rw [hσt, A.smul_mul, hσt]
  · apply Subtype.ext
    funext t₀
    change (M.ρ (σ (D.ι X t₀))).asHom.hom (gv (t (D.ι X t₀))) = gv t₀
    rw [key _ 1 _ t₀ (by rw [hσt, A.smul_one]), rho_one_apply]

/-- Restriction along `ι` is an isomorphism of groups of equivariant maps. -/
def restrictEquiv (X : C') :
    A.equivariantMaps M (P.obj X) ≃+
      A'.equivariantMaps ((Action.res AddCommGrpCat.{w} φ).obj M) X :=
  AddEquiv.ofBijective (D.restrictHom M X) ⟨D.restrictHom_injective M X, D.restrictHom_surjective M X⟩

/-- The presheaf of `G`-equivariant maps, restricted along `P`, is the presheaf of
`G'`-equivariant maps into the restricted module. -/
def presheafIso :
    P.op ⋙ A.invPresheaf M ≅ A'.invPresheaf ((Action.res AddCommGrpCat.{w} φ).obj M) :=
  NatIso.ofComponents (fun X => (D.restrictEquiv M X.unop).toAddCommGrpIso) (by
    intro X Y f
    ext ψ
    apply Subtype.ext
    funext t
    exact congrArg ψ.1 (D.ι_naturality f.unop t).symm)

end EtaleFRFiberData

end Abstract

section Field

variable (K K' Ω : Type u) [Field K] [Field K'] [Field Ω] [Algebra K K'] [Algebra K' Ω]
  [Algebra K Ω] [IsScalarTower K K' Ω]

/-- `Spec K' ⟶ Spec K` is étale for a finite separable extension. -/
scoped instance etaleFR_etale [FiniteDimensional K K'] [Algebra.IsSeparable K K'] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap K K'))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  have : Algebra.FormallyEtale K K' := Algebra.FormallyEtale.of_isSeparable K K'
  have : Algebra.FinitePresentation K K' :=
    (Algebra.FinitePresentation.of_finiteType (R := K) (A := K')).mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

/-- Separability of `Ω/K` gives separability of `K'/K`. -/
theorem etaleFR_isSeparable_bot [Algebra.IsSeparable K Ω] : Algebra.IsSeparable K K' :=
  Algebra.isSeparable_tower_bot_of_isSeparable K K' Ω

/-- Separability of `Ω/K` gives separability of `Ω/K'`. -/
theorem etaleFR_isSeparable_top [Algebra.IsSeparable K Ω] : Algebra.IsSeparable K' Ω :=
  Algebra.isSeparable_tower_top_of_isSeparable K K' Ω

/-- The geometric point of `Spec K'` lies over the geometric point of `Spec K`. -/
lemma etaleFR_geomPt_comp :
    geomPt K' Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) = geomPt K Ω := by
  rw [geomPt, geomPt, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

open IntermediateField in
/-- Restriction of scalars `Gal(Ω/K') →* Gal(Ω/K)` is continuous for the Krull
topologies. -/
theorem etaleFR_continuous_restrictScalarsHom [Algebra.IsAlgebraic K' Ω] :
    Continuous (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)) := by
  classical
  apply continuous_of_continuousAt_one (AlgEquiv.restrictScalarsHom K :
    (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω))
  rw [ContinuousAt, map_one]
  refine ((galGroupBasis K' Ω).nhds_one_hasBasis.tendsto_iff
    (galGroupBasis K Ω).nhds_one_hasBasis).mpr ?_
  rintro _ ⟨_, ⟨F, hF : FiniteDimensional _ _, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, ⟨adjoin K' (F : Set Ω), ?_, rfl⟩, rfl⟩, fun σ hσ x ↦ ?_⟩
  · suffices Algebra.EssFiniteType K' (adjoin K' (F : Set Ω)) by
      apply Algebra.finite_of_essFiniteType_of_isAlgebraic
    replace hF : Algebra.EssFiniteType K F := inferInstance
    rw [essFiniteType_iff] at hF ⊢
    obtain ⟨s, rfl⟩ := hF
    exact ⟨s, (adjoin_adjoin_right K' (s : Set Ω)).symm⟩
  · exact hσ ⟨x, subset_adjoin _ _ x.2⟩

/-- Restriction of a discrete `Gal(Ω/K)`-module to `Gal(Ω/K')`. -/
def etaleFRRes [Algebra.IsAlgebraic K' Ω] :
    DiscreteGMod (Ω ≃ₐ[K] Ω) ⥤ DiscreteGMod (Ω ≃ₐ[K'] Ω) :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ Action.res AddCommGrpCat.{u} (AlgEquiv.restrictScalarsHom K))
    (fun M x => (M.property x).preimage (etaleFR_continuous_restrictScalarsHom K K' Ω))

variable [IsSepClosed Ω] [FiniteDimensional K K'] [Algebra.IsSeparable K K']

variable {K K' Ω} in
/-- A `K'`-geometric point of `X` is a `K`-geometric point of `X` viewed over `Spec K`. -/
def etaleFRι (X : (Spec (.of K')).Etale) (t : Fib K' Ω X) :
    Fib K Ω ((etalePostcompose (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X) :=
  Over.homMk t.left ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap K K'))) (Over.w t)).trans
      (etaleFR_geomPt_comp K K' Ω)))

variable [Algebra.IsSeparable K Ω] [Algebra.IsSeparable K' Ω]

omit [Algebra.IsSeparable K' Ω] in
variable {K K' Ω} in
/-- Every `K`-geometric point of `X` is a `Gal(Ω/K)`-translate of a `K'`-geometric
point: the induced `K`-embedding `K' → Ω` extends to an automorphism of `Ω`. -/
theorem etaleFR_exists_galOver_comp_ι (X : (Spec (.of K')).Etale)
    (s : Fib K Ω ((etalePostcompose (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X)) :
    ∃ (σ : Ω ≃ₐ[K] Ω) (t : Fib K' Ω X), galOver σ ≫ etaleFRι X t = s := by
  have : IsSepClosure K Ω := ⟨inferInstance, inferInstance⟩
  have hs : s.left ≫ X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) = geomPt K Ω :=
    Over.w s
  set a : Spec (.of Ω) ⟶ Spec (.of K') := s.left ≫ X.hom with ha
  set α := Spec.preimage a with hα
  have hαa : Spec.map α = a := Spec.map_preimage _
  have hw : (Spec.map α ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) :
      Spec (.of Ω) ⟶ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [hαa, ha]
    exact (Category.assoc _ _ _).trans hs
  rw [← Spec.map_comp] at hw
  have hw' : α.hom.comp (algebraMap K K') = algebraMap K Ω :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hw)
  let αa : K' →ₐ[K] Ω :=
    { α.hom with
      commutes' := fun r => congrArg (fun f : K →+* Ω => f r) hw' }
  let ψ : Ω →ₐ[K] Ω := αa.liftNormal Ω
  let σ : Ω ≃ₐ[K] Ω := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  have hσ : ∀ x : K', σ (algebraMap K' Ω x) = α.hom x := fun x => αa.liftNormal_commutes Ω x
  have hσ' : ((σ⁻¹ : Ω ≃ₐ[K] Ω) : Ω →+* Ω).comp α.hom = algebraMap K' Ω := by
    ext x
    change σ⁻¹ (α.hom x) = algebraMap K' Ω x
    rw [← hσ x]
    exact σ.symm_apply_apply _
  have ht : (Spec.map (CommRingCat.ofHom ((σ⁻¹ : Ω ≃ₐ[K] Ω) : Ω →+* Ω)) ≫ s.left) ≫ X.hom =
      geomPt K' Ω := by
    refine (Category.assoc _ _ _).trans ?_
    change Spec.map (CommRingCat.ofHom ((σ⁻¹ : Ω ≃ₐ[K] Ω) : Ω →+* Ω)) ≫ a = geomPt K' Ω
    rw [← hαa, ← Spec.map_comp, geomPt]
    exact congrArg Spec.map (CommRingCat.hom_ext hσ')
  let t : Fib K' Ω X :=
    Over.homMk (Spec.map (CommRingCat.ofHom ((σ⁻¹ : Ω ≃ₐ[K] Ω) : Ω →+* Ω)) ≫ s.left) ht
  refine ⟨σ, t, ?_⟩
  have h1 : etaleFRι X t = galOver σ⁻¹ ≫ s := Over.OverMorphism.ext rfl
  rw [h1, ← Category.assoc, ← galOver_mul, mul_inv_cancel, galOver_one, Category.id_comp]

omit [IsSepClosed Ω] [Algebra.IsSeparable K Ω] [Algebra.IsSeparable K' Ω] in
variable {K K' Ω} in
/-- An element of `Gal(Ω/K)` carrying a `K'`-geometric point to a `K'`-geometric point
fixes `K'`. -/
theorem etaleFR_exists_of_galOver_comp_ι_eq (X : (Spec (.of K')).Etale) (σ : Ω ≃ₐ[K] Ω)
    (t t' : Fib K' Ω X) (h : galOver σ ≫ etaleFRι X t = etaleFRι X t') :
    ∃ τ : Ω ≃ₐ[K'] Ω, AlgEquiv.restrictScalarsHom K τ = σ ∧ galOver τ ≫ t = t' := by
  have h1 : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ t.left = t'.left :=
    congrArg CommaMorphism.left h
  have e1 : t.left ≫ X.hom = geomPt K' Ω := Over.w t
  have e2 : t'.left ≫ X.hom = geomPt K' Ω := Over.w t'
  have h2 : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ geomPt K' Ω = geomPt K' Ω := by
    calc _ = Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ t.left ≫ X.hom := by rw [e1]
      _ = t'.left ≫ X.hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ X.hom) h1)
      _ = _ := e2
  rw [geomPt, ← Spec.map_comp] at h2
  have h3 : (σ : Ω →+* Ω).comp (algebraMap K' Ω) = algebraMap K' Ω :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  let τ : Ω ≃ₐ[K'] Ω := AlgEquiv.ofRingEquiv (f := (σ : Ω ≃+* Ω))
    (fun x => congrArg (fun f : K' →+* Ω => f x) h3)
  exact ⟨τ, AlgEquiv.ext fun _ => rfl, Over.OverMorphism.ext h1⟩

/-- The comparison data for the geometric points of `Spec K'` and `Spec K`. -/
def etaleFRFiberData :
    EtaleFRFiberData (galAction K Ω) (galAction K' Ω)
      (etalePostcompose (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
      (AlgEquiv.restrictScalarsHom K) where
  ι := etaleFRι
  ι_naturality _ _ := Over.OverMorphism.ext rfl
  ι_smul _ _ _ := Over.OverMorphism.ext rfl
  exists_smul_ι X s := etaleFR_exists_galOver_comp_ι X s
  exists_of_smul_ι_eq X σ t t' h := etaleFR_exists_of_galOver_comp_ι_eq X σ t t' h

/-- **Field-level functoriality of the field package.** Under the equivalences
`Sh((Spec K)_ét) ≌ Mod_{Gal(Ω/K)}` and `Sh((Spec K')_ét) ≌ Mod_{Gal(Ω/K')}`, ordinary
restriction along `Spec K' ⟶ Spec K` corresponds to restriction of the action along
`Gal(Ω/K') ⊆ Gal(Ω/K)`. -/
def etaleFRResIso :
    (etaleSheafEquiv K Ω).inverse ⋙
        etaleOrdinaryRestriction (Spec.map (CommRingCat.ofHom (algebraMap K K'))) AddCommGrpCat.{u} ≅
      etaleFRRes K K' Ω ⋙ (etaleSheafEquiv K' Ω).inverse :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ ((etaleFRFiberData K K' Ω).presheafIso M.obj)) (by
      intro M N g
      apply ObjectProperty.hom_ext
      ext X ψ
      rfl)

/-- On sections over `X`, the isomorphism `etaleFRResIso` restricts a
`Gal(Ω/K)`-equivariant map to the `K'`-geometric points. -/
lemma etaleFRResIso_hom_app_apply (M : DiscreteGMod (Ω ≃ₐ[K] Ω)) (X : (Spec (.of K')).Etale)
    (f : (galAction K Ω).equivariantMaps M.obj
      ((etalePostcompose (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X))
    (t : Fib K' Ω X) :
    ((((etaleFRResIso K K' Ω).hom.app M).hom.app (op X)).hom f).1 t = f.1 (etaleFRι X t) :=
  rfl

/-- The stalk form of `etaleFRResIso`: the discrete `Gal(Ω/K')`-module attached to the
restriction of a sheaf is the restriction of the discrete `Gal(Ω/K)`-module attached
to the sheaf. -/
def etaleFRStalkIso :
    etaleOrdinaryRestriction (Spec.map (CommRingCat.ofHom (algebraMap K K'))) AddCommGrpCat.{u} ⋙
        (etaleSheafEquiv K' Ω).functor ≅
      (etaleSheafEquiv K Ω).functor ⋙ etaleFRRes K K' Ω :=
  Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (etaleSheafEquiv K Ω).unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (etaleFRResIso K K' Ω)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (etaleSheafEquiv K' Ω).counitIso) ≪≫
    Functor.isoWhiskerLeft _ (Functor.rightUnitor _)

omit [IsSepClosed Ω] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
  [Algebra.IsSeparable K Ω] in
/-- The invariants of the restricted module are the `Gal(Ω/K')`-invariants. -/
lemma etaleFR_mem_invariants_iff (M : DiscreteGMod (Ω ≃ₐ[K] Ω))
    (m : ((etaleFRRes K K' Ω).obj M).obj.V) :
    m ∈ invariants ((etaleFRRes K K' Ω).obj M).obj ⊤ ↔
      ∀ τ : Ω ≃ₐ[K'] Ω, (M.obj.ρ (AlgEquiv.restrictScalarsHom K τ)).asHom.hom m = m :=
  ⟨fun h τ => h τ (Subgroup.mem_top τ), fun h τ _ => h τ⟩

/-- **Global sections.** `Γ(Spec K', ε⁻¹ E_K⁻¹ M) ≃ M^{Gal(Ω/K')}`. -/
def etaleFRGlobalSectionsEquiv (M : DiscreteGMod (Ω ≃ₐ[K] Ω)) :
    ((etaleOrdinaryRestriction (Spec.map (CommRingCat.ofHom (algebraMap K K')))
        AddCommGrpCat.{u}).obj ((etaleSheafEquiv K Ω).inverse.obj M)).obj.obj (op (specK K')) ≃+
      invariants ((etaleFRRes K K' Ω).obj M).obj ⊤ :=
  (((sheafToPresheaf _ _).mapIso ((etaleFRResIso K K' Ω).app M)).app
      (op (specK K'))).addCommGroupIsoToAddEquiv.trans
    (((galAction K' Ω).evalEquiv (basePtK K' Ω)
      (fun t => ⟨1, ((galAction K' Ω).smul_one _).trans (eq_basePtK t).symm⟩)
      ((etaleFRRes K K' Ω).obj M).obj).trans
      (AddEquiv.addSubgroupCongr (by rw [fiberStab_basePtK])))

end Field

end ZInQ.Contrib.EtaleGaloisComparison

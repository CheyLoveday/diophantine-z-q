import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainProd

/-!
# The cohomology groups of the positive complex: coefficients, products and scalars

For a topological group `G`, a subgroup `H` and discrete coefficient modules, this file records
three generic facts about the cohomology of the positive complex `posComplex X H`, the fiber of
restriction from the continuous cochains of `G` to those of `H`.

* (A) `homologyPosComplexCongr`: a `G`-equivariant `R`-linear equivalence of coefficients induces
  isomorphisms of the cohomology of the positive complexes.
* (B) `homologyPosComplexProdLinearEquiv`, `homologyPosComplexProdAddEquiv`: the cohomology of the
  positive complex of `M₁ × M₂` is the product of those of `M₁` and `M₂`.
* (C) `posComplexRestrictScalarsIntIso`, `posComplexIntIso`: the positive complex over `R` with its
  scalars restricted to `ℤ` is the positive complex of the underlying `ℤ`-representation; hence
  `homologyPosComplexIntAddEquiv` and `homologyPosComplexRingAddEquiv`: the underlying abelian groups
  of the cohomology do not depend on the coefficient ring.
* (D) `Nat.card` forms of (B) and (C).

The coefficient maps on positive complexes (`posCoeffMap`) are the maps of mapping cones induced by
the coefficient maps on the continuous cochains of `G` and of `H`; they are functorial and additive.
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

/-! ### Generic lemmas on mapping cones and extensions -/

section Generic

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- PROVED: `mappingCone.map` depends only on the two components of the square. -/
theorem mappingCone_map_congr {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (h : φ₁ ≫ b = a ≫ φ₂) (h' : φ₁ ≫ b' = a' ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b h = CochainComplex.mappingCone.map φ₁ φ₂ a' b' h' := by
  subst ha hb
  rfl

/-- PROVED: `mappingCone.map` is additive in the square. -/
theorem mappingCone_map_add {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a a' : K₁ ⟶ K₂) (b b' : L₁ ⟶ L₂) (h : φ₁ ≫ b = a ≫ φ₂) (h' : φ₁ ≫ b' = a' ≫ φ₂)
    (h'' : φ₁ ≫ (b + b') = (a + a') ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ (a + a') (b + b') h'' =
      CochainComplex.mappingCone.map φ₁ φ₂ a b h + CochainComplex.mappingCone.map φ₁ φ₂ a' b' h' := by
  ext n
  simp [CochainComplex.mappingCone.ext_from_iff _ (n + 1) n rfl, CochainComplex.mappingCone.map]

/-- The isomorphism of mapping cones induced by a commutative square of isomorphisms. -/
noncomputable def mappingConeIsoOfSquare {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ≅ K₂) (b : L₁ ≅ L₂) (comm : φ₁ ≫ b.hom = a.hom ≫ φ₂) :
    CochainComplex.mappingCone φ₁ ≅ CochainComplex.mappingCone φ₂ where
  hom := CochainComplex.mappingCone.map φ₁ φ₂ a.hom b.hom comm
  inv := CochainComplex.mappingCone.map φ₂ φ₁ a.inv b.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, comm, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← CochainComplex.mappingCone.map_comp]
    exact (mappingCone_map_congr _ _ a.hom_inv_id b.hom_inv_id _ _).trans
      (CochainComplex.mappingCone.map_id φ₁)
  inv_hom_id := by
    rw [← CochainComplex.mappingCone.map_comp]
    exact (mappingCone_map_congr _ _ a.inv_hom_id b.inv_hom_id _ _).trans
      (CochainComplex.mappingCone.map_id φ₂)

end Generic

section Extend

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- The comparison, at an index of the extension, of `F` applied to an extended complex with the
extension of `F` applied to the complex. -/
noncomputable def extendXMapIso (K : HomologicalComplex C c) :
    ∀ o : Option ι, F.obj (HomologicalComplex.extend.X K o) ≅
      HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) o
  | some _ => F.mapIso (HomologicalComplex.extend.XIso K rfl) ≪≫
      (HomologicalComplex.extend.XIso ((F.mapHomologicalComplex c).obj K) rfl).symm
  | none => (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).iso
      (HomologicalComplex.extend.isZero_X _ rfl)

/-- PROVED: the comparison commutes with the differentials. -/
theorem extendXMapIso_hom_d (K : HomologicalComplex C c) :
    ∀ o₁ o₂ : Option ι, (extendXMapIso F K o₁).hom ≫
        HomologicalComplex.extend.d ((F.mapHomologicalComplex c).obj K) o₁ o₂ =
      F.map (HomologicalComplex.extend.d K o₁ o₂) ≫ (extendXMapIso F K o₂).hom
  | none, _ => (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).eq_of_src _ _
  | some _, none => (HomologicalComplex.extend.isZero_X _ rfl).eq_of_tgt _ _
  | some _, some _ => by
    rw [HomologicalComplex.extend.d_eq K rfl rfl,
      HomologicalComplex.extend.d_eq ((F.mapHomologicalComplex c).obj K) rfl rfl]
    simp only [extendXMapIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Functor.map_comp, Functor.mapHomologicalComplex_obj_d,
      Iso.inv_hom_id_map_assoc]

/-- PROVED: the comparison commutes with the maps induced on extensions. -/
theorem extendXMapIso_hom_mapX {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    ∀ o : Option ι, F.map (HomologicalComplex.extend.mapX φ o) ≫ (extendXMapIso F L o).hom =
      (extendXMapIso F K o).hom ≫
        HomologicalComplex.extend.mapX ((F.mapHomologicalComplex c).map φ) o
  | none => (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).eq_of_src _ _
  | some _ => by
    rw [HomologicalComplex.extend.mapX_some φ rfl,
      HomologicalComplex.extend.mapX_some ((F.mapHomologicalComplex c).map φ) rfl]
    simp only [extendXMapIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Functor.map_comp, Functor.mapHomologicalComplex_map_f,
      Iso.inv_hom_id_map_assoc]

/-- An additive functor commutes with the extension of complexes along an embedding. -/
noncomputable def mapExtendIso (K : HomologicalComplex C c) (e : c.Embedding c') :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (fun i' => extendXMapIso F K (e.r i'))
    (fun i' j' _ => extendXMapIso_hom_d F K (e.r i') (e.r j'))

/-- PROVED: `mapExtendIso` is natural. -/
theorem mapExtendIso_hom_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L)
    (e : c.Embedding c') :
    (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e) ≫ (mapExtendIso F L e).hom =
      (mapExtendIso F K e).hom ≫
        HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e := by
  ext i'
  exact extendXMapIso_hom_mapX F φ (e.r i')

/-- The extension of an isomorphism of complexes. -/
noncomputable def extendIsoOfIso {K L : HomologicalComplex C c} (α : K ≅ L) (e : c.Embedding c') :
    K.extend e ≅ L.extend e where
  hom := HomologicalComplex.extendMap α.hom e
  inv := HomologicalComplex.extendMap α.inv e
  hom_inv_id := by
    rw [← HomologicalComplex.extendMap_comp, α.hom_inv_id, HomologicalComplex.extendMap_id]
  inv_hom_id := by
    rw [← HomologicalComplex.extendMap_comp, α.inv_hom_id, HomologicalComplex.extendMap_id]

end Extend

/-! ### Coefficient maps on positive complexes -/

section CoeffMap

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The coefficient map on the `ℤ`-indexed continuous cochains attached to `f : X ⟶ Y`. -/
noncomputable def coeffCochainsZ {X Y : TopRep.{0} R K} (f : X ⟶ Y) : cochainsZ X ⟶ cochainsZ Y :=
  cochainsZMap (X := X) (ContinuousMonoidHom.id K) f

/-- PROVED: `coeffCochainsZ` preserves identities. -/
theorem coeffCochainsZ_id (X : TopRep.{0} R K) : coeffCochainsZ (𝟙 X) = 𝟙 (cochainsZ X) :=
  cochainsZMap_id X

/-- PROVED: `coeffCochainsZ` preserves composition. -/
theorem coeffCochainsZ_comp {X Y Z : TopRep.{0} R K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coeffCochainsZ (f ≫ g) = coeffCochainsZ f ≫ coeffCochainsZ g :=
  cochainsZMap_comp (ContinuousMonoidHom.id K) (ContinuousMonoidHom.id K) f g

/-- PROVED: forgetting the topology is additive on maps of complexes. -/
theorem forget₂_mapHomologicalComplex_map_add {ι : Type} {c : ComplexShape ι}
    {A B : HomologicalComplex (TopModuleCat.{0} R) c} (a b : A ⟶ B) :
    ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex c).map (a + b) =
      ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex c).map a +
        ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex c).map b := by
  ext n : 1
  exact forget₂_map_add (a.f n) (b.f n)

/-- PROVED: `coeffCochainsZ` is additive. -/
theorem coeffCochainsZ_add {X Y : TopRep.{0} R K} (f g : X ⟶ Y) :
    coeffCochainsZ (f + g) = coeffCochainsZ f + coeffCochainsZ g := by
  have h := congrArg (fun ψ => HomologicalComplex.extendMap
    (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)
    ComplexShape.embeddingUpNat) (cochainsMap_add (ContinuousMonoidHom.id K) (X := X) (Y := Y) f g)
  refine h.trans ?_
  rw [forget₂_mapHomologicalComplex_map_add, HomologicalComplex.extendMap_add]
  rfl

omit [TopologicalSpace K] [IsTopologicalGroup K] in
/-- PROVED: restriction along a homomorphism is additive on morphisms. -/
theorem resFunctor_map_add {G' : Type} [Group G'] (φ : K →* G') {X Y : TopRep.{0} R G'}
    (f g : X ⟶ Y) :
    (TopRep.resFunctor φ).map (f + g) = (TopRep.resFunctor φ).map f + (TopRep.resFunctor φ).map g :=
  TopRep.hom_ext (by ext x; rfl)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- PROVED: `cochainsZMap` only depends on the pair up to equality of the homomorphisms. -/
theorem cochainsZMap_congr {X : TopRep.{0} R G} {Y : TopRep.{0} R K} {φ ψ : K →ₜ* G} (h : φ = ψ)
    {f : TopRep.res (φ : K →* G) X ⟶ Y} {g : TopRep.res (ψ : K →* G) X ⟶ Y} (hfg : f ≍ g) :
    cochainsZMap φ f = cochainsZMap ψ g := by
  subst h
  rw [eq_of_heq hfg]

variable (H : Subgroup G)

/-- PROVED: restriction to `H` commutes with the coefficient maps on cochains. -/
theorem resMap_comp_coeffCochainsZ {X Y : TopRep.{0} R G} (f : X ⟶ Y) :
    resMap X H ≫ coeffCochainsZ ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map f) =
      coeffCochainsZ f ≫ resMap Y H := by
  have h₁ := cochainsZMap_comp (Y := TopRep.res (subgroupInclusion H : H →* G) X)
    (Z := TopRep.res (subgroupInclusion H : H →* G) Y) (subgroupInclusion H)
    (ContinuousMonoidHom.id H) (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X))
    ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map f)
  have h₂ := cochainsZMap_comp (Y := Y) (Z := TopRep.res (subgroupInclusion H : H →* G) Y)
    (ContinuousMonoidHom.id G) (subgroupInclusion H) f
    (𝟙 (TopRep.res (subgroupInclusion H : H →* G) Y))
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  exact cochainsZMap_congr (ContinuousMonoidHom.ext fun _ => rfl)
    (heq_of_eq (TopRep.hom_ext (by ext x; rfl)))

/-- The coefficient map on positive complexes attached to `f : X ⟶ Y`: the map of fibers induced
by the coefficient maps on the cochains of `G` and of `H`. -/
noncomputable def posCoeffMap {X Y : TopRep.{0} R G} (f : X ⟶ Y) :
    posComplex X H ⟶ posComplex Y H :=
  (shiftFunctor (CochainComplex (ModuleCat.{0} R) ℤ) (-1 : ℤ)).map
    (CochainComplex.mappingCone.map (resMap X H) (resMap Y H) (coeffCochainsZ f)
      (coeffCochainsZ ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map f))
      (resMap_comp_coeffCochainsZ H f))

/-- PROVED: `posCoeffMap` preserves identities. -/
theorem posCoeffMap_id (X : TopRep.{0} R G) : posCoeffMap H (𝟙 X) = 𝟙 (posComplex X H) := by
  refine (congrArg (shiftFunctor (CochainComplex (ModuleCat.{0} R) ℤ) (-1 : ℤ)).map
    ((mappingCone_map_congr _ _ (coeffCochainsZ_id X) ?_ _ _).trans
      (CochainComplex.mappingCone.map_id _))).trans (CategoryTheory.Functor.map_id _ _)
  rw [CategoryTheory.Functor.map_id]
  exact coeffCochainsZ_id _

/-- PROVED: `posCoeffMap` preserves composition. -/
theorem posCoeffMap_comp {X Y Z : TopRep.{0} R G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    posCoeffMap H (f ≫ g) = posCoeffMap H f ≫ posCoeffMap H g := by
  refine (congrArg (shiftFunctor (CochainComplex (ModuleCat.{0} R) ℤ) (-1 : ℤ)).map
    ((mappingCone_map_congr _ _ (coeffCochainsZ_comp f g) ?_ _ _).trans
      (CochainComplex.mappingCone.map_comp (resMap X H) (resMap Y H) (resMap Z H) _ _
        (resMap_comp_coeffCochainsZ H f) _ _ (resMap_comp_coeffCochainsZ H g)))).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  rw [CategoryTheory.Functor.map_comp]
  exact coeffCochainsZ_comp _ _

/-- PROVED: `posCoeffMap` is additive. -/
theorem posCoeffMap_add {X Y : TopRep.{0} R G} (f g : X ⟶ Y) :
    posCoeffMap H (f + g) = posCoeffMap H f + posCoeffMap H g := by
  have h : resMap X H ≫ (coeffCochainsZ ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map f) +
      coeffCochainsZ ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map g)) =
      (coeffCochainsZ f + coeffCochainsZ g) ≫ resMap Y H := by
    rw [Preadditive.comp_add, Preadditive.add_comp, resMap_comp_coeffCochainsZ,
      resMap_comp_coeffCochainsZ]
  refine (congrArg (shiftFunctor (CochainComplex (ModuleCat.{0} R) ℤ) (-1 : ℤ)).map
    ((mappingCone_map_congr _ _ (coeffCochainsZ_add f g) ?_ _ h).trans
      (mappingCone_map_add _ _ _ _ _ _ (resMap_comp_coeffCochainsZ H f)
        (resMap_comp_coeffCochainsZ H g) h))).trans
    ((shiftFunctor (CochainComplex (ModuleCat.{0} R) ℤ) (-1 : ℤ)).map_add)
  rw [resFunctor_map_add]
  exact coeffCochainsZ_add _ _

/-- PROVED: `posCoeffMap` sends zero to zero. -/
theorem posCoeffMap_zero (X Y : TopRep.{0} R G) : posCoeffMap H (0 : X ⟶ Y) = 0 := by
  have h := posCoeffMap_add H (0 : X ⟶ Y) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The isomorphism of positive complexes induced by an isomorphism of coefficients. -/
noncomputable def posComplexIsoOfIso {X Y : TopRep.{0} R G} (e : X ≅ Y) :
    posComplex X H ≅ posComplex Y H where
  hom := posCoeffMap H e.hom
  inv := posCoeffMap H e.inv
  hom_inv_id := by rw [← posCoeffMap_comp, e.hom_inv_id, posCoeffMap_id]
  inv_hom_id := by rw [← posCoeffMap_comp, e.inv_hom_id, posCoeffMap_id]

end CoeffMap

/-! ### (A) Transport along an equivalence of coefficients -/

section Congr

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M M' : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [DistribMulAction G M'] [SMulCommClass G R M'] [ContinuousSMul R M']
variable (H : Subgroup G)

/-- (A) A `G`-equivariant `R`-linear equivalence `e : M ≃ₗ[R] M'` induces isomorphisms
`Hⁱ(pos M) ≅ Hⁱ(pos M')`, built from the coefficient maps of `e` and `e.symm`. -/
noncomputable def homologyPosComplexCongr (e : M ≃ₗ[R] M') (he : ∀ (g : G) (m : M), e (g • m) = g • e m)
    (i : ℤ) :
    (posComplex (TauCeti.ofDiscreteModule R G M) H).homology i ≅
      (posComplex (TauCeti.ofDiscreteModule R G M') H).homology i :=
  HomologicalComplex.homologyMapIso (posComplexIsoOfIso H (TauCeti.ofDiscreteModuleIso e he)) i

end Congr

/-! ### (B) Products of coefficients -/

section Product

variable {R : Type} [Ring R] [TopologicalSpace R]

/-- A decomposition of a module as a biproduct, read as a linear equivalence with the product. -/
noncomputable def linearEquivProdOfDecomposition {A A₁ A₂ : ModuleCat.{0} R} (p₁ : A ⟶ A₁)
    (p₂ : A ⟶ A₂) (i₁ : A₁ ⟶ A) (i₂ : A₂ ⟶ A) (h₁ : i₁ ≫ p₁ = 𝟙 A₁) (h₂ : i₂ ≫ p₂ = 𝟙 A₂)
    (h₁₂ : i₁ ≫ p₂ = 0) (h₂₁ : i₂ ≫ p₁ = 0) (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 A) : A ≃ₗ[R] A₁ × A₂ where
  toFun x := (p₁.hom x, p₂.hom x)
  map_add' x y := by simp only [map_add, Prod.mk_add_mk]
  map_smul' r x := by simp only [map_smul, RingHom.id_apply, Prod.smul_mk]
  invFun y := i₁.hom y.1 + i₂.hom y.2
  left_inv x := by simpa using congrArg (fun φ => φ.hom x) h
  right_inv y := by
    obtain ⟨y₁, y₂⟩ := y
    have e₁ : p₁.hom (i₁.hom y₁) = y₁ := by simpa using congrArg (fun φ => φ.hom y₁) h₁
    have e₂ : p₂.hom (i₂.hom y₂) = y₂ := by simpa using congrArg (fun φ => φ.hom y₂) h₂
    have e₁₂ : p₂.hom (i₁.hom y₁) = 0 := by simpa using congrArg (fun φ => φ.hom y₁) h₁₂
    have e₂₁ : p₁.hom (i₂.hom y₂) = 0 := by simpa using congrArg (fun φ => φ.hom y₂) h₂₁
    simp [e₁, e₂, e₁₂, e₂₁]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M₁ M₂ : Type) [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁]
  [DiscreteTopology M₁] [DistribMulAction G M₁] [SMulCommClass G R M₁] [ContinuousSMul R M₁]
  [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
  [DistribMulAction G M₂] [SMulCommClass G R M₂] [ContinuousSMul R M₂]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- PROVED: `inl ≫ fst = 𝟙`. -/
theorem prodInl_comp_prodFst : prodInl (R := R) (G := G) M₁ M₂ ≫ prodFst M₁ M₂ = 𝟙 _ :=
  TopRep.hom_ext (by ext m; rfl)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- PROVED: `inr ≫ snd = 𝟙`. -/
theorem prodInr_comp_prodSnd : prodInr (R := R) (G := G) M₁ M₂ ≫ prodSnd M₁ M₂ = 𝟙 _ :=
  TopRep.hom_ext (by ext m; rfl)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- PROVED: `inl ≫ snd = 0`. -/
theorem prodInl_comp_prodSnd : prodInl (R := R) (G := G) M₁ M₂ ≫ prodSnd M₁ M₂ = 0 :=
  TopRep.hom_ext (by ext m; rfl)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- PROVED: `inr ≫ fst = 0`. -/
theorem prodInr_comp_prodFst : prodInr (R := R) (G := G) M₁ M₂ ≫ prodFst M₁ M₂ = 0 :=
  TopRep.hom_ext (by ext m; rfl)

variable (H : Subgroup G)

/-- (B) The cohomology of the positive complex of `M₁ × M₂` is the product of those of `M₁` and
`M₂`, as `R`-modules, through the projections and inclusions. -/
noncomputable def homologyPosComplexProdLinearEquiv (i : ℤ) :
    (posComplex (TauCeti.ofDiscreteModule R G (M₁ × M₂)) H).homology i ≃ₗ[R]
      (posComplex (TauCeti.ofDiscreteModule R G M₁) H).homology i ×
        (posComplex (TauCeti.ofDiscreteModule R G M₂) H).homology i :=
  linearEquivProdOfDecomposition
    (HomologicalComplex.homologyMap (posCoeffMap H (prodFst M₁ M₂)) i)
    (HomologicalComplex.homologyMap (posCoeffMap H (prodSnd M₁ M₂)) i)
    (HomologicalComplex.homologyMap (posCoeffMap H (prodInl M₁ M₂)) i)
    (HomologicalComplex.homologyMap (posCoeffMap H (prodInr M₁ M₂)) i)
    (by rw [← HomologicalComplex.homologyMap_comp, ← posCoeffMap_comp, prodInl_comp_prodFst,
      posCoeffMap_id, HomologicalComplex.homologyMap_id])
    (by rw [← HomologicalComplex.homologyMap_comp, ← posCoeffMap_comp, prodInr_comp_prodSnd,
      posCoeffMap_id, HomologicalComplex.homologyMap_id])
    (by rw [← HomologicalComplex.homologyMap_comp, ← posCoeffMap_comp, prodInl_comp_prodSnd,
      posCoeffMap_zero, HomologicalComplex.homologyMap_zero])
    (by rw [← HomologicalComplex.homologyMap_comp, ← posCoeffMap_comp, prodInr_comp_prodFst,
      posCoeffMap_zero, HomologicalComplex.homologyMap_zero])
    (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add, ← posCoeffMap_comp, ← posCoeffMap_comp,
      ← posCoeffMap_add, prod_decomposition, posCoeffMap_id, HomologicalComplex.homologyMap_id])

/-- (B) The cohomology of the positive complex of `M₁ × M₂` is the product of those of `M₁` and
`M₂`, as abelian groups. -/
noncomputable def homologyPosComplexProdAddEquiv (i : ℤ) :
    (posComplex (TauCeti.ofDiscreteModule R G (M₁ × M₂)) H).homology i ≃+
      (posComplex (TauCeti.ofDiscreteModule R G M₁) H).homology i ×
        (posComplex (TauCeti.ofDiscreteModule R G M₂) H).homology i :=
  (homologyPosComplexProdLinearEquiv M₁ M₂ H i).toAddEquiv

/-- (D) PROVED: cardinalities multiply over products of coefficients. -/
theorem natCard_homology_posComplex_prod (i : ℤ) :
    Nat.card ((posComplex (TauCeti.ofDiscreteModule R G (M₁ × M₂)) H).homology i) =
      Nat.card ((posComplex (TauCeti.ofDiscreteModule R G M₁) H).homology i) *
        Nat.card ((posComplex (TauCeti.ofDiscreteModule R G M₂) H).homology i) :=
  (Nat.card_congr (homologyPosComplexProdAddEquiv M₁ M₂ H i).toEquiv).trans (Nat.card_prod _ _)

end Product

/-! ### (C) The cohomology groups do not depend on the scalars -/

section Scalars

variable {R : Type} [Ring R] [TopologicalSpace R]

/-- For a topological `R`-module `A`, restricting the scalars of the underlying module to `ℤ` and
forgetting the topology of `A` read over `ℤ` give the same `ℤ`-module, by the identity of the
carrier. -/
noncomputable def forgetRestrictScalarsIntIso (A : TopModuleCat.{0} R) :
    (ModuleCat.restrictScalars (algebraMap ℤ R)).obj
        ((forget₂ (TopModuleCat R) (ModuleCat R)).obj A) ≅
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (TopModuleCat.restrictScalarsInt.obj A) where
  hom := @ModuleCat.ofHom ℤ _ A A _ (Module.compHom A (algebraMap ℤ R)) _ _
    (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) A A _ _ (Module.compHom A (algebraMap ℤ R)) _
      ⟨fun x => x, fun _ _ => rfl⟩ (fun n x => Int.cast_smul_eq_zsmul R n x))
  inv := @ModuleCat.ofHom ℤ _ A A _ _ _ (Module.compHom A (algebraMap ℤ R))
    (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) A A _ _ _ (Module.compHom A (algebraMap ℤ R))
      ⟨fun x => x, fun _ _ => rfl⟩ (fun n x => (Int.cast_smul_eq_zsmul R n x).symm))
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- PROVED: `forgetRestrictScalarsIntIso` is natural. -/
theorem forgetRestrictScalarsIntIso_hom_naturality {A B : TopModuleCat.{0} R} (f : A ⟶ B) :
    (ModuleCat.restrictScalars (algebraMap ℤ R)).map
        ((forget₂ (TopModuleCat R) (ModuleCat R)).map f) ≫ (forgetRestrictScalarsIntIso B).hom =
      (forgetRestrictScalarsIntIso A).hom ≫
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (TopModuleCat.restrictScalarsInt.map f) := by
  ext x
  rfl

/-- `forgetRestrictScalarsIntIso`, degreewise on a complex. -/
noncomputable def forgetRestrictScalarsIntComplexIso {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (TopModuleCat.{0} R) c) :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex c).obj
        (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex c).obj K) ≅
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex c).obj
        ((TopModuleCat.restrictScalarsInt.mapHomologicalComplex c).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => forgetRestrictScalarsIntIso (K.X n))
    (fun i j _ => (forgetRestrictScalarsIntIso_hom_naturality (K.d i j)).symm)

/-- PROVED: `forgetRestrictScalarsIntComplexIso` is natural. -/
theorem forgetRestrictScalarsIntComplexIso_hom_naturality {ι : Type} {c : ComplexShape ι}
    {K L : HomologicalComplex (TopModuleCat.{0} R) c} (φ : K ⟶ L) :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex c).map
        (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex c).map φ) ≫
        (forgetRestrictScalarsIntComplexIso L).hom =
      (forgetRestrictScalarsIntComplexIso K).hom ≫
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex c).map
          ((TopModuleCat.restrictScalarsInt.mapHomologicalComplex c).map φ) := by
  ext n : 1
  exact forgetRestrictScalarsIntIso_hom_naturality (φ.f n)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The `ℕ`-indexed cochains over `R` with scalars restricted to `ℤ` are the cochains of the
underlying `ℤ`-representation. -/
noncomputable def cochainsNRestrictScalarsIntIso (X : TopRep.{0} R G) :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).obj (cochainsN X) ≅
      cochainsN (TopRep.restrictScalarsInt.obj X) :=
  forgetRestrictScalarsIntComplexIso X.homogeneousCochains ≪≫
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).mapIso
      (TopRep.homogeneousCochainsRestrictScalarsIntIso X).symm

/-- The `ℤ`-indexed cochains over `R` with scalars restricted to `ℤ` are the cochains of the
underlying `ℤ`-representation. -/
noncomputable def cochainsZRestrictScalarsIntIso (X : TopRep.{0} R G) :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).obj (cochainsZ X) ≅
      cochainsZ (TopRep.restrictScalarsInt.obj X) :=
  mapExtendIso (ModuleCat.restrictScalars (algebraMap ℤ R)) (cochainsN X)
      ComplexShape.embeddingUpNat ≪≫
    extendIsoOfIso (cochainsNRestrictScalarsIntIso X) ComplexShape.embeddingUpNat

section Naturality

variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- PROVED: the identification of the resolutions over `ℤ` and over `R` commutes with the maps of
a compatible pair, on elements. -/
theorem resolutionXRestrictScalarsIntIso_hom_resolutionMap_apply_of_hom {X : TopRep.{0} R G}
    {Y : TopRep.{0} R G'} (φ : G' →ₜ* G) (f : TopRep.res (φ : G' →* G) X ⟶ Y) (i : ℕ)
    (x : (TopRep.resolutionX (TopRep.restrictScalarsInt.obj X) i).V) :
    (TopRep.resolutionXRestrictScalarsIntIso Y i).hom.hom
        ((ContinuousCohomology.resolutionMap φ
          (TopRep.resRestrictScalarsIntMap (φ : G' →* G) f) i).hom x) =
      (ContinuousCohomology.resolutionMap φ f i).hom
        ((TopRep.resolutionXRestrictScalarsIntIso X i).hom.hom x) := by
  induction i with
  | zero =>
    rw [TopRep.resolutionXRestrictScalarsIntIso_zero_hom_apply,
      TopRep.resolutionXRestrictScalarsIntIso_zero_hom_apply]
    exact TopRep.resRestrictScalarsIntMap_hom_apply (φ : G' →* G) f x
  | succ i ih =>
    refine ContinuousMap.ext fun h => ?_
    simp only [TopRep.resolutionXRestrictScalarsIntIso_succ, Iso.trans_hom,
      CategoryTheory.comp_apply, Functor.mapIso_hom, TopRep.hom_ofHom]
    rw [TopRep.coind₁RestrictScalarsIntIso_hom_apply, TopRep.coind₁RestrictScalarsIntIso_hom_apply]
    exact ih (x (φ h))

/-- PROVED: the identification of the homogeneous cochains over `ℤ` and over `R` commutes with
the cochain maps of a compatible pair. -/
theorem cochainsMap_comp_homogeneousCochainsRestrictScalarsIntIso_hom_of_hom
    {X : TopRep.{0} R G} {Y : TopRep.{0} R G'} (φ : G' →ₜ* G)
    (f : TopRep.res (φ : G' →* G) X ⟶ Y) :
    ContinuousCohomology.cochainsMap φ (TopRep.resRestrictScalarsIntMap (φ : G' →* G) f) ≫
        (TopRep.homogeneousCochainsRestrictScalarsIntIso Y).hom =
      (TopRep.homogeneousCochainsRestrictScalarsIntIso X).hom ≫
        (TopModuleCat.restrictScalarsInt.mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap φ f) := by
  ext i x
  apply Subtype.ext
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    CategoryTheory.comp_apply]
  rw [TopRep.coe_homogeneousCochainsRestrictScalarsIntIso_hom_f]
  change (TopRep.resolutionXRestrictScalarsIntIso Y (i + 1)).hom.hom
      ((ContinuousCohomology.resolutionMap φ
        (TopRep.resRestrictScalarsIntMap (φ : G' →* G) f) (i + 1)).hom x.1) =
    (ContinuousCohomology.resolutionMap φ f (i + 1)).hom
      ((TopRep.homogeneousCochainsRestrictScalarsIntIso X).hom.f i x).1
  exact (resolutionXRestrictScalarsIntIso_hom_resolutionMap_apply_of_hom φ f (i + 1) x.1).trans
    (congrArg (fun z : (TopRep.resolutionX X (i + 1)).V =>
        (ContinuousCohomology.resolutionMap φ f (i + 1)).hom z)
      (TopRep.coe_homogeneousCochainsRestrictScalarsIntIso_hom_f X i x).symm)

end Naturality

variable (M : Type) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
variable (H : Subgroup G)

/-- PROVED: `cochainsZMap` is the extension of the map of `ℕ`-indexed cochains. -/
theorem cochainsZMap_eq_extendMap_grp {S : Type} [Ring S] [TopologicalSpace S] {G' : Type} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {X : TopRep.{0} S G} {Y : TopRep.{0} S G'}
    (φ : G' →ₜ* G) (f : TopRep.res (φ : G' →* G) X ⟶ Y) :
    cochainsZMap φ f = HomologicalComplex.extendMap
      (((forget₂ (TopModuleCat S) (ModuleCat S)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap φ f)) ComplexShape.embeddingUpNat :=
  rfl

/-- PROVED: `resMap` is the extension of the restriction of the `ℕ`-indexed cochains. -/
theorem resMap_eq (X : TopRep.{0} R G) :
    resMap X H = HomologicalComplex.extendMap
      (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap (subgroupInclusion H)
          (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X)))) ComplexShape.embeddingUpNat :=
  rfl

/-- PROVED: the comparison of the `ℕ`-indexed cochains commutes with restriction to `H`. -/
theorem cochainsNRestrictScalarsIntIso_comm (X : TopRep.{0} R G) :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).map
        (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap (subgroupInclusion H)
            (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X)))) ≫
        (cochainsNRestrictScalarsIntIso (TopRep.res (subgroupInclusion H : H →* G) X)).hom =
      (cochainsNRestrictScalarsIntIso X).hom ≫
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap (subgroupInclusion H)
            (TopRep.resRestrictScalarsIntMap (subgroupInclusion H : H →* G)
              (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X)))) := by
  have key : (TopModuleCat.restrictScalarsInt.mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap (subgroupInclusion H)
          (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X))) ≫
        (TopRep.homogeneousCochainsRestrictScalarsIntIso
          (TopRep.res (subgroupInclusion H : H →* G) X)).inv =
      (TopRep.homogeneousCochainsRestrictScalarsIntIso X).inv ≫
        ContinuousCohomology.cochainsMap (subgroupInclusion H)
          (TopRep.resRestrictScalarsIntMap (subgroupInclusion H : H →* G)
            (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X))) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (cochainsMap_comp_homogeneousCochainsRestrictScalarsIntIso_hom_of_hom
      (subgroupInclusion H) (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X))).symm
  have nat := forgetRestrictScalarsIntComplexIso_hom_naturality
    (ContinuousCohomology.cochainsMap (subgroupInclusion H)
      (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X)))
  simp only [cochainsNRestrictScalarsIntIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% nat, ← Functor.map_comp, key, Functor.map_comp]

/-- PROVED: the comparison of the `ℤ`-indexed cochains commutes with restriction to `H`. -/
theorem resMap_comp_cochainsZRestrictScalarsIntIso_hom (X : TopRep.{0} R G) :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).map (resMap X H) ≫
        (cochainsZRestrictScalarsIntIso (TopRep.res (subgroupInclusion H : H →* G) X)).hom =
      (cochainsZRestrictScalarsIntIso X).hom ≫
        cochainsZMap (subgroupInclusion H) (TopRep.resRestrictScalarsIntMap
          (subgroupInclusion H : H →* G) (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X))) := by
  rw [resMap_eq H X, cochainsZMap_eq_extendMap_grp]
  simp only [cochainsZRestrictScalarsIntIso, Iso.trans_hom, extendIsoOfIso, Category.assoc]
  rw [← Category.assoc, mapExtendIso_hom_naturality, Category.assoc,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    cochainsNRestrictScalarsIntIso_comm]

/-- (C) The positive complex over `R`, with its scalars restricted to `ℤ`, is the positive complex of
the underlying `ℤ`-representation `TopRep.restrictScalarsInt.obj X`. -/
noncomputable def posComplexRestrictScalarsIntIso (X : TopRep.{0} R G) :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).obj (posComplex X H) ≅
      posComplex (TopRep.restrictScalarsInt.obj X) H :=
  (Functor.commShiftIso ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex
      (ComplexShape.up ℤ)) (-1 : ℤ)).app (CochainComplex.mappingCone (resMap X H)) ≪≫
    (shiftFunctor (CochainComplex (ModuleCat.{0} ℤ) ℤ) (-1 : ℤ)).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso (resMap X H)
          (ModuleCat.restrictScalars (algebraMap ℤ R)) ≪≫
        mappingConeIsoOfSquare _ (cochainsZMap (subgroupInclusion H)
            (TopRep.resRestrictScalarsIntMap (subgroupInclusion H : H →* G)
              (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X))))
          (cochainsZRestrictScalarsIntIso X)
          (cochainsZRestrictScalarsIntIso (TopRep.res (subgroupInclusion H : H →* G) X))
          (resMap_comp_cochainsZRestrictScalarsIntIso_hom H X))

/-- (C) For a discrete `M`, the positive complex over `R` with its scalars restricted to `ℤ` is the
positive complex of `M` with its canonical `ℤ`-module structure. -/
noncomputable def posComplexIntIso :
    ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).obj
        (posComplex (TauCeti.ofDiscreteModule R G M) H) ≅
      posComplex (TauCeti.ofDiscreteModule ℤ G M) H :=
  posComplexRestrictScalarsIntIso H (TauCeti.ofDiscreteModule R G M)

/-- (C) The underlying abelian groups of the cohomology of the positive complex over `R` and over
`ℤ` agree. -/
noncomputable def homologyPosComplexIntAddEquiv (i : ℤ) :
    (posComplex (TauCeti.ofDiscreteModule R G M) H).homology i ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ G M) H).homology i :=
  ((((posComplex (TauCeti.ofDiscreteModule R G M) H).sc i).mapHomologyIso
      (ModuleCat.restrictScalars (algebraMap ℤ R))).symm ≪≫
    HomologicalComplex.homologyMapIso (posComplexIntIso M H) i).toLinearEquiv.toAddEquiv

/-- (D) PROVED: the cohomology of the positive complex has the same cardinality over `R` and over
`ℤ`. -/
theorem natCard_homology_posComplex_int (i : ℤ) :
    Nat.card ((posComplex (TauCeti.ofDiscreteModule R G M) H).homology i) =
      Nat.card ((posComplex (TauCeti.ofDiscreteModule ℤ G M) H).homology i) :=
  Nat.card_congr (homologyPosComplexIntAddEquiv M H i).toEquiv

end Scalars

section Rings

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]
variable (H : Subgroup G)

/-- (C) For two rings acting on the same discrete `G`-module `M`, the underlying abelian groups of
the cohomology of the positive complexes agree: the composite through `ℤ`. -/
noncomputable def homologyPosComplexRingAddEquiv (R R' : Type) [Ring R] [TopologicalSpace R]
    [Module R M] [SMulCommClass G R M] [ContinuousSMul R M] [Ring R'] [TopologicalSpace R']
    [Module R' M] [SMulCommClass G R' M] [ContinuousSMul R' M] (i : ℤ) :
    (posComplex (TauCeti.ofDiscreteModule R G M) H).homology i ≃+
      (posComplex (TauCeti.ofDiscreteModule R' G M) H).homology i :=
  (homologyPosComplexIntAddEquiv (R := R) M H i).trans
    (homologyPosComplexIntAddEquiv (R := R') M H i).symm

/-- (D) PROVED: the cohomology of the positive complex has the same cardinality over any two
rings acting on `M`. -/
theorem natCard_homology_posComplex_ring (R R' : Type) [Ring R] [TopologicalSpace R]
    [Module R M] [SMulCommClass G R M] [ContinuousSMul R M] [Ring R'] [TopologicalSpace R']
    [Module R' M] [SMulCommClass G R' M] [ContinuousSMul R' M] (i : ℤ) :
    Nat.card ((posComplex (TauCeti.ofDiscreteModule R G M) H).homology i) =
      Nat.card ((posComplex (TauCeti.ofDiscreteModule R' G M) H).homology i) :=
  Nat.card_congr (homologyPosComplexRingAddEquiv M H R R' i).toEquiv

end Rings

end ZInQ.Manuscript.RC.Even.AppE

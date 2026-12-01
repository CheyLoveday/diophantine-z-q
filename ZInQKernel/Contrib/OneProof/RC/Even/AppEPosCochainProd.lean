import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex

/-!
# The positive complex of a product of coefficients

The coefficient maps on continuous cohomology are additive (`coeffMap_add`). Hence, for discrete
modules `M₁`, `M₂`, the inclusions and projections of `M₁ × M₂` exhibit `H^q(G, M₁ × M₂)` and
`H^q(H, M₁ × M₂)` as biproduct-type decompositions compatible with restriction. Restriction is
then surjective (injective) for `M₁ × M₂` as soon as it is for `M₁` and `M₂`, and by the long
exact sequence of the positive complex, `H^i` of the positive complex of `M₁ × M₂` vanishes when it
vanishes for `M₁` and `M₂` (`isZero_homology_posComplex_prod`).
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

universe u v

/-! ### Additivity of the coefficient maps -/

section Additive

variable {R : Type u} [Ring R] [TopologicalSpace R]
variable {G K : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group K]
  [TopologicalSpace K] [IsTopologicalGroup K]

/-- PROVED: the resolution maps are additive in the coefficient map. -/
theorem resolutionMap_add_apply (φ : K →ₜ* G) {X : TopRep.{v} R G} {Y : TopRep.{v} R K}
    (f g : TopRep.res (φ : K →* G) X ⟶ Y) :
    ∀ (n : ℕ) (w : (X.resolutionX n).V),
      (ContinuousCohomology.resolutionMap φ (f + g) n).hom w =
        (ContinuousCohomology.resolutionMap φ f n).hom w +
          (ContinuousCohomology.resolutionMap φ g n).hom w
  | 0 => fun _ => rfl
  | n + 1 => fun F => by
    refine ContinuousMap.ext fun x => ?_
    rw [ContinuousCohomology.resolutionMap_succ, ContinuousCohomology.resolutionMap_succ,
      ContinuousCohomology.resolutionMap_succ]
    change (ContRepresentation.coind₁ResMap φ
        (ContinuousCohomology.resolutionMap φ (f + g) n).hom F : C(K, _)) x =
      (ContRepresentation.coind₁ResMap φ (ContinuousCohomology.resolutionMap φ f n).hom F :
        C(K, _)) x +
      (ContRepresentation.coind₁ResMap φ (ContinuousCohomology.resolutionMap φ g n).hom F :
        C(K, _)) x
    rw [ContRepresentation.coind₁ResMap_apply, ContRepresentation.coind₁ResMap_apply,
      ContRepresentation.coind₁ResMap_apply]
    exact resolutionMap_add_apply φ f g n (F (φ x))

/-- PROVED: the cochain maps are additive in the coefficient map. -/
theorem cochainsMap_add (φ : K →ₜ* G) {X : TopRep.{v} R G} {Y : TopRep.{v} R K}
    (f g : TopRep.res (φ : K →* G) X ⟶ Y) :
    ContinuousCohomology.cochainsMap φ (f + g) =
      ContinuousCohomology.cochainsMap φ f + ContinuousCohomology.cochainsMap φ g := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext F
  apply Subtype.ext
  change (ContinuousCohomology.resolutionMap φ (f + g) (n + 1)).hom F.1 =
    (ContinuousCohomology.resolutionMap φ f (n + 1)).hom F.1 +
      (ContinuousCohomology.resolutionMap φ g (n + 1)).hom F.1
  exact resolutionMap_add_apply φ f g (n + 1) F.1

/-- PROVED: the coefficient maps on continuous cohomology are additive. -/
theorem coeffMap_add {X Y : TopRep.{v} R G} (f g : X ⟶ Y) (n : ℕ) :
    TauCeti.ContinuousCohomology.coeffMap (f + g) n =
      TauCeti.ContinuousCohomology.coeffMap f n + TauCeti.ContinuousCohomology.coeffMap g n := by
  rw [TauCeti.ContinuousCohomology.coeffMap_def, TauCeti.ContinuousCohomology.coeffMap_def,
    TauCeti.ContinuousCohomology.coeffMap_def]
  exact (congrArg (fun ψ => HomologicalComplex.homologyMap ψ n)
    (cochainsMap_add (ContinuousMonoidHom.id G) f g)).trans
      (HomologicalComplex.homologyMap_add _ _ n)

omit [IsTopologicalGroup G] in
/-- PROVED: the forgetful functor `TopModuleCat R ⥤ ModuleCat R` is additive on morphisms. -/
theorem forget₂_map_add {A B : TopModuleCat R} (a b : A ⟶ B) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map (a + b) =
      (forget₂ (TopModuleCat R) (ModuleCat R)).map a +
        (forget₂ (TopModuleCat R) (ModuleCat R)).map b :=
  rfl

end Additive

/-! ### Epimorphisms and monomorphisms through a decomposition -/

section Decomposition

variable {C : Type*} [Category C] [Preadditive C] {A B A₁ A₂ B₁ B₂ : C}

/-- PROVED: if `𝟙_B` factors through `B₁` and `B₂` compatibly with `r`, then `r` is an
epimorphism as soon as `r₁` and `r₂` are. -/
theorem epi_of_decomposition (r : A ⟶ B) (r₁ : A₁ ⟶ B₁) (r₂ : A₂ ⟶ B₂) (s₁ : A₁ ⟶ A)
    (s₂ : A₂ ⟶ A) (s'₁ : B₁ ⟶ B) (s'₂ : B₂ ⟶ B) (t'₁ : B ⟶ B₁) (t'₂ : B ⟶ B₂)
    (hB : t'₁ ≫ s'₁ + t'₂ ≫ s'₂ = 𝟙 B) (h₁ : s₁ ≫ r = r₁ ≫ s'₁) (h₂ : s₂ ≫ r = r₂ ≫ s'₂)
    [Epi r₁] [Epi r₂] : Epi r := by
  constructor
  intro Z g h hgh
  have e₁ : s'₁ ≫ g = s'₁ ≫ h := (cancel_epi r₁).1 (by
    rw [← Category.assoc, ← h₁, Category.assoc, hgh, ← Category.assoc, h₁, Category.assoc])
  have e₂ : s'₂ ≫ g = s'₂ ≫ h := (cancel_epi r₂).1 (by
    rw [← Category.assoc, ← h₂, Category.assoc, hgh, ← Category.assoc, h₂, Category.assoc])
  rw [← Category.id_comp g, ← Category.id_comp h, ← hB, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, e₁, e₂]

/-- PROVED: if `𝟙_A` factors through `A₁` and `A₂` compatibly with `r`, then `r` is a
monomorphism as soon as `r₁` and `r₂` are. -/
theorem mono_of_decomposition (r : A ⟶ B) (r₁ : A₁ ⟶ B₁) (r₂ : A₂ ⟶ B₂) (t₁ : A ⟶ A₁)
    (t₂ : A ⟶ A₂) (s₁ : A₁ ⟶ A) (s₂ : A₂ ⟶ A) (t'₁ : B ⟶ B₁) (t'₂ : B ⟶ B₂)
    (hA : t₁ ≫ s₁ + t₂ ≫ s₂ = 𝟙 A) (h₁ : r ≫ t'₁ = t₁ ≫ r₁) (h₂ : r ≫ t'₂ = t₂ ≫ r₂)
    [Mono r₁] [Mono r₂] : Mono r := by
  constructor
  intro Z g h hgh
  have e₁ : g ≫ t₁ = h ≫ t₁ := (cancel_mono r₁).1 (by
    rw [Category.assoc, ← h₁, ← Category.assoc, hgh, Category.assoc, h₁, ← Category.assoc])
  have e₂ : g ≫ t₂ = h ≫ t₂ := (cancel_mono r₂).1 (by
    rw [Category.assoc, ← h₂, ← Category.assoc, hgh, Category.assoc, h₂, ← Category.assoc])
  rw [← Category.comp_id g, ← Category.comp_id h, ← hA, Preadditive.comp_add,
    Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, e₁, e₂]

end Decomposition

/-! ### Products of coefficients -/

section Product

variable {R : Type u} [Ring R] [TopologicalSpace R]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁]
  [DiscreteTopology M₁] [DistribMulAction G M₁] [SMulCommClass G R M₁] [ContinuousSMul R M₁]
  [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
  [DistribMulAction G M₂] [SMulCommClass G R M₂] [ContinuousSMul R M₂]

/-- The inclusion of the first factor, as a morphism of representations. -/
noncomputable def prodInl :
    TauCeti.ofDiscreteModule R G M₁ ⟶ TauCeti.ofDiscreteModule R G (M₁ × M₂) :=
  TauCeti.ofDiscreteModuleMap (LinearMap.inl R M₁ M₂) fun g _ => Prod.ext rfl (smul_zero g).symm

/-- The inclusion of the second factor, as a morphism of representations. -/
noncomputable def prodInr :
    TauCeti.ofDiscreteModule R G M₂ ⟶ TauCeti.ofDiscreteModule R G (M₁ × M₂) :=
  TauCeti.ofDiscreteModuleMap (LinearMap.inr R M₁ M₂) fun g _ => Prod.ext (smul_zero g).symm rfl

/-- The projection to the first factor, as a morphism of representations. -/
noncomputable def prodFst :
    TauCeti.ofDiscreteModule R G (M₁ × M₂) ⟶ TauCeti.ofDiscreteModule R G M₁ :=
  TauCeti.ofDiscreteModuleMap (LinearMap.fst R M₁ M₂) fun _ _ => rfl

/-- The projection to the second factor, as a morphism of representations. -/
noncomputable def prodSnd :
    TauCeti.ofDiscreteModule R G (M₁ × M₂) ⟶ TauCeti.ofDiscreteModule R G M₂ :=
  TauCeti.ofDiscreteModuleMap (LinearMap.snd R M₁ M₂) fun _ _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- PROVED: `fst ≫ inl + snd ≫ inr = 𝟙` on the representation of `M₁ × M₂`. -/
theorem prod_decomposition :
    prodFst M₁ M₂ ≫ prodInl (R := R) (G := G) M₁ M₂ + prodSnd M₁ M₂ ≫ prodInr M₁ M₂ = 𝟙 _ := by
  refine TopRep.hom_ext ?_
  ext ⟨m₁, m₂⟩
  change ((m₁, 0) : M₁ × M₂) + (0, m₂) = (m₁, m₂)
  simp

variable (H : Subgroup G)

omit [IsTopologicalGroup G] in
/-- PROVED: the decomposition, restricted to `H`. -/
theorem prod_decomposition_res :
    (TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodFst M₁ M₂) ≫
        (TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodInl (R := R) (G := G) M₁ M₂) +
      (TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodSnd M₁ M₂) ≫
        (TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodInr M₁ M₂) = 𝟙 _ := by
  refine TopRep.hom_ext ?_
  ext ⟨m₁, m₂⟩
  change ((m₁, 0) : M₁ × M₂) + (0, m₂) = (m₁, m₂)
  simp

/-! #### On cohomology -/

/-- The coefficient map on `H^q`, in `ModuleCat R`. -/
noncomputable abbrev coeffMapR {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {X Y : TopRep.{v} R K} (f : X ⟶ Y) (q : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology q X) ⟶
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology q Y) :=
  (forget₂ (TopModuleCat R) (ModuleCat R)).map (TauCeti.ContinuousCohomology.coeffMap f q)

omit [IsTopologicalGroup G] in
/-- PROVED: a `fst`/`inl`-type decomposition of the identity passes to cohomology. -/
theorem coeffMapR_decomposition {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {X X₁ X₂ : TopRep.{v} R K} (i₁ : X₁ ⟶ X) (i₂ : X₂ ⟶ X)
    (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂) (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X) (q : ℕ) :
    coeffMapR p₁ q ≫ coeffMapR i₁ q + coeffMapR p₂ q ≫ coeffMapR i₂ q = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← forget₂_map_add,
    ← TauCeti.ContinuousCohomology.coeffMap_comp, ← TauCeti.ContinuousCohomology.coeffMap_comp,
    ← coeffMap_add, h, TauCeti.ContinuousCohomology.coeffMap_id, CategoryTheory.Functor.map_id]

/-- PROVED: coefficient maps commute with restriction to `H`. -/
theorem coeffMapR_comp_resCohomology {X Y : TopRep.{v} R G} (f : X ⟶ Y) (q : ℕ) :
    coeffMapR f q ≫ resCohomology Y H q =
      resCohomology X H q ≫
        coeffMapR ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map f) q := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg (forget₂ (TopModuleCat R) (ModuleCat R)).map
    (TauCeti.ContinuousCohomology.coeffMap_comp_res H f q)

/-- PROVED: restriction to `H` is an epimorphism for `M₁ × M₂` if it is for `M₁` and `M₂`. -/
theorem epi_resCohomology_prod (q : ℕ)
    [Epi (resCohomology (TauCeti.ofDiscreteModule R G M₁) H q)]
    [Epi (resCohomology (TauCeti.ofDiscreteModule R G M₂) H q)] :
    Epi (resCohomology (TauCeti.ofDiscreteModule R G (M₁ × M₂)) H q) :=
  epi_of_decomposition _ (resCohomology (TauCeti.ofDiscreteModule R G M₁) H q)
    (resCohomology (TauCeti.ofDiscreteModule R G M₂) H q)
    (coeffMapR (prodInl M₁ M₂) q) (coeffMapR (prodInr M₁ M₂) q)
    (coeffMapR ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodInl M₁ M₂)) q)
    (coeffMapR ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodInr M₁ M₂)) q)
    (coeffMapR ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodFst M₁ M₂)) q)
    (coeffMapR ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodSnd M₁ M₂)) q)
    (coeffMapR_decomposition _ _ _ _ (prod_decomposition_res M₁ M₂ H) q)
    (coeffMapR_comp_resCohomology H _ q) (coeffMapR_comp_resCohomology H _ q)

/-- PROVED: restriction to `H` is a monomorphism for `M₁ × M₂` if it is for `M₁` and `M₂`. -/
theorem mono_resCohomology_prod (q : ℕ)
    [Mono (resCohomology (TauCeti.ofDiscreteModule R G M₁) H q)]
    [Mono (resCohomology (TauCeti.ofDiscreteModule R G M₂) H q)] :
    Mono (resCohomology (TauCeti.ofDiscreteModule R G (M₁ × M₂)) H q) :=
  mono_of_decomposition _ (resCohomology (TauCeti.ofDiscreteModule R G M₁) H q)
    (resCohomology (TauCeti.ofDiscreteModule R G M₂) H q)
    (coeffMapR (prodFst M₁ M₂) q) (coeffMapR (prodSnd M₁ M₂) q)
    (coeffMapR (prodInl M₁ M₂) q) (coeffMapR (prodInr M₁ M₂) q)
    (coeffMapR ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodFst M₁ M₂)) q)
    (coeffMapR ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map (prodSnd M₁ M₂)) q)
    (coeffMapR_decomposition _ _ _ _ (prod_decomposition M₁ M₂) q)
    (coeffMapR_comp_resCohomology H _ q).symm (coeffMapR_comp_resCohomology H _ q).symm

/-- PROVED: **positive complex of a product.** If `H^i` of the positive complexes of `M₁` and
`M₂` vanish, so does `H^i` of the positive complex of `M₁ × M₂` (product topology, diagonal
action). -/
theorem isZero_homology_posComplex_prod (i : ℤ)
    (h₁ : IsZero ((posComplex (TauCeti.ofDiscreteModule R G M₁) H).homology i))
    (h₂ : IsZero ((posComplex (TauCeti.ofDiscreteModule R G M₂) H).homology i)) :
    IsZero ((posComplex (TauCeti.ofDiscreteModule R G (M₁ × M₂)) H).homology i) := by
  rcases lt_or_ge i 0 with hi | hi
  · exact isZero_homology_posComplex_of_neg _ H hi
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    cases n with
    | zero =>
      have := mono_resCohomology_of_isZero _ H 0 h₁
      have := mono_resCohomology_of_isZero _ H 0 h₂
      have := mono_resCohomology_prod (R := R) M₁ M₂ H 0
      exact isZero_homology_posComplex_zero _ H
    | succ q =>
      have := epi_resCohomology_of_isZero _ H q h₁
      have := epi_resCohomology_of_isZero _ H q h₂
      have := mono_resCohomology_of_isZero _ H (q + 1) h₁
      have := mono_resCohomology_of_isZero _ H (q + 1) h₂
      have := epi_resCohomology_prod (R := R) M₁ M₂ H q
      have := mono_resCohomology_prod (R := R) M₁ M₂ H (q + 1)
      exact isZero_homology_posComplex_succ _ H q

end Product

end ZInQ.Manuscript.RC.Even.AppE

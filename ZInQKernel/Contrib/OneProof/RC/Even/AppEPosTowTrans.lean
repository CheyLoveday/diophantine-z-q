import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainGroups
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainBaseChange
import ZInQKernel.Contrib.OneProof.RC.Even.AppEBaseChangeH1

/-!
# Comparison of the two ways of moving positive-complex cohomology along a ring map

Let `ρ : R' →+* R` be a map of commutative rings.

* `posTrUnitH ρ K' i : H^i(K') →+ H^i(R ⊗ K')`, the unit `[x] ↦ [1 ⊗ x]` of extension of scalars on
  cohomology, natural in `K'` (`posTrUnitH_naturality`).
* `posTrCoeffZ μ hμG`: an additive `G`-equivariant map of discrete modules, as a morphism of
  discrete `ℤ`-representations.
* (α) = (β) (`posTr_alpha_eq_beta`): for a `ρ`-semilinear `G`-equivariant `μ : M' →+ M`, the unit
  followed by the base change map of positive complexes, read over `ℤ`, is the coefficient map of
  `μ` on the positive complexes over `ℤ` (as chain maps: `posTr_chain`). On cochains both are
  `f ↦ μ ∘ f` (`posTr_resAlong_unit`, `posTr_cochainsN`, `posTr_cochainsZ`).

Homology classes are handled through `posTrCls`, the class of a cycle of a short complex of
modules: maps on homology and the comparison of homology with restriction of scalars act on
classes through the underlying cycles. Every statement is thereby reduced to an identity of chain
maps. The generic lemmas on mapping cones, shifts and extensions by zero under additive functors
and natural transformations (`posTr_cone_square`, `posTr_fiber_square`, `posTr_natTrans_extend`,
`posTr_extend_comp`) carry these identities through the constructions of the positive complex.
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

/-! ### Classes of cycles -/

section Classes

variable {A : Type} [Ring A]

/-- The class of a cycle `z` of a short complex of modules. -/
noncomputable def posTrCls (S : ShortComplex (ModuleCat.{0} A)) (z : LinearMap.ker S.g.hom) :
    S.homology :=
  S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z)

/-- PROVED: classes only depend on the underlying element. -/
theorem posTrCls_congr (S : ShortComplex (ModuleCat.{0} A)) {z w : LinearMap.ker S.g.hom}
    (h : z.1 = w.1) : posTrCls S z = posTrCls S w :=
  congrArg (posTrCls S) (Subtype.ext h)

/-- PROVED: every homology class is the class of a cycle. -/
theorem posTrCls_surjective (S : ShortComplex (ModuleCat.{0} A)) (x : S.homology) :
    ∃ z, posTrCls S z = x := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance x
  exact ⟨S.moduleCatCyclesIso.hom.hom c,
    congrArg S.homologyπ.hom (moduleCatIso_inv_hom_apply S.moduleCatCyclesIso c)⟩

/-- PROVED: a cycle is determined by its underlying element. -/
theorem posTr_cycles_ext (S : ShortComplex (ModuleCat.{0} A)) {c : S.cycles}
    {z : LinearMap.ker S.g.hom} (h : S.iCycles.hom c = z.1) : c = S.moduleCatCyclesIso.inv.hom z := by
  apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
  exact h.trans (S.moduleCatCyclesIso_inv_iCycles_apply z).symm

/-- PROVED: a map of short complexes sends the class of `z` to the class of its image. -/
theorem posTrCls_homologyMap {S₁ S₂ : ShortComplex (ModuleCat.{0} A)} (φ : S₁ ⟶ S₂)
    (z : LinearMap.ker S₁.g.hom) (w : LinearMap.ker S₂.g.hom) (hw : w.1 = φ.τ₂.hom z.1) :
    (ShortComplex.homologyMap φ).hom (posTrCls S₁ z) = posTrCls S₂ w := by
  have h := congrArg (fun f => f.hom (S₁.moduleCatCyclesIso.inv.hom z))
    (ShortComplex.homologyπ_naturality φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans (congrArg S₂.homologyπ.hom (posTr_cycles_ext S₂ ?_))
  have h2 := congrArg (fun f => f.hom (S₁.moduleCatCyclesIso.inv.hom z)) (ShortComplex.cyclesMap_i φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [h2, hw]
  exact congrArg φ.τ₂.hom (S₁.moduleCatCyclesIso_inv_iCycles_apply z)

/-- PROVED: `posTrCls_homologyMap` for a map of cochain complexes. -/
theorem posTrCls_hc {K L : CochainComplex (ModuleCat.{0} A) ℤ} (φ : K ⟶ L) (i : ℤ)
    (z : LinearMap.ker (K.sc i).g.hom) (w : LinearMap.ker (L.sc i).g.hom)
    (hw : w.1 = (φ.f i).hom z.1) :
    (HomologicalComplex.homologyMap φ i).hom (posTrCls (K.sc i) z) = posTrCls (L.sc i) w :=
  posTrCls_homologyMap ((HomologicalComplex.shortComplexFunctor _ _ i).map φ) z w hw

/-- PROVED: a map of complexes sends cycles to cycles. -/
theorem posTr_mem_map {K L : CochainComplex (ModuleCat.{0} A) ℤ} (φ : K ⟶ L) (i : ℤ)
    (z : LinearMap.ker (K.sc i).g.hom) : (φ.f i).hom z.1 ∈ LinearMap.ker (L.sc i).g.hom := by
  have h := congrArg (fun g => g.hom z.1) (φ.comm i ((ComplexShape.up ℤ).next i))
  simp only [ModuleCat.hom_comp] at h
  change (L.sc i).g.hom ((φ.f i).hom z.1) = 0
  exact h.trans ((congrArg (φ.f ((ComplexShape.up ℤ).next i)).hom
    (show (K.sc i).g.hom z.1 = 0 from z.2)).trans (map_zero _))

/-- The image of a cycle under a map of complexes. -/
def posTrCyc {K L : CochainComplex (ModuleCat.{0} A) ℤ} (φ : K ⟶ L) (i : ℤ)
    (z : LinearMap.ker (K.sc i).g.hom) : LinearMap.ker (L.sc i).g.hom :=
  ⟨(φ.f i).hom z.1, posTr_mem_map φ i z⟩

/-- PROVED: `homologyMap` on classes, with the image cycle. -/
theorem posTrCls_hc' {K L : CochainComplex (ModuleCat.{0} A) ℤ} (φ : K ⟶ L) (i : ℤ)
    (z : LinearMap.ker (K.sc i).g.hom) :
    (HomologicalComplex.homologyMap φ i).hom (posTrCls (K.sc i) z) = posTrCls (L.sc i) (posTrCyc φ i z) :=
  posTrCls_hc φ i z _ rfl

variable {A' : Type} [Ring A'] (τ : A' →+* A)

/-- PROVED: the comparison of homology with restriction of scalars sends the class of a cycle to
the class of the same element. -/
theorem posTrCls_mapHomologyIso_hom (S : ShortComplex (ModuleCat.{0} A))
    (z : LinearMap.ker (S.map (ModuleCat.restrictScalars τ)).g.hom) (w : LinearMap.ker S.g.hom)
    (hw : w.1 = z.1) :
    (S.mapHomologyIso (ModuleCat.restrictScalars τ)).hom.hom
      (posTrCls (S.map (ModuleCat.restrictScalars τ)) z) = posTrCls S w := by
  have h := congrArg (fun f => f.hom ((S.map (ModuleCat.restrictScalars τ)).moduleCatCyclesIso.inv.hom z))
    (S.homologyπ_comp_mapHomologyIso_hom (ModuleCat.restrictScalars τ))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans (congrArg S.homologyπ.hom (posTr_cycles_ext S ?_))
  have h2 := congrArg (fun f => f.hom ((S.map (ModuleCat.restrictScalars τ)).moduleCatCyclesIso.inv.hom z))
    (S.mapCyclesIso_hom_iCycles (ModuleCat.restrictScalars τ))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2.trans (((S.map (ModuleCat.restrictScalars τ)).moduleCatCyclesIso_inv_iCycles_apply z).trans
    hw.symm)

/-- PROVED: the inverse comparison on classes. -/
theorem posTrCls_mapHomologyIso_inv (S : ShortComplex (ModuleCat.{0} A))
    (w : LinearMap.ker S.g.hom) (z : LinearMap.ker (S.map (ModuleCat.restrictScalars τ)).g.hom)
    (hz : z.1 = w.1) :
    (S.mapHomologyIso (ModuleCat.restrictScalars τ)).inv.hom (posTrCls S w) =
      posTrCls (S.map (ModuleCat.restrictScalars τ)) z := by
  rw [← posTrCls_mapHomologyIso_hom τ S z w hz.symm]
  exact moduleCatIso_inv_hom_apply _ _

end Classes

/-! ### The unit on cohomology -/

section Unit

variable {R' R : Type} [CommRing R'] [CommRing R] (ρ : R' →+* R)

/-- The unit of extension of scalars on a complex, `x ↦ 1 ⊗ x`. -/
noncomputable def posTrUnitHom (K' : CochainComplex (ModuleCat.{0} R') ℤ) :
    K' ⟶ ((ModuleCat.restrictScalars ρ).mapHomologicalComplex _).obj (baseChangeComplex ρ K') where
  f n := (ModuleCat.extendRestrictScalarsAdj ρ).unit.app (K'.X n)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj ρ).unit.naturality (K'.d i j)).symm

/-- **The unit on cohomology**: `[x] ↦ [1 ⊗ x] : H^i(K') → H^i(R ⊗ K')`, as additive groups. -/
noncomputable def posTrUnitH (K' : CochainComplex (ModuleCat.{0} R') ℤ) (i : ℤ) :
    K'.homology i →+ (baseChangeComplex ρ K').homology i :=
  (HomologicalComplex.homologyMap (posTrUnitHom ρ K') i ≫
    (((baseChangeComplex ρ K').sc i).mapHomologyIso
      (ModuleCat.restrictScalars ρ)).hom).hom.toAddMonoidHom

/-- PROVED: `posTrUnitH` on the class of a cycle `z` is the class of `1 ⊗ z`. -/
theorem posTrUnitH_cls (K' : CochainComplex (ModuleCat.{0} R') ℤ) (i : ℤ)
    (z : LinearMap.ker (K'.sc i).g.hom) :
    posTrUnitH ρ K' i (posTrCls (K'.sc i) z) = posTrCls ((baseChangeComplex ρ K').sc i)
      ⟨_, (posTrCyc (posTrUnitHom ρ K') i z).2⟩ := by
  change (((baseChangeComplex ρ K').sc i).mapHomologyIso (ModuleCat.restrictScalars ρ)).hom.hom
    ((HomologicalComplex.homologyMap (posTrUnitHom ρ K') i).hom (posTrCls (K'.sc i) z)) = _
  rw [posTrCls_hc' (posTrUnitHom ρ K') i z]
  exact posTrCls_mapHomologyIso_hom ρ _ _ _ rfl

/-- PROVED: **naturality of the unit on cohomology.** -/
theorem posTrUnitH_naturality {K' L' : CochainComplex (ModuleCat.{0} R') ℤ} (f : K' ⟶ L') (i : ℤ)
    (x : K'.homology i) :
    posTrUnitH ρ L' i ((HomologicalComplex.homologyMap f i).hom x) =
      (HomologicalComplex.homologyMap
        (((ModuleCat.extendScalars ρ).mapHomologicalComplex _).map f) i).hom (posTrUnitH ρ K' i x) := by
  obtain ⟨z, rfl⟩ := posTrCls_surjective (K'.sc i) x
  rw [posTrCls_hc', posTrUnitH_cls, posTrUnitH_cls, posTrCls_hc']
  exact posTrCls_congr _ (ModuleCat.ExtendScalars.map_tmul ρ (f.f i) (1 : R) z.1).symm

end Unit

/-! ### Additive equivariant maps over `ℤ` -/

section CoeffZ

variable {G : Type} [Group G] {M' M : Type} [AddCommGroup M'] [AddCommGroup M]
  [TopologicalSpace M'] [DiscreteTopology M'] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M'] [DistribMulAction G M]

/-- An additive `G`-equivariant map of discrete modules, as a morphism of discrete
`ℤ`-representations. -/
noncomputable def posTrCoeffZ (μ : M' →+ M) (hμG : ∀ (g : G) (m : M'), μ (g • m) = g • μ m) :
    TauCeti.ofDiscreteModule ℤ G M' ⟶ TauCeti.ofDiscreteModule ℤ G M :=
  TauCeti.ofDiscreteModuleMap μ.toIntLinearMap hμG

end CoeffZ

/-! ### Mapping cones, shifts and extensions under functors and natural transformations -/

section ConeGeneric

variable {C D E : Type*} [Category C] [Category D] [Category E] [Preadditive C] [Preadditive D]
  [Preadditive E] [HasBinaryBiproducts C] [HasBinaryBiproducts D] [HasBinaryBiproducts E]

open CochainComplex.mappingCone in
/-- PROVED: the first component of the comparison of a mapping cone under a functor. -/
theorem posTr_coneIso_fst (G : C ⥤ D) [G.Additive] {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (n : ℤ) :
    (mapHomologicalComplexIso φ G).hom.f n ≫
        (fst ((G.mapHomologicalComplex _).map φ)).1.v n (n + 1) rfl =
      G.map ((fst φ).1.v n (n + 1) rfl) := by
  simp [mapHomologicalComplexIso, mapHomologicalComplexXIso]

open CochainComplex.mappingCone in
/-- PROVED: the second component of the comparison of a mapping cone under a functor. -/
theorem posTr_coneIso_snd (G : C ⥤ D) [G.Additive] {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (n : ℤ) :
    (mapHomologicalComplexIso φ G).hom.f n ≫
        (snd ((G.mapHomologicalComplex _).map φ)).v n n (add_zero n) =
      G.map ((snd φ).v n n (add_zero n)) := by
  simp [mapHomologicalComplexIso, mapHomologicalComplexXIso]

open CochainComplex.mappingCone in
/-- PROVED: the first component of the map of mapping cones of a square. -/
theorem posTr_coneMap_fst {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (map φ₁ φ₂ a b comm).f n ≫ (fst φ₂).1.v n (n + 1) rfl =
      (fst φ₁).1.v n (n + 1) rfl ≫ a.f (n + 1) := by
  simp [CochainComplex.mappingCone.map, desc_f _ _ _ _ n (n + 1) rfl]

open CochainComplex.mappingCone in
/-- PROVED: the second component of the map of mapping cones of a square. -/
theorem posTr_coneMap_snd {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (map φ₁ φ₂ a b comm).f n ≫ (snd φ₂).v n n (add_zero n) = (snd φ₁).v n n (add_zero n) ≫ b.f n := by
  simp [CochainComplex.mappingCone.map, desc_f _ _ _ _ n (n + 1) rfl]

open CochainComplex.mappingCone in
/-- PROVED: the comparison of mapping cones commutes with a natural transformation
`τ : F₁ ⟶ F₂ ⋙ F₃`. -/
theorem posTr_natTrans_cone (F₁ : C ⥤ E) (F₂ : C ⥤ D) (F₃ : D ⥤ E) [F₁.Additive] [F₂.Additive]
    [F₃.Additive] (τ : F₁ ⟶ F₂ ⋙ F₃) {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (NatTrans.mapHomologicalComplex τ _).app (CochainComplex.mappingCone φ) ≫
        (F₃.mapHomologicalComplex _).map (mapHomologicalComplexIso φ F₂).hom ≫
          (mapHomologicalComplexIso ((F₂.mapHomologicalComplex _).map φ) F₃).hom =
      (mapHomologicalComplexIso φ F₁).hom ≫
        CochainComplex.mappingCone.map ((F₁.mapHomologicalComplex _).map φ)
          ((F₃.mapHomologicalComplex _).map ((F₂.mapHomologicalComplex _).map φ))
          ((NatTrans.mapHomologicalComplex τ _).app K) ((NatTrans.mapHomologicalComplex τ _).app L)
          ((NatTrans.mapHomologicalComplex τ _).naturality φ) := by
  ext n
  refine ext_to _ n (n + 1) rfl ?_ ?_
  · simp only [HomologicalComplex.comp_f, Category.assoc, posTr_coneIso_fst, posTr_coneMap_fst,
      Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f]
    rw [← Functor.map_comp, posTr_coneIso_fst, ← Category.assoc, posTr_coneIso_fst]
    exact (τ.naturality _).symm
  · simp only [HomologicalComplex.comp_f, Category.assoc, posTr_coneIso_snd, posTr_coneMap_snd,
      Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f]
    rw [← Functor.map_comp, posTr_coneIso_snd, ← Category.assoc, posTr_coneIso_snd]
    exact (τ.naturality _).symm

open CochainComplex.mappingCone in
/-- PROVED: the comparison of mapping cones under a functor is natural in the square. -/
theorem posTr_coneIso_naturality (G : C ⥤ D) [G.Additive] {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (G.mapHomologicalComplex _).map (CochainComplex.mappingCone.map φ₁ φ₂ a b comm) ≫
        (mapHomologicalComplexIso φ₂ G).hom =
      (mapHomologicalComplexIso φ₁ G).hom ≫
        CochainComplex.mappingCone.map _ _ ((G.mapHomologicalComplex _).map a)
          ((G.mapHomologicalComplex _).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) := by
  ext n
  refine ext_to _ n (n + 1) rfl ?_ ?_
  · simp only [HomologicalComplex.comp_f, Category.assoc, posTr_coneIso_fst, posTr_coneMap_fst,
      Functor.mapHomologicalComplex_map_f]
    rw [← Functor.map_comp, posTr_coneMap_fst, Functor.map_comp, ← Category.assoc,
      posTr_coneIso_fst]
  · simp only [HomologicalComplex.comp_f, Category.assoc, posTr_coneIso_snd, posTr_coneMap_snd,
      Functor.mapHomologicalComplex_map_f]
    rw [← Functor.map_comp, posTr_coneMap_snd, Functor.map_comp, ← Category.assoc,
      posTr_coneIso_snd]

omit [HasBinaryBiproducts C] [HasBinaryBiproducts D] [HasBinaryBiproducts E] in
/-- PROVED: the shift isomorphisms commute with a natural transformation `τ : F₁ ⟶ F₂ ⋙ F₃`. -/
theorem posTr_natTrans_shift (F₁ : C ⥤ E) (F₂ : C ⥤ D) (F₃ : D ⥤ E) [F₁.Additive] [F₂.Additive]
    [F₃.Additive] (τ : F₁ ⟶ F₂ ⋙ F₃) (K : CochainComplex C ℤ) (n : ℤ) :
    (NatTrans.mapHomologicalComplex τ _).app ((shiftFunctor (CochainComplex C ℤ) n).obj K) ≫
        (F₃.mapHomologicalComplex _).map
          (((F₂.mapHomologicalComplex _).commShiftIso n).hom.app K) ≫
          ((F₃.mapHomologicalComplex _).commShiftIso n).hom.app ((F₂.mapHomologicalComplex _).obj K) =
      ((F₁.mapHomologicalComplex _).commShiftIso n).hom.app K ≫
        (shiftFunctor (CochainComplex E ℤ) n).map ((NatTrans.mapHomologicalComplex τ _).app K) := by
  ext i
  simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f, CochainComplex.shiftFunctor_map_f']

open CochainComplex.mappingCone in
/-- PROVED: a square of mapping cones. Under `τ : F' ⟶ bc ⋙ F`, the map of cones induced by `a, b`
along `bc`, followed by the one induced by `p, q` along `F`, is the map induced by `p', q'` along
`F'` followed by the one induced by `r, s`, as soon as the corresponding squares of complexes
commute. -/
theorem posTr_cone_square (F' : C ⥤ E) (bc : C ⥤ D) (F : D ⥤ E) [F'.Additive] [bc.Additive]
    [F.Additive] (τ : F' ⟶ bc ⋙ F) {K' L' : CochainComplex C ℤ} (φ' : K' ⟶ L')
    {K L : CochainComplex D ℤ} (φ : K ⟶ L) (a : (bc.mapHomologicalComplex _).obj K' ⟶ K)
    (b : (bc.mapHomologicalComplex _).obj L' ⟶ L) (hab : (bc.mapHomologicalComplex _).map φ' ≫ b = a ≫ φ)
    {K₀ L₀ : CochainComplex E ℤ} (ψ : K₀ ⟶ L₀) (p : (F.mapHomologicalComplex _).obj K ⟶ K₀)
    (q : (F.mapHomologicalComplex _).obj L ⟶ L₀) (hpq : (F.mapHomologicalComplex _).map φ ≫ q = p ≫ ψ)
    {K₁ L₁ : CochainComplex E ℤ} (ψ' : K₁ ⟶ L₁) (p' : (F'.mapHomologicalComplex _).obj K' ⟶ K₁)
    (q' : (F'.mapHomologicalComplex _).obj L' ⟶ L₁)
    (hpq' : (F'.mapHomologicalComplex _).map φ' ≫ q' = p' ≫ ψ') (r : K₁ ⟶ K₀) (s : L₁ ⟶ L₀)
    (hrs : ψ' ≫ s = r ≫ ψ)
    (hK : (NatTrans.mapHomologicalComplex τ _).app K' ≫ (F.mapHomologicalComplex _).map a ≫ p = p' ≫ r)
    (hL : (NatTrans.mapHomologicalComplex τ _).app L' ≫ (F.mapHomologicalComplex _).map b ≫ q = q' ≫ s) :
    (NatTrans.mapHomologicalComplex τ _).app (CochainComplex.mappingCone φ') ≫
        (F.mapHomologicalComplex _).map ((mapHomologicalComplexIso φ' bc).hom ≫
          CochainComplex.mappingCone.map _ φ a b hab) ≫
          (mapHomologicalComplexIso φ F).hom ≫ CochainComplex.mappingCone.map _ ψ p q hpq =
      (mapHomologicalComplexIso φ' F').hom ≫ CochainComplex.mappingCone.map _ ψ' p' q' hpq' ≫
        CochainComplex.mappingCone.map ψ' ψ r s hrs := by
  rw [Functor.map_comp, Category.assoc,
    reassoc_of% (posTr_coneIso_naturality F ((bc.mapHomologicalComplex _).map φ') φ a b hab),
    reassoc_of% (posTr_natTrans_cone F' bc F τ φ'), ← map_comp_assoc, ← map_comp, ← map_comp]
  exact congrArg ((mapHomologicalComplexIso φ' F').hom ≫ ·) (mappingCone_map_congr _ _
    ((Category.assoc _ _ _).trans hK) ((Category.assoc _ _ _).trans hL) _ _)

open CochainComplex.mappingCone in
/-- PROVED: the shifted form of `posTr_cone_square`, for the fibers `(cone)⟦-1⟧`. -/
theorem posTr_fiber_square (F' : C ⥤ E) (bc : C ⥤ D) (F : D ⥤ E) [F'.Additive] [bc.Additive]
    [F.Additive] (τ : F' ⟶ bc ⋙ F) {K' L' : CochainComplex C ℤ} (φ' : K' ⟶ L')
    {K L : CochainComplex D ℤ} (φ : K ⟶ L) (a : (bc.mapHomologicalComplex _).obj K' ⟶ K)
    (b : (bc.mapHomologicalComplex _).obj L' ⟶ L) (hab : (bc.mapHomologicalComplex _).map φ' ≫ b = a ≫ φ)
    {K₀ L₀ : CochainComplex E ℤ} (ψ : K₀ ⟶ L₀) (p : (F.mapHomologicalComplex _).obj K ⟶ K₀)
    (q : (F.mapHomologicalComplex _).obj L ⟶ L₀) (hpq : (F.mapHomologicalComplex _).map φ ≫ q = p ≫ ψ)
    {K₁ L₁ : CochainComplex E ℤ} (ψ' : K₁ ⟶ L₁) (p' : (F'.mapHomologicalComplex _).obj K' ⟶ K₁)
    (q' : (F'.mapHomologicalComplex _).obj L' ⟶ L₁)
    (hpq' : (F'.mapHomologicalComplex _).map φ' ≫ q' = p' ≫ ψ') (r : K₁ ⟶ K₀) (s : L₁ ⟶ L₀)
    (hrs : ψ' ≫ s = r ≫ ψ)
    (hK : (NatTrans.mapHomologicalComplex τ _).app K' ≫ (F.mapHomologicalComplex _).map a ≫ p = p' ≫ r)
    (hL : (NatTrans.mapHomologicalComplex τ _).app L' ≫ (F.mapHomologicalComplex _).map b ≫ q = q' ≫ s) :
    (NatTrans.mapHomologicalComplex τ _).app
        ((shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).obj (CochainComplex.mappingCone φ')) ≫
        (F.mapHomologicalComplex _).map
          (((bc.mapHomologicalComplex _).commShiftIso (-1 : ℤ)).hom.app (CochainComplex.mappingCone φ') ≫
            (shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).map ((mapHomologicalComplexIso φ' bc).hom ≫
              CochainComplex.mappingCone.map _ φ a b hab)) ≫
          ((F.mapHomologicalComplex _).commShiftIso (-1 : ℤ)).hom.app (CochainComplex.mappingCone φ) ≫
            (shiftFunctor (CochainComplex E ℤ) (-1 : ℤ)).map ((mapHomologicalComplexIso φ F).hom ≫
              CochainComplex.mappingCone.map _ ψ p q hpq) =
      ((F'.mapHomologicalComplex _).commShiftIso (-1 : ℤ)).hom.app (CochainComplex.mappingCone φ') ≫
        (shiftFunctor (CochainComplex E ℤ) (-1 : ℤ)).map ((mapHomologicalComplexIso φ' F').hom ≫
          CochainComplex.mappingCone.map _ ψ' p' q' hpq') ≫
          (shiftFunctor (CochainComplex E ℤ) (-1 : ℤ)).map (CochainComplex.mappingCone.map ψ' ψ r s hrs) := by
  rw [Functor.map_comp, Category.assoc, ← Category.assoc ((F.mapHomologicalComplex _).map
      ((shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).map _)), Functor.commShiftIso_hom_naturality,
    Category.assoc, reassoc_of% (posTr_natTrans_shift F' bc F τ (CochainComplex.mappingCone φ') (-1)),
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    posTr_cone_square F' bc F τ φ' φ a b hab ψ p q hpq ψ' p' q' hpq' r s hrs hK hL, Category.assoc]

end ConeGeneric

section ExtendGeneric

variable {C D E : Type*} [Category C] [Category D] [Category E] [Preadditive C] [Preadditive D]
  [Preadditive E] [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')

/-- PROVED: the two componentwise comparisons of extensions agree. -/
theorem posTr_extendXMapIso_eq (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) :
    ∀ o : Option ι, (extendXMapIso F K o).hom = (extendMapXIso F K o).hom
  | none => (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).eq_of_src _ _
  | some _ => (Category.comp_id _).trans (F.map_id _)

/-- PROVED: the two comparisons of extensions under an additive functor agree. -/
theorem posTr_mapExtendIso_eq (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) :
    mapExtendIso F K e = extendMapHCIso F e K :=
  Iso.ext (HomologicalComplex.hom_ext _ _ fun i => posTr_extendXMapIso_eq F K (e.r i))

/-- PROVED: componentwise form of `posTr_natTrans_extend`. -/
theorem posTr_natTrans_extendX {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive] (τ : F₁ ⟶ F₂)
    (K : HomologicalComplex C c) : ∀ o : Option ι,
    τ.app (HomologicalComplex.extend.X K o) ≫ (extendMapXIso F₂ K o).hom =
      (extendMapXIso F₁ K o).hom ≫
        HomologicalComplex.extend.mapX ((NatTrans.mapHomologicalComplex τ c).app K) o
  | none => (F₁.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).eq_of_src _ _
  | some _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- PROVED: extension by zero commutes with a natural transformation of additive functors. -/
theorem posTr_natTrans_extend {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive] (τ : F₁ ⟶ F₂)
    (K : HomologicalComplex C c) :
    (NatTrans.mapHomologicalComplex τ c').app (K.extend e) ≫ (extendMapHCIso F₂ e K).hom =
      (extendMapHCIso F₁ e K).hom ≫
        HomologicalComplex.extendMap ((NatTrans.mapHomologicalComplex τ c).app K) e :=
  HomologicalComplex.hom_ext _ _ fun i => posTr_natTrans_extendX τ K (e.r i)

/-- PROVED: componentwise form of `posTr_extend_comp`. -/
theorem posTr_extendX_comp (F₁ : C ⥤ D) (F₂ : D ⥤ E) [F₁.Additive] [F₂.Additive]
    (K : HomologicalComplex C c) : ∀ o : Option ι,
    F₂.map (extendMapXIso F₁ K o).hom ≫
        (extendMapXIso F₂ ((F₁.mapHomologicalComplex c).obj K) o).hom =
      (extendMapXIso (F₁ ⋙ F₂) K o).hom
  | none => (F₂.map_isZero (F₁.map_isZero (HomologicalComplex.extend.isZero_X K rfl))).eq_of_src _ _
  | some _ => (Category.comp_id _).trans (F₂.map_id _)

/-- PROVED: the comparison of extensions for a composite functor. -/
theorem posTr_extend_comp (F₁ : C ⥤ D) (F₂ : D ⥤ E) [F₁.Additive] [F₂.Additive]
    (K : HomologicalComplex C c) :
    (F₂.mapHomologicalComplex c').map (extendMapHCIso F₁ e K).hom ≫
        (extendMapHCIso F₂ e ((F₁.mapHomologicalComplex c).obj K)).hom =
      (extendMapHCIso (F₁ ⋙ F₂) e K).hom :=
  HomologicalComplex.hom_ext _ _ fun i => posTr_extendX_comp F₁ F₂ K (e.r i)

end ExtendGeneric

/-! ### (α) = (β) on cochains -/

section AlphaBetaCochains

variable {R' R : Type} [CommRing R'] [CommRing R] (ρ : R' →+* R)

attribute [local instance] extendScalars_additive_along scalarsAlong_smulCommClass

/-- The unit of extension of scalars on underlying abelian groups: `x ↦ 1 ⊗ x`, from the
`ℤ`-module underlying an `R'`-module to the one underlying its extension of scalars. -/
noncomputable def posTrUnitZ :
    ModuleCat.restrictScalars (algebraMap ℤ R') ⟶
      ModuleCat.extendScalars ρ ⋙ ModuleCat.restrictScalars (algebraMap ℤ R) :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (ModuleCat.extendRestrictScalarsAdj ρ).unit _ ≫
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (ModuleCat.restrictScalarsComp' (algebraMap ℤ R') ρ (algebraMap ℤ R)
          (RingHom.ext_int _ _)).inv

/-- PROVED: `posTrUnitZ` is `x ↦ 1 ⊗ x`. -/
theorem posTrUnitZ_app_apply (X : ModuleCat.{0} R') (x : X) :
    ((posTrUnitZ ρ).app X).hom x = bcUnitMap ρ X x :=
  rfl

variable [TopologicalSpace R'] [TopologicalSpace R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable (A : TopRep.{0} R' K) (B : TopRep.{0} R K) [DiscreteTopology A.V] [DiscreteTopology B.V]
  (θ₀ : TensorProduct R' (ScalarsAlong ρ) A.V →ₗ[R] B.V)
  (c : TopRep.restrictScalarsInt.obj A ⟶ TopRep.restrictScalarsInt.obj B)

/-- PROVED: along the resolutions, `resAlong` on `1 ⊗ w` is the map of resolutions induced by an
additive map `c` with `c a = θ₀ (1 ⊗ a)`. -/
theorem posTr_resAlong_unit
    (hc : ∀ a : (TopRep.restrictScalarsInt.obj A).V, c.hom a = θ₀ (scalarsAlongOf ρ 1 ⊗ₜ (a : A.V))) :
    ∀ (m : ℕ) (w : (TopRep.resolutionX (TopRep.restrictScalarsInt.obj A) m).V),
      resAlong ρ A B θ₀ m (scalarsAlongOf ρ 1 ⊗ₜ
          ((TopRep.resolutionXRestrictScalarsIntIso A m).hom.hom w : (A.resolutionX m).V)) =
        (TopRep.resolutionXRestrictScalarsIntIso B m).hom.hom
          ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id K) c m).hom w)
  | 0, w => (hc w).symm
  | m + 1, w => by
    refine ContinuousMap.ext fun x => ?_
    have h1 := TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply A m w x
    have h2 := TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply B m
      ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id K) c (m + 1)).hom w) x
    exact ((congrArg (fun t : (A.resolutionX m).V => resAlong ρ A B θ₀ m
      (scalarsAlongOf ρ 1 ⊗ₜ t)) h1).trans (posTr_resAlong_unit hc m (w x))).trans h2.symm

/-- PROVED: the coefficient map of cochains on an invariant map. -/
theorem posTr_cochainsMap_val {S : Type} [Ring S] [TopologicalSpace S] {L : Type} [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] {X Y : TopRep.{0} S L} (f : X ⟶ Y) (n : ℕ)
    (u : (X.homogeneousCochains.X n)) :
    (((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id L) f).f n u)).1 =
      (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id L) f (n + 1)).hom u.1 :=
  rfl

variable (hA : TauCeti.IsSmoothDiscrete R' A) (hB : TauCeti.IsSmoothDiscrete R B)

/-- PROVED: (α) = (β) on the `ℕ`-indexed cochains: the unit followed by the base change map, read
over `ℤ`, is the coefficient map of `c`. -/
theorem posTr_cochainsN
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a)))
    (hc : ∀ a : (TopRep.restrictScalarsInt.obj A).V, c.hom a = θ₀ (scalarsAlongOf ρ 1 ⊗ₜ (a : A.V))) :
    (NatTrans.mapHomologicalComplex (posTrUnitZ ρ) _).app (cochainsN A) ≫
        ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).map
          (cochainsNAlongHom ρ A B hA hB θ₀ hθ₀) ≫ (cochainsNRestrictScalarsIntIso B).hom =
      (cochainsNRestrictScalarsIntIso A).hom ≫
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id K) c) := by
  rw [← Iso.inv_comp_eq]
  simp only [← Category.assoc]
  rw [← Iso.eq_comp_inv]
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun u => ?_)
  apply Subtype.ext
  change (invAlong ρ A B hA hB θ₀ n (scalarsAlongOf ρ 1 ⊗ₜ
      ((TopRep.homogeneousCochainsRestrictScalarsIntIso A).hom.f n u))).1 =
    ((TopRep.homogeneousCochainsRestrictScalarsIntIso B).hom.f n
      ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id K) c).f n u)).1
  have e1 := invAlong_apply ρ A B hA hB θ₀ hθ₀ n (scalarsAlongOf ρ 1)
    ((TopRep.homogeneousCochainsRestrictScalarsIntIso A).hom.f n u)
  have e2 := TopRep.coe_homogeneousCochainsRestrictScalarsIntIso_hom_f A n u
  have e3 := posTr_resAlong_unit ρ A B θ₀ c hc (n + 1) u.1
  have e4 := TopRep.coe_homogeneousCochainsRestrictScalarsIntIso_hom_f B n
    ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id K) c).f n u)
  rw [posTr_cochainsMap_val] at e4
  exact e1.trans ((congrArg (fun t : (A.resolutionX (n + 1)).V => resAlong ρ A B θ₀ (n + 1)
      (scalarsAlongOf ρ 1 ⊗ₜ t)) e2).trans (e3.trans e4.symm))

/-- PROVED: (α) = (β) on the `ℤ`-indexed cochains. -/
theorem posTr_cochainsZ
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a)))
    (hc : ∀ a : (TopRep.restrictScalarsInt.obj A).V, c.hom a = θ₀ (scalarsAlongOf ρ 1 ⊗ₜ (a : A.V))) :
    (NatTrans.mapHomologicalComplex (posTrUnitZ ρ) _).app (cochainsZ A) ≫
        ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).map
          (cochainsZAlongHom ρ A B hA hB θ₀ hθ₀) ≫ (cochainsZRestrictScalarsIntIso B).hom =
      (cochainsZRestrictScalarsIntIso A).hom ≫ coeffCochainsZ c := by
  dsimp only [cochainsZAlongHom, cochainsZRestrictScalarsIntIso, coeffCochainsZ, cochainsZMap]
  simp only [Iso.trans_hom, extendIsoOfIso, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (mapExtendIso_hom_naturality (ModuleCat.restrictScalars (algebraMap ℤ R))
      (cochainsNAlongHom ρ A B hA hB θ₀ hθ₀) ComplexShape.embeddingUpNat),
    posTr_mapExtendIso_eq, posTr_mapExtendIso_eq,
    reassoc_of% (posTr_extend_comp ComplexShape.embeddingUpNat (ModuleCat.extendScalars ρ)
      (ModuleCat.restrictScalars (algebraMap ℤ R)) (cochainsN A)),
    reassoc_of% (posTr_natTrans_extend ComplexShape.embeddingUpNat (posTrUnitZ ρ) (cochainsN A)),
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    ← HomologicalComplex.extendMap_comp, posTr_cochainsN ρ A B θ₀ c hA hB hθ₀ hc]

end AlphaBetaCochains

/-! ### (α) = (β) on positive complexes -/

section IntClass

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : Type) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M] (H : Subgroup G)

/-- PROVED: `homologyPosComplexIntAddEquiv` on the class of a cycle is the class of its image
under `posComplexIntIso`. -/
theorem posTr_intEquiv_cls (i : ℤ)
    (z : LinearMap.ker ((posComplex (TauCeti.ofDiscreteModule R G M) H).sc i).g.hom) :
    homologyPosComplexIntAddEquiv M H i (posTrCls _ z) =
      posTrCls _ (posTrCyc (posComplexIntIso (R := R) M H).hom i ⟨z.1, z.2⟩) := by
  change (HomologicalComplex.homologyMap (posComplexIntIso (R := R) M H).hom i).hom
    ((((posComplex (TauCeti.ofDiscreteModule R G M) H).sc i).mapHomologyIso
      (ModuleCat.restrictScalars (algebraMap ℤ R))).inv.hom (posTrCls _ z)) = _
  rw [posTrCls_mapHomologyIso_inv (algebraMap ℤ R) _ z ⟨z.1, z.2⟩ rfl]
  exact posTrCls_hc' _ i _

end IntClass

section AlphaBeta

variable {R' R : Type} [CommRing R'] [CommRing R] (ρ : R' →+* R) [TopologicalSpace R']
  [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (M' : Type) [AddCommGroup M'] [Module R' M'] [DistribMulAction G M'] [SMulCommClass G R' M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul R' M'] [ContinuousSMul G M']
variable (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M] [ContinuousSMul G M]
variable (μ : M' →+ M) (hμ : ∀ (r : R') (m : M'), μ (r • m) = ρ r • μ m)
  (hμG : ∀ (g : G) (m : M'), μ (g • m) = g • μ m) (H : Subgroup G) (hH : IsClosed (H : Set G))

attribute [local instance] extendScalars_additive_along scalarsAlong_smulCommClass

/-- PROVED: (α) = (β) on positive complexes, as chain maps over `ℤ`: the unit `x ↦ 1 ⊗ x`,
followed by the base change map, is the coefficient map of `μ`. -/
theorem posTr_chain :
    (NatTrans.mapHomologicalComplex (posTrUnitZ ρ) _).app
        (posComplex (TauCeti.ofDiscreteModule R' G M') H) ≫
        ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).map
          (posComplexBaseChangeHom ρ M' M μ hμ hμG H hH) ≫ (posComplexIntIso (R := R) M H).hom =
      (posComplexIntIso (R := R') M' H).hom ≫ posCoeffMap H (posTrCoeffZ μ hμG) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact posTr_fiber_square (ModuleCat.restrictScalars (algebraMap ℤ R')) (ModuleCat.extendScalars ρ)
    (ModuleCat.restrictScalars (algebraMap ℤ R)) (posTrUnitZ ρ)
    (resMap (TauCeti.ofDiscreteModule R' G M') H) (resMap (TauCeti.ofDiscreteModule R G M) H)
    _ _ (cochainsZAlongHom_comm ρ _ _ (TauCeti.ofDiscreteModule_isSmoothDiscrete R' G M')
      (TauCeti.ofDiscreteModule_isSmoothDiscrete R G M) (baseChangeCoeff ρ M' M μ hμ)
      (subgroupInclusion H) (baseChangeCoeff_equivariant ρ M' M μ hμ hμG))
    _ _ _ (resMap_comp_cochainsZRestrictScalarsIntIso_hom H _)
    _ _ _ (resMap_comp_cochainsZRestrictScalarsIntIso_hom H _)
    _ _ (resMap_comp_coeffCochainsZ H (posTrCoeffZ μ hμG))
    (posTr_cochainsZ ρ _ _ _ _ _ _ _ fun a => (one_smul R (μ a)).symm)
    (posTr_cochainsZ ρ _ _ _ _ _ _ _ fun a => (one_smul R (μ a)).symm)

/-- PROVED: **(α) = (β) for positive complexes.** For a `ρ`-semilinear `G`-equivariant
`μ : M' →+ M`, the unit `[x] ↦ [1 ⊗ x]` followed by the base change map of positive complexes,
read over `ℤ`, is the coefficient map of `μ` on the positive complexes over `ℤ`. -/
theorem posTr_alpha_eq_beta (i : ℤ)
    (x : (posComplex (TauCeti.ofDiscreteModule R' G M') H).homology i) :
    homologyPosComplexIntAddEquiv M H i
        ((HomologicalComplex.homologyMap (posComplexBaseChangeHom ρ M' M μ hμ hμG H hH) i).hom
          (posTrUnitH ρ _ i x)) =
      (HomologicalComplex.homologyMap (posCoeffMap H (posTrCoeffZ μ hμG)) i).hom
        (homologyPosComplexIntAddEquiv M' H i x) := by
  obtain ⟨z, rfl⟩ := posTrCls_surjective _ x
  rw [posTrUnitH_cls, posTrCls_hc', posTr_intEquiv_cls, posTr_intEquiv_cls, posTrCls_hc']
  exact posTrCls_congr _ (congrArg (fun f => (f.f i).hom z.1) (posTr_chain ρ M' M μ hμ hμG H hH))

end AlphaBeta

end ZInQ.Manuscript.RC.Even.AppE

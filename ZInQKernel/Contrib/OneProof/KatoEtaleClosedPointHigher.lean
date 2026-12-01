import ZInQKernel.Contrib.OneProof.KatoEtaleBaseChangeTriangle
import ZInQKernel.Contrib.OneProof.KatoEtaleCofiberCohomology

/-! Higher cohomology stalks of the second base-change component at a point.

For a left exact functor `G` and an exact functor `P`, call an object `X` acyclic
for `G` after `P` when `P (R^n G X) = 0` for all `n ≥ 1`. If every term of a
bounded-below complex `L` is acyclic in this sense, then the comparison
`Q (G L) ⟶ RG (Q L)` is an isomorphism on cohomology after `P`: one compares `L`
with an injective resolution `L ⟶ J` that is a degreewise monomorphism, and shows
that the exact cokernel complex stays exact after `P ∘ G` by splitting it into short
exact sequences of cycles and using the long exact cohomology sequences.

Applied to `G = j_{T*}` and `P` the stalk at `y`, and to the base-change square of
étale direct images, this gives that the second component of the base-change
triangle morphism is an isomorphism on all cohomology stalks at `y`, provided the
first component is and the inverse images along `t_U` of injective sheaves on `U`
are acyclic for `j_{T*}` at the stalk `y`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Acyclic

variable {A B E : Type*} [Category A] [Category B] [Category E] [Abelian A] [Abelian B] [Abelian E]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory E] [EnoughInjectives A]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  (P : B ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- An object in degree zero, as a bounded-below complex. -/
noncomputable def bcAcycSingle (X : A) : CochainComplex.Plus A :=
  ⟨(CochainComplex.singleFunctor A 0).obj X, ⟨0, inferInstance⟩⟩

instance bcAcycSingle_isStrictlyGE (X : A) : (bcAcycSingle X).obj.IsStrictlyGE 0 := by
  dsimp [bcAcycSingle]; infer_instance

/-- The degree-zero complex of a morphism. -/
noncomputable def bcAcycSingleMap {X Y : A} (f : X ⟶ Y) : bcAcycSingle X ⟶ bcAcycSingle Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor A 0).map f)

/-- `X` is acyclic for `G` after `P`: the higher derived functors of `G` at `X`
vanish after applying `P`. -/
def BcAcycAfter (X : A) : Prop :=
  ∀ n : ℤ, 1 ≤ n → IsZero (P.obj ((DerivedCategory.homologyFunctor B n).obj
    (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (bcAcycSingle X))))))

variable {G P}

omit [EnoughInjectives A] in
/-- The distinguished triangle of a short exact sequence, in the bounded-below
derived category. -/
theorem bcAcycSingle_triangle {S : ShortComplex A} (hS : S.ShortExact) :
    ∃ δ, Triangle.mk (DerivedCategory.Plus.Q.map (bcAcycSingleMap S.f))
      (DerivedCategory.Plus.Q.map (bcAcycSingleMap S.g)) δ ∈ distTriang _ := by
  let T := DerivedCategory.triangleOfSES (hS.map_of_exact (HomologicalComplex.single A (ComplexShape.up ℤ) 0))
  have hT : T ∈ distTriang _ := DerivedCategory.triangleOfSES_distinguished _
  let δ : DerivedCategory.Plus.Q.obj (bcAcycSingle S.X₃) ⟶
      (DerivedCategory.Plus.Q.obj (bcAcycSingle S.X₁))⟦(1 : ℤ)⟧ :=
    DerivedCategory.Plus.ι.preimage (T.mor₃ ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
        (DerivedCategory.Plus.Q.obj (bcAcycSingle S.X₁)))
  refine ⟨δ, ?_⟩
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : DerivedCategory.Plus.ι.map δ = _ := Functor.map_preimage DerivedCategory.Plus.ι _
    dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, h, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]

variable (G P) in
omit [PreservesFiniteLimits G] in
/-- The image under `P ∘ H^• ∘ RG` of the triangle of a short exact sequence. -/
theorem bcAcycSingle_triangle_RG {S : ShortComplex A} (hS : S.ShortExact) :
    ∃ δ, (DerivedCategory.Plus.ι.mapTriangle.obj (G.rightDerivedFunctorPlus.mapTriangle.obj
      (Triangle.mk (DerivedCategory.Plus.Q.map (bcAcycSingleMap S.f))
      (DerivedCategory.Plus.Q.map (bcAcycSingleMap S.g)) δ))) ∈ distTriang _ := by
  obtain ⟨δ, hδ⟩ := bcAcycSingle_triangle hS
  exact ⟨δ, DerivedCategory.Plus.ι.map_distinguished _
    (G.rightDerivedFunctorPlus.map_distinguished _ hδ)⟩

omit [HasDerivedCategory E] [PreservesFiniteLimits G] in
theorem bcAcycAfter_X₂ {S : ShortComplex A} (hS : S.ShortExact) (h₁ : BcAcycAfter G P S.X₁)
    (h₃ : BcAcycAfter G P S.X₃) : BcAcycAfter G P S.X₂ := by
  intro n hn
  obtain ⟨δ, hT⟩ := bcAcycSingle_triangle_RG G hS
  have hex := (DerivedCategory.HomologySequence.exact₂ _ hT n).map P
  exact hex.isZero_X₂ ((h₁ n hn).eq_of_src _ _) ((h₃ n hn).eq_of_tgt _ _)

omit [HasDerivedCategory E] [PreservesFiniteLimits G] in
theorem bcAcycAfter_X₃ {S : ShortComplex A} (hS : S.ShortExact) (h₁ : BcAcycAfter G P S.X₁)
    (h₂ : BcAcycAfter G P S.X₂) : BcAcycAfter G P S.X₃ := by
  intro n hn
  obtain ⟨δ, hT⟩ := bcAcycSingle_triangle_RG G hS
  have hex := (DerivedCategory.HomologySequence.exact₃ _ hT n (n + 1)).map P
  exact hex.isZero_X₂ ((h₂ n hn).eq_of_src _ _) ((h₁ (n + 1) (by lia)).eq_of_tgt _ _)

omit [HasDerivedCategory E] [PreservesFiniteLimits G] in
theorem bcAcycAfter_epi {S : ShortComplex A} (hS : S.ShortExact) (h₁ : BcAcycAfter G P S.X₁) :
    Epi (P.map ((DerivedCategory.homologyFunctor B 0).map (DerivedCategory.Plus.ι.map
      (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (bcAcycSingleMap S.g)))))) := by
  obtain ⟨δ, hT⟩ := bcAcycSingle_triangle_RG G hS
  have hex := (DerivedCategory.HomologySequence.exact₃ _ hT 0 1).map P
  exact hex.epi_f ((h₁ 1 le_rfl).eq_of_tgt _ _)

variable (P) in
/-- `P ∘ H^n` of the derived-category image of a map of bounded-below complexes is
the degree `n` cohomology of the map after applying `P` termwise. -/
noncomputable def bcAcycHomologyNatIso (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor B n ⋙ P ≅
      CochainComplex.Plus.ι B ⋙ P.mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor E _ n :=
  isoWhiskerRight (DerivedCategory.Plus.QCompιIso B) (DerivedCategory.homologyFunctor B n ⋙ P) ≪≫
    isoWhiskerLeft (CochainComplex.Plus.ι B ⋙ DerivedCategory.Q)
      (mapDerivedCategoryHomologyIso P n).symm ≪≫
    isoWhiskerLeft (CochainComplex.Plus.ι B)
      (isoWhiskerRight P.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor E n)) ≪≫
    isoWhiskerLeft (CochainComplex.Plus.ι B ⋙ P.mapHomologicalComplex _)
      (DerivedCategory.homologyFunctorFactors E n)

variable (P) in
theorem bcAcyc_isIso_iff {K L : CochainComplex.Plus B} (φ : K ⟶ L) (n : ℤ) :
    IsIso (P.map ((DerivedCategory.homologyFunctor B n).map (DerivedCategory.Plus.ι.map
      (DerivedCategory.Plus.Q.map φ)))) ↔
      QuasiIsoAt ((P.mapHomologicalComplex _).map φ.hom) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (MorphismProperty.isomorphisms E).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (bcAcycHomologyNatIso P n) (Arrow.mk φ))

variable (P) in
theorem bcAcyc_epi_iff {K L : CochainComplex.Plus B} (φ : K ⟶ L) (n : ℤ) :
    Epi (P.map ((DerivedCategory.homologyFunctor B n).map (DerivedCategory.Plus.ι.map
      (DerivedCategory.Plus.Q.map φ)))) ↔
      Epi (HomologicalComplex.homologyMap ((P.mapHomologicalComplex _).map φ.hom) n) :=
  (MorphismProperty.epimorphisms E).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (bcAcycHomologyNatIso P n) (Arrow.mk φ))

variable (G P) in
/-- Degree-zero cohomology of `P ∘ G` applied termwise to a degree-zero complex. -/
noncomputable def bcAcycSingleHomologyIso :
    HomologicalComplex.single A (ComplexShape.up ℤ) 0 ⋙ G.mapHomologicalComplex _ ⋙
      P.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor E _ 0 ≅ G ⋙ P :=
  isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex G _ 0)
      (P.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor E _ 0) ≪≫
    isoWhiskerLeft G (isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex P _ 0)
      (HomologicalComplex.homologyFunctor E _ 0) ≪≫
      isoWhiskerLeft P (HomologicalComplex.homologyFunctorSingleIso E _ 0) ≪≫ P.rightUnitor)

theorem bcAcycAfter_epi_map {S : ShortComplex A} (hS : S.ShortExact) (h₁ : BcAcycAfter G P S.X₁) :
    Epi (P.map (G.map S.g)) := by
  have he := bcAcycAfter_epi (G := G) (P := P) hS h₁
  let F0 := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor B 0 ⋙ P
  have hnat := G.rightDerivedFunctorPlusUnit.naturality (bcAcycSingleMap S.g)
  have w := congrArg F0.map hnat
  simp only [Functor.map_comp] at w
  have i₂ : IsIso (F0.map (G.rightDerivedFunctorPlusUnit.app (bcAcycSingle S.X₂))) := by
    have := rightDerivedFunctorPlusUnit_homology_zero_isIso G (bcAcycSingle S.X₂)
    change IsIso (P.map ((DerivedCategory.homologyFunctor B 0).map (DerivedCategory.Plus.ι.map _)))
    infer_instance
  have i₃ : IsIso (F0.map (G.rightDerivedFunctorPlusUnit.app (bcAcycSingle S.X₃))) := by
    have := rightDerivedFunctorPlusUnit_homology_zero_isIso G (bcAcycSingle S.X₃)
    change IsIso (P.map ((DerivedCategory.homologyFunctor B 0).map (DerivedCategory.Plus.ι.map _)))
    infer_instance
  have e1 : Epi (F0.map (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map
      (bcAcycSingleMap S.g)))) := by
    have : Epi (F0.map ((DerivedCategory.Plus.Q).map (G.mapCochainComplexPlus.map
        (bcAcycSingleMap S.g))) ≫ F0.map (G.rightDerivedFunctorPlusUnit.app (bcAcycSingle S.X₃))) := by
      erw [w]
      have he' : Epi (F0.map ((DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map
        (bcAcycSingleMap S.g))) := he
      exact epi_comp _ _
    have h' := epi_comp (F0.map ((DerivedCategory.Plus.Q).map (G.mapCochainComplexPlus.map
        (bcAcycSingleMap S.g))) ≫ F0.map (G.rightDerivedFunctorPlusUnit.app (bcAcycSingle S.X₃)))
      (inv (F0.map (G.rightDerivedFunctorPlusUnit.app (bcAcycSingle S.X₃))))
    simpa using h'
  have e2 := (bcAcyc_epi_iff P _ 0).mp e1
  exact ((MorphismProperty.epimorphisms E).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (bcAcycSingleHomologyIso G P) (Arrow.mk S.g))).mp e2

omit [PreservesFiniteLimits G] in
theorem bcAcycSingle_unit_isIso {X : A} (hX : Injective X) :
    IsIso (G.rightDerivedFunctorPlusUnit.app (bcAcycSingle X)) := by
  let X' : InjectiveObject A := ⟨X, hX⟩
  let K' : CochainComplex.Plus (InjectiveObject A) :=
    ⟨(HomologicalComplex.single (InjectiveObject A) (ComplexShape.up ℤ) 0).obj X', 0, by
      infer_instance⟩
  let e : (InjectiveObject.ι A).mapCochainComplexPlus.obj K' ≅ bcAcycSingle X :=
    (CochainComplex.Plus.fullyFaithfulι _).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex (InjectiveObject.ι A) _ 0).app X')
  have h := G.rightDerivedFunctorPlusUnit.naturality e.hom
  have : IsIso ((G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map e.hom ≫
      G.rightDerivedFunctorPlusUnit.app (bcAcycSingle X)) := by
    rw [h]; dsimp only [K']; infer_instance
  exact IsIso.of_isIso_comp_left ((G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map e.hom) _

omit [PreservesFiniteLimits G] in
theorem bcAcycAfter_of_injective {X : A} (hX : Injective X) : BcAcycAfter G P X := by
  intro n hn
  have := bcAcycSingle_unit_isIso (G := G) hX
  refine IsZero.of_iso ?_ (P.mapIso ((DerivedCategory.homologyFunctor B n).mapIso
    (DerivedCategory.Plus.ι.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app (bcAcycSingle X))).symm)) ≪≫
    (bcAcycHomologyNatIso P n).app (G.mapCochainComplexPlus.obj (bcAcycSingle X)))
  apply ShortComplex.isZero_homology_of_isZero_X₂
  exact P.map_isZero (G.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)))

omit [PreservesFiniteLimits G] in
theorem bcAcycAfter_of_isZero {X : A} (hX : IsZero X) : BcAcycAfter G P X :=
  bcAcycAfter_of_injective (hX.injective)

omit [HasDerivedCategory A] [EnoughInjectives A] in
theorem bcAcyc_epi_toCycles (C : CochainComplex A ℤ) (i j : ℤ) (h : i + 1 = j) (hC : C.ExactAt j) :
    Epi (C.toCycles i j) := by
  have hex := (C.exactAt_iff' i j (j + 1) (by simp; lia) (by simp)).mp hC
  have := hex.epi_toCycles
  let e' := C.cyclesIsoSc' i j (j + 1) (by simp; lia) (by simp)
  have e : C.toCycles i j ≫ e'.hom = (C.sc' i j (j + 1)).toCycles :=
    C.toCycles_cyclesIsoSc'_hom i j (j + 1) _ _
  have e2 : C.toCycles i j = (C.sc' i j (j + 1)).toCycles ≫ e'.inv := by
    rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e2]
  exact epi_comp _ _

/-- The short exact sequence `0 ⟶ Z^i ⟶ C^i ⟶ Z^j ⟶ 0` of an exact complex. -/
noncomputable def bcAcycCyclesSC (C : CochainComplex A ℤ) (i j : ℤ) : ShortComplex A :=
  ShortComplex.mk (C.iCycles i) (C.toCycles i j) (by
    rw [← cancel_mono (C.iCycles j)]; simp)

omit [HasDerivedCategory A] [EnoughInjectives A] in
theorem bcAcycCyclesSC_shortExact (C : CochainComplex A ℤ) (i j : ℤ) (h : i + 1 = j)
    (hC : C.ExactAt j) : (bcAcycCyclesSC C i j).ShortExact := by
  have := bcAcyc_epi_toCycles C i j h hC
  refine ShortComplex.ShortExact.mk' ?_ (by dsimp [bcAcycCyclesSC]; infer_instance)
    (by dsimp [bcAcycCyclesSC]; infer_instance)
  let T' := ShortComplex.mk (C.iCycles i) (C.d i j) (C.iCycles_d i j)
  have hT' : T'.Exact := T'.exact_of_f_is_kernel (C.cyclesIsKernel i j (by simp; lia))
  let φ : bcAcycCyclesSC C i j ⟶ T' :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := C.iCycles j
      comm₁₂ := by simp [bcAcycCyclesSC, T']
      comm₂₃ := by simp [bcAcycCyclesSC, T'] }
  have : Mono φ.τ₃ := by change Mono (C.iCycles j); infer_instance
  have : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hT'

omit [PreservesFiniteLimits G] in
/-- The cycles of a bounded-below exact complex whose terms are acyclic are acyclic. -/
theorem bcAcycAfter_cycles (C : CochainComplex A ℤ) (b : ℤ) (hb : ∀ m < b, IsZero (C.X m))
    (hC : C.Acyclic) (hX : ∀ m, BcAcycAfter G P (C.X m)) (m : ℤ) :
    BcAcycAfter G P (C.cycles m) := by
  by_cases hm : m < b
  · exact bcAcycAfter_of_isZero (IsZero.of_mono (C.iCycles m) (hb m hm))
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b - 1 + k := ⟨(m - (b - 1)).toNat, by lia⟩
    clear hm
    induction k with
    | zero =>
      exact bcAcycAfter_of_isZero (IsZero.of_mono (C.iCycles _) (hb _ (by lia)))
    | succ k ih =>
      have hS := bcAcycCyclesSC_shortExact C (b - 1 + k) (b - 1 + ((k + 1 : ℕ) : ℤ)) (by push_cast; ring)
        (hC _)
      exact bcAcycAfter_X₃ hS ih (hX _)

/-- A bounded-below exact complex whose terms are acyclic for `G` after `P` stays
exact after applying `G` then `P` termwise. -/
theorem bcAcyc_core (C : CochainComplex A ℤ) (b : ℤ) (hb : ∀ m < b, IsZero (C.X m))
    (hC : C.Acyclic) (hX : ∀ m, BcAcycAfter G P (C.X m)) :
    (((G ⋙ P).mapHomologicalComplex (ComplexShape.up ℤ)).obj C).Acyclic := by
  intro m
  rw [HomologicalComplex.exactAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp)]
  let F := G ⋙ P
  let T' := ShortComplex.mk (C.iCycles m) (C.d m (m + 1)) (C.iCycles_d m (m + 1))
  have hT' : T'.Exact := T'.exact_of_f_is_kernel (C.cyclesIsKernel m (m + 1) (by simp))
  have hT'F : (T'.map F).Exact := hT'.map_of_mono_of_preservesKernel F
    (by dsimp [T']; infer_instance) inferInstance
  let φ : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).sc' (m - 1) m (m + 1) ⟶ T'.map F :=
    { τ₁ := F.map (C.toCycles (m - 1) m), τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := by
        dsimp [T']
        rw [Category.comp_id, ← F.map_comp, C.toCycles_i]
      comm₂₃ := by dsimp [T']; simp }
  have hS := bcAcycCyclesSC_shortExact C (m - 1) m (by lia) (hC _)
  have : Epi φ.τ₁ := bcAcycAfter_epi_map hS (bcAcycAfter_cycles C b hb hC hX (m - 1))
  have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hT'F

omit [HasDerivedCategory A] [EnoughInjectives A] in
theorem bcAcyc_quasiIsoAt_of_shortExact {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    (h₃ : S.X₃.Acyclic) (q : ℤ) : QuasiIsoAt S.f q := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (HomologicalComplex.homologyMap S.f q) :=
    (hS.homology_exact₁ (q - 1) q (by simp)).mono_g
      (((S.X₃.exactAt_iff_isZero_homology _).mp (h₃ _)).eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f q) :=
    (hS.homology_exact₂ q).epi_f (((S.X₃.exactAt_iff_isZero_homology _).mp (h₃ _)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The comparison `Q (G L) ⟶ RG (Q L)` is an isomorphism on cohomology after `P`
when every term of the bounded-below complex `L` is acyclic for `G` after `P`. -/
theorem bcAcyc_unit_isIso (L : CochainComplex.Plus A) (hL : ∀ m, BcAcycAfter G P (L.obj.X m))
    (q : ℤ) :
    IsIso (P.map ((DerivedCategory.homologyFunctor B q).map
      (DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app L)))) := by
  obtain ⟨b, hb⟩ := L.2
  have : L.obj.IsStrictlyGE b := hb
  obtain ⟨J, i, _, hqis, hJinj, hJge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective L.obj (b - 1) b
  let J' : CochainComplex.Plus A := ⟨J, b - 1, hJge⟩
  let i' : L ⟶ J' := ObjectProperty.homMk i
  let F := G ⋙ P
  -- the unit is an isomorphism at the injective complex
  let JI : CochainComplex (InjectiveObject A) ℤ :=
    HomologicalComplex.liftObjectProperty _ J hJinj
  have hJI : JI.IsStrictlyGE (b - 1) := by
    rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
  have iJ : IsIso (G.rightDerivedFunctorPlusUnit.app J') := by
    have : IsIso (G.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι A).mapCochainComplexPlus.obj ⟨JI, b - 1, hJI⟩)) := inferInstance
    exact this
  -- the cokernel short exact sequence
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
    inferInstance inferInstance
  have hSm : ∀ m, (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) m)).ShortExact :=
    fun m => hS.map_of_exact _
  have hM : ∀ m, BcAcycAfter G P (S.X₃.X m) := fun m =>
    bcAcycAfter_X₃ (hSm m) (hL m) (bcAcycAfter_of_injective (hJinj m))
  have hMb : ∀ m < b - 1, IsZero (S.X₃.X m) := fun m hm => by
    have := (hSm m).epi_g
    exact IsZero.of_epi ((S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) m)).g)
      (J.isZero_of_isStrictlyGE (b - 1) m hm)
  have hMac : S.X₃.Acyclic := hS.acyclic_X₃ hqis
  have hcore := bcAcyc_core (G := G) (P := P) S.X₃ (b - 1) hMb hMac hM
  -- the short exact sequence after `F`
  have hSF : (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro m
    have h := hSm m
    have : Epi (F.map (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) m)).g) :=
      bcAcycAfter_epi_map h (hL m)
    have : Mono (F.map (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) m)).f) := by
      have := h.mono_f; infer_instance
    exact ShortComplex.ShortExact.mk' (h.exact.map_of_mono_of_preservesKernel F h.mono_f
      inferInstance) (by assumption) (by assumption)
  have hFq : QuasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map i) q :=
    bcAcyc_quasiIsoAt_of_shortExact hSF hcore q
  -- conclusion by naturality of the unit
  let F0 := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor B q ⋙ P
  have w := congrArg F0.map (G.rightDerivedFunctorPlusUnit.naturality i')
  simp only [Functor.map_comp] at w
  have i₁ : IsIso (F0.map ((G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map i')) :=
    (bcAcyc_isIso_iff P (G.mapCochainComplexPlus.map i') q).mpr hFq
  have i₂ : IsIso (F0.map (G.rightDerivedFunctorPlusUnit.app J')) := by
    change IsIso (P.map ((DerivedCategory.homologyFunctor B q).map (DerivedCategory.Plus.ι.map _)))
    infer_instance
  have : IsIso (DerivedCategory.Plus.Q.map i') :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso A) i' hqis
  have i₃ : IsIso (F0.map ((DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map i')) := by
    change IsIso (P.map ((DerivedCategory.homologyFunctor B q).map (DerivedCategory.Plus.ι.map
      (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i')))))
    infer_instance
  have : IsIso (F0.map (G.rightDerivedFunctorPlusUnit.app L) ≫
      F0.map ((DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map i')) := by
    rw [← w]; infer_instance
  exact IsIso.of_isIso_comp_right (F0.map (G.rightDerivedFunctorPlusUnit.app L))
    (F0.map ((DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map i'))

end Acyclic

section Etale

noncomputable local instance closedPointHigherDerivedCat (X : Scheme.{u}) : HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

noncomputable local instance closedPointHigherDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (t : T ⟶ Y)
  (jT : TU ⟶ T) [IsOpenImmersion jT] (tU : TU ⟶ U) (hsq : jT ≫ t = tU ≫ j) (y : T)

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
/-- Naturality of the second base-change component in the complex. -/
theorem etaleClosedPtHigher_hom₂_naturality {K K' : CochainComplex.Plus (EtaleAb U)} (a : K ⟶ K') :
    etaleBaseChangeHom₂ j t jT tU hsq K ≫
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map a)) =
    (etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map a)) ≫
      etaleBaseChangeHom₂ j t jT tU hsq K' := by
  let u := (etaleInverseImage tU).rightDerivedFunctorPlusUnit
  have h2 : inv (u.app K) ≫ DerivedCategory.Plus.Q.map
      ((etaleInverseImage tU).mapCochainComplexPlus.map a) =
      (etaleInverseImage tU).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫
        inv (u.app K') := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact u.naturality a
  have h1 := (etaleDerivedBaseChange j t jT tU hsq).naturality (DerivedCategory.Plus.Q.map a)
  dsimp only [Functor.comp_map] at h1
  simp only [etaleBaseChangeHom₂, Category.assoc, ← Functor.map_comp]
  rw [h2, Functor.map_comp, ← Category.assoc, ← h1, Category.assoc]

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
/-- The second base-change component is an isomorphism on cohomology stalks at `y`
for every bounded-below complex, given the first component is, and given that
inverse images of injectives on `U` are acyclic for `jT_*` at the stalk `y`. -/
theorem etaleBaseChangeHom₂_stalk_isIso_of_acyclic_complex
    (h1 : ∀ (K : CochainComplex.Plus (EtaleAb U)) (q : ℤ),
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ j t jT tU hsq K)))))
    (hacyc : ∀ (I : EtaleAb U), Injective I → ∀ n : ℤ, 1 ≤ n →
      IsZero ((etaleStalk T y).obj ((DerivedCategory.homologyFunctor (EtaleAb T) n).obj
        (DerivedCategory.Plus.ι.obj ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero TU ((etaleInverseImage tU).obj I))))))))
    (K : CochainComplex.Plus (EtaleAb U)) (q : ℤ) :
    IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
      (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ j t jT tU hsq K)))) := by
  let P := etaleStalk T y
  let F0 := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (EtaleAb T) q ⋙ P
  obtain ⟨n, hn⟩ := K.2
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let K' := (InjectiveObject.ι (EtaleAb U)).mapCochainComplexPlus.obj I
  -- the statement for the injective complex `K'`
  have hK' : IsIso (F0.map (etaleBaseChangeHom₂ j t jT tU hsq K')) := by
    have hc := congrArg F0.map (etaleBaseChangeHom_comm j t jT tU hsq K')
    simp only [Functor.map_comp] at hc
    have iX : IsIso (F0.map ((etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K'))) := by
      have : IsIso ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K') := by
        dsimp only [K']; infer_instance
      change IsIso (P.map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
        (DerivedCategory.Plus.ι.map _)))
      infer_instance
    have iφ : IsIso (F0.map (etaleBaseChangeHom₁ j t jT tU hsq K')) := h1 K' q
    have hL : ∀ m, BcAcycAfter (etaleDirectImage jT AddCommGrpCat.{u}) P
        (((etaleInverseImage tU).mapCochainComplexPlus.obj K').obj.X m) := by
      intro m n hn
      have hI : Injective (K'.obj.X m) :=
        (inferInstance : Injective ((InjectiveObject.ι (EtaleAb U)).obj (I.obj.X m)))
      exact hacyc (K'.obj.X m) hI n hn
    have iY : IsIso (F0.map ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleInverseImage tU).mapCochainComplexPlus.obj K'))) :=
      bcAcyc_unit_isIso (G := etaleDirectImage jT AddCommGrpCat.{u}) (P := P) _ hL q
    have : IsIso (F0.map ((etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K')) ≫
        F0.map (etaleBaseChangeHom₂ j t jT tU hsq K')) := by
      rw [hc]; infer_instance
    exact IsIso.of_isIso_comp_left (F0.map ((etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K'))) _
  -- transport along the quasi-isomorphism `K ⟶ K'`
  have hw := congrArg F0.map (etaleClosedPtHigher_hom₂_naturality j t jT tU hsq a)
  simp only [Functor.map_comp] at hw
  have : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso (EtaleAb U)) a ha
  have : IsIso (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map a)) := by
    apply Localization.inverts _ (CochainComplex.Plus.quasiIso (EtaleAb TU))
    rw [CochainComplex.Plus.quasiIso_iff]
    have : QuasiIso a.hom := ha
    change QuasiIso (((etaleInverseImage tU).mapHomologicalComplex _).map a.hom)
    infer_instance
  have i₁ : IsIso (F0.map ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map a)))) := by
    change IsIso (P.map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
      (DerivedCategory.Plus.ι.map _)))
    infer_instance
  have i₂ : IsIso (F0.map ((etaleInverseImage t).rightDerivedFunctorPlus.map
      ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map a)))) := by
    change IsIso (P.map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
      (DerivedCategory.Plus.ι.map _)))
    infer_instance
  have : IsIso (F0.map (etaleBaseChangeHom₂ j t jT tU hsq K) ≫
      F0.map ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map a)))) := by
    rw [hw]; infer_instance
  exact IsIso.of_isIso_comp_right (F0.map (etaleBaseChangeHom₂ j t jT tU hsq K))
    (F0.map ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map a))))

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
theorem etaleBaseChangeHom₂_stalk_isIso_of_acyclic
    (h1 : ∀ (K : CochainComplex.Plus (EtaleAb U)) (q : ℤ),
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ j t jT tU hsq K)))))
    (hacyc : ∀ (I : EtaleAb U), Injective I → ∀ n : ℤ, 1 ≤ n →
      IsZero ((etaleStalk T y).obj ((DerivedCategory.homologyFunctor (EtaleAb T) n).obj
        (DerivedCategory.Plus.ι.obj ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero TU ((etaleInverseImage tU).obj I))))))))
    (F : EtaleAb U) (q : ℤ) :
    IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
      (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U F))))) :=
  etaleBaseChangeHom₂_stalk_isIso_of_acyclic_complex j t jT tU hsq y h1 hacyc _ q

end Etale

end ZInQ.Manuscript.RC.KatoSupport

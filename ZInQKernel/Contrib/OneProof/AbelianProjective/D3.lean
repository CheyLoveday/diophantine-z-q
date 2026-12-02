import ZInQKernel.Contrib.OneProof.AbelianProjective.Interfaces
import ZInQKernel.Contrib.OneProof.AbelianProjective.Utils

/-!
# `D3`: an invertible sheaf satisfying the fibre condition at every prime

Given the data `P` of `D1` such that every `P.L i` has a nonzero section on every fibre, the
tensor product `L` of the `P.L i` satisfies `FibreCond` at every prime `p` of `R`.

Fix `p`, let `k` be the algebraic closure of the residue field and `X'` the geometric fibre. It is
an abelian variety over `k`: proper, smooth, integral, with the group structure pulled back from the
false elliptic curve, commutative by rigidity. Some `W i` meets the fibre; the pullback of `P.s i`
vanishes exactly off the preimage of `W i`, which is affine. For every other index the hypothesis
gives a nonzero section on the fibre over the residue field, which stays nonzero after the base
change to `k`. The tensor product `θ` of these sections is a section of the pullback of `L` whose
zero locus misses the generic point and whose complement lies in an affine open. Then:

* frames of the cube of the pullback of `L` exist (`θ ≠ 0`, theorem of the square), hence a
  projective presentation;
* the translation stabilizer of the zero locus of `θ` is finite (after translating by a rational
  point off the zero locus), and the zero locus of `θ ^ (m + 1)` is that of `θ`; hence every
  presentation of `L ^ (3 (m + 1))` on the fibre is finite.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Y3Buzzard.AbProj

/-! ## 1. Tensor products indexed by `Fin (m + 1)` -/

section FinTensor

variable {X : Scheme.{0}}

/-- `M 0 ⊗ (M 1 ⊗ (⋯ ⊗ M m))`. -/
def tensorFin : ∀ m : ℕ, (Fin (m + 1) → X.Modules) → X.Modules
  | 0, M => M 0
  | m + 1, M => M 0 ⊗ tensorFin m fun i => M i.succ

theorem isInvertible_tensorFin : ∀ (m : ℕ) (M : Fin (m + 1) → X.Modules),
    (∀ i, (M i).IsInvertible) → (tensorFin m M).IsInvertible
  | 0, _, h => h 0
  | m + 1, _, h => (h 0).tensor (isInvertible_tensorFin m _ fun i => h i.succ)

/-- Pullback commutes with `tensorFin`. -/
def pullbackTensorFinIso {Y : Scheme.{0}} (g : Y ⟶ X) : ∀ (m : ℕ) (M : Fin (m + 1) → X.Modules),
    (Scheme.Modules.pullback g).obj (tensorFin m M) ≅
      tensorFin m fun i => (Scheme.Modules.pullback g).obj (M i)
  | 0, _ => Iso.refl _
  | m + 1, M => Scheme.Modules.pullbackTensorObjIsoFLT g _ _ ≪≫
      whiskerLeftIso _ (pullbackTensorFinIso g m fun i => M i.succ)

/-- The tensor product of sections. -/
def sectionTensorFin : ∀ (m : ℕ) {M : Fin (m + 1) → X.Modules}, (∀ i, 𝟙_ X.Modules ⟶ M i) →
    (𝟙_ X.Modules ⟶ tensorFin m M)
  | 0, _, θ => θ 0
  | m + 1, _, θ => (λ_ (𝟙_ X.Modules)).inv ≫ (θ 0 ⊗ₘ sectionTensorFin m fun i => θ i.succ)

theorem zeroSchemeIdeal_sectionTensorFin_succ (m : ℕ) {M : Fin (m + 2) → X.Modules}
    (hM : ∀ i, (M i).IsInvertible) (θ : ∀ i, 𝟙_ X.Modules ⟶ M i) :
    Scheme.Modules.zeroSchemeIdeal (sectionTensorFin (m + 1) θ) =
      Scheme.Modules.zeroSchemeIdeal (θ 0) *
        Scheme.Modules.zeroSchemeIdeal (sectionTensorFin m fun i => θ i.succ) :=
  (hM 0).zeroSchemeIdeal_tensorHom (isInvertible_tensorFin m _ fun i => hM i.succ) _ _

/-- The zero locus of a tensor product of sections is the union of the zero loci. -/
theorem mem_support_sectionTensorFin : ∀ (m : ℕ) {M : Fin (m + 1) → X.Modules}
    (_ : ∀ i, (M i).IsInvertible) (θ : ∀ i, 𝟙_ X.Modules ⟶ M i) (x : X),
    x ∈ (Scheme.Modules.zeroSchemeIdeal (sectionTensorFin m θ)).support ↔
      ∃ i, x ∈ (Scheme.Modules.zeroSchemeIdeal (θ i)).support
  | 0, _, _, θ, x => ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by rwa [Fin.fin_one_eq_zero i] at hi⟩
  | m + 1, M, hM, θ, x => by
    have IH := mem_support_sectionTensorFin m (fun i => hM i.succ) (fun i => θ i.succ) x
    rw [zeroSchemeIdeal_sectionTensorFin_succ m hM θ, Scheme.IdealSheafData.support_mul,
      Fin.exists_fin_succ, ← IH]
    exact Iff.rfl

end FinTensor

/-! ## 2. Generic points and zero loci -/

/-- A closed subset with nonempty complement misses the generic point. -/
theorem genericPoint_notMem_of_compl_nonempty {X : Scheme.{0}} [IrreducibleSpace X] (Z : Set X)
    (hZ : IsClosed Z) (h : Zᶜ.Nonempty) : genericPoint X ∉ Z := fun hg => by
  obtain ⟨y, hy⟩ := h
  exact hy (((genericPoint_spec X).mem_closed_set_iff hZ).1 hg (Set.mem_univ y))

/-- The pullback of the zero section is zero. -/
theorem pullbackSectionFLT_zero {X Y : Scheme.{0}} (F : Y ⟶ X) (M : X.Modules) :
    Scheme.Modules.pullbackSectionFLT F (0 : 𝟙_ X.Modules ⟶ M) = 0 := by
  have : (Scheme.Modules.pullback F).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction F).isLeftAdjoint
  have h0 := Functor.map_zero (Scheme.Modules.pullback F) (𝟙_ X.Modules) M
  unfold Scheme.Modules.pullbackSectionFLT
  exact (congrArg (fun g => (Scheme.Modules.pullbackUnitIso F).inv ≫ g) h0).trans
    Limits.comp_zero

/-- A section whose zero locus misses the generic point is nonzero. -/
theorem ne_zero_of_genericPoint_notMem {X : Scheme.{0}} [IrreducibleSpace X] {M : X.Modules}
    (hM : M.IsInvertible) (s : 𝟙_ X.Modules ⟶ M)
    (h : genericPoint X ∉ (Scheme.Modules.zeroSchemeIdeal s).support) : s ≠ 0 := by
  rintro rfl
  apply h
  have := (hM.pullbackSection_eq_zero_iff_mem_support 0
    (X.fromSpecResidueField (genericPoint X))).1 (pullbackSectionFLT_zero _ M)
  convert this using 1
  exact (Scheme.fromSpecResidueField_apply _ _).symm

/-! ## 3. Translations on a group scheme over a field -/

section Translation

variable {k : Type} [Field k] {X : Scheme.{0}} (t : X ⟶ Spec (CommRingCat.of k))
  [GrpObj (Over.mk t)]

/-- Translation by a rational point. -/
def transl (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : Over.mk t ⟶ Over.mk t :=
  𝟙 (Over.mk t) * (SemiCartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)

theorem comp_transl' {Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Over.mk t)
    (b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    f ≫ transl t b = f * (SemiCartesianMonoidalCategory.toUnit Y ≫ b) := by
  rw [transl, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    SemiCartesianMonoidalCategory.comp_toUnit]

theorem comp_transl (a z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    z ≫ transl t a = z * a := by
  have h1 : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) =
      𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
    SemiCartesianMonoidalCategory.toUnit_unique _ _
  rw [comp_transl', h1, Category.id_comp]

theorem transl_comp_transl (a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    transl t a ≫ transl t b = transl t (a * b) := by
  rw [comp_transl']
  simp only [transl]
  rw [mul_assoc, ← MonObj.comp_mul]

theorem transl_one : transl t 1 = 𝟙 (Over.mk t) := by
  rw [transl, MonObj.comp_one, mul_one]

theorem isIso_transl (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    IsIso (transl t a) :=
  ⟨⟨transl t a⁻¹, by rw [transl_comp_transl, mul_inv_cancel, transl_one],
    by rw [transl_comp_transl, inv_mul_cancel, transl_one]⟩⟩

theorem transl_left_apply (a z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    (transl t a).left ((Over.Hom.left z) (IsLocalRing.closedPoint k)) =
      (Over.Hom.left (z * a)) (IsLocalRing.closedPoint k) := by
  rw [← comp_transl t a z, Over.comp_left]
  rfl

/-- In a commutative group, the stabilizer of `Z` stabilizes every translate of `Z`. -/
theorem stab_subset_stab_transl [IsCommMonObj (Over.mk t)] (Z : Set X)
    (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
        (Over.Hom.left z) (IsLocalRing.closedPoint k) ∈ Z ↔
          (Over.Hom.left (z * x)) (IsLocalRing.closedPoint k) ∈ Z} ⊆
      {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
        (Over.Hom.left z) (IsLocalRing.closedPoint k) ∈ (transl t a).left ⁻¹' Z ↔
          (Over.Hom.left (z * x)) (IsLocalRing.closedPoint k) ∈ (transl t a).left ⁻¹' Z} := by
  intro x hx z
  simp only [Set.mem_preimage, transl_left_apply]
  rw [hx (z * a), mul_right_comm]

/-- The translation stabilizer of a closed subset with nonempty complement contained in an affine
open is finite. -/
theorem finite_stab [IsAlgClosed k] [IsProper t] [IsCommMonObj (Over.mk t)] (Z : Set X)
    (hZ : IsClosed Z) (U : X.Opens) (hU : IsAffineOpen U) (hZU : Zᶜ ⊆ U) (hne : Zᶜ.Nonempty) :
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
        (Over.Hom.left z) (IsLocalRing.closedPoint k) ∈ Z ↔
          (Over.Hom.left (z * x)) (IsLocalRing.closedPoint k) ∈ Z}.Finite := by
  have := jacobsonSpace_of_locallyOfFiniteType t
  obtain ⟨y, hyZ, hy⟩ :=
    jacobsonSpace_iff_locallyClosed.1 this Zᶜ hne hZ.isOpen_compl.isLocallyClosed
  obtain ⟨a, ha⟩ :=
    exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k t y (mem_closedPoints_iff.1 hy)
  have := isIso_transl t a
  refine (Scheme.finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen
    k t ((transl t a).left ⁻¹' Z) (hZ.preimage (transl t a).left.continuous)
    ((transl t a).left ⁻¹ᵁ U) (hU.preimage _) (fun w hw => hZU hw) ?_).subset
    (stab_subset_stab_transl t Z a)
  rw [Set.mem_preimage, transl_left_apply, one_mul, ha]
  exact hyZ

end Translation

/-! ## 4. Powers of a section -/

section Powers

variable {X : Scheme.{0}} {L : X.Modules}

/-- `θ ^ (n + 1)`, a section of `L ^ (n + 1)`. -/
def sectionPow (θ : 𝟙_ X.Modules ⟶ L) : ∀ n : ℕ, 𝟙_ X.Modules ⟶ L.tensorPowFLT (n + 1)
  | 0 => θ ≫ (λ_ L).inv ≫
      eqToHom (by rw [Scheme.Modules.tensorPow_succFLT, Scheme.Modules.tensorPow_zeroFLT])
  | n + 1 => (λ_ (𝟙_ X.Modules)).inv ≫ (sectionPow θ n ⊗ₘ θ) ≫
      eqToHom (Scheme.Modules.tensorPow_succFLT L (n + 1)).symm

theorem support_sectionPow (hL : L.IsInvertible) (θ : 𝟙_ X.Modules ⟶ L) : ∀ n : ℕ,
    (Scheme.Modules.zeroSchemeIdeal (sectionPow θ n)).support =
      (Scheme.Modules.zeroSchemeIdeal θ).support
  | 0 => by rw [sectionPow, Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso]
  | n + 1 => by
    rw [sectionPow, ← Category.assoc, Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso,
      (hL.tensorPowFLT (n + 1)).zeroSchemeIdeal_tensorHom hL, Scheme.IdealSheafData.support_mul,
      support_sectionPow hL θ n, sup_idem]

end Powers

/-! ## 5. The fibre condition on an abelian variety -/

/-- On an abelian variety over an algebraically closed field, an invertible sheaf with a section
whose zero locus misses the generic point and has complement inside an affine open satisfies the
two clauses of the fibre condition. -/
theorem fibreCond_of_section {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (t : X ⟶ Spec (CommRingCat.of k)) [IsProper t] [Smooth t] [GeometricallyConnected t]
    [AlgebraicGeometry.IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : L.IsInvertible) (θ : 𝟙_ X.Modules ⟶ L) (V : X.Opens)
    (hV : IsAffineOpen V)
    (hθV : ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X)ᶜ ⊆ V)
    (hgen : genericPoint X ∉ (Scheme.Modules.zeroSchemeIdeal θ).support) :
    (∃ N : ℕ, Nonempty ((L.tensorPowFLT 3).ProjPresentation t N)) ∧
      ∀ (m N : ℕ) (P : (L.tensorPowFLT (3 * (m + 1))).ProjPresentation t N),
        IsFinite P.toProj := by
  have hsq := fun (M : X.Modules) (hM : M.IsInvertible) =>
    Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso k t ‹_› ‹_› ‹_› M hM
  refine ⟨?_, fun m N P => ?_⟩
  · obtain ⟨N, σ, U, hU, hσ⟩ :=
      Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso k t L
        hL (hsq L hL) θ (ne_zero_of_genericPoint_notMem hL θ hgen)
    obtain ⟨𝔓, -, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top t
      (L.tensorPowFLT 3) N σ U hU fun i W hW => hσ i le_top hW
    exact ⟨N, ⟨𝔓⟩⟩
  · have hL' := hL.tensorPowFLT (m + 1)
    let e : L.tensorPowFLT (3 * (m + 1)) ≅ (L.tensorPowFLT (m + 1)).tensorPowFLT 3 :=
      eqToIso (by rw [Nat.mul_comm]) ≪≫ (tensorPowFLTMulIso L (m + 1) 3).symm
    have hfin :=
      Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff
        k t (L.tensorPowFLT (m + 1)) hL' (hsq _ hL') (sectionPow θ m) ?_ (ProjPresentation.ofIso e P)
    · rwa [ProjPresentation.ofIso_toProj] at hfin
    · have hZ := support_sectionPow hL θ m
      refine (finite_stab t _ (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed V hV hθV
        ⟨_, hgen⟩).subset ?_
      intro x hx z
      rw [← hZ]
      exact (hL'.pullbackSection_eq_zero_iff_mem_support _ (Over.Hom.left z)).symm.trans
        ((hx z).trans (hL'.pullbackSection_eq_zero_iff_mem_support _ (Over.Hom.left (z * x))))

/-! ## 6. Base change along a tower of rings -/

section Tower

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))
  (K K' : Type) [CommRing K] [CommRing K'] [Algebra R K] [Algebra K K'] [Algebra R K']
  [IsScalarTower R K K']

theorem specMap_comp_specMap :
    Scheme.TwoAffineOpenCover.specMap K K' ≫ Scheme.TwoAffineOpenCover.specMap R K =
      Scheme.TwoAffineOpenCover.specMap R K' := by
  simp only [Scheme.TwoAffineOpenCover.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

/-- The comparison map from the base change to `K'` to the base change to `K`. -/
def bcMap : bc f K' ⟶ bc f K :=
  pullback.lift (bcFst f K') (bcSnd f K' ≫ Scheme.TwoAffineOpenCover.specMap K K') (by
    rw [Category.assoc, specMap_comp_specMap]
    exact pullback.condition)

@[reassoc]
theorem bcMap_fst : bcMap f K K' ≫ bcFst f K = bcFst f K' := pullback.lift_fst _ _ _

@[reassoc]
theorem bcMap_snd :
    bcMap f K K' ≫ bcSnd f K = bcSnd f K' ≫ Scheme.TwoAffineOpenCover.specMap K K' :=
  pullback.lift_snd _ _ _

/-- The comparison map is the base change of `Spec K' ⟶ Spec K`. -/
theorem isPullback_bcMap :
    IsPullback (bcMap f K K') (bcSnd f K') (bcSnd f K) (Scheme.TwoAffineOpenCover.specMap K K') :=
  IsPullback.of_right
    (by rw [bcMap_fst, specMap_comp_specMap]; exact IsPullback.of_hasPullback _ _)
    (bcMap_snd f K K') (IsPullback.of_hasPullback _ _)

theorem surjective_bcMap [Surjective (Scheme.TwoAffineOpenCover.specMap K K')] :
    Surjective (bcMap f K K') :=
  MorphismProperty.of_isPullback (P := @Surjective) (isPullback_bcMap f K K').flip ‹_›

/-- Pullback along the comparison map. -/
def bcMapModIso (M : T.Modules) :
    (Scheme.Modules.pullback (bcMap f K K')).obj (bcMod f K M) ≅ bcMod f K' M :=
  (Scheme.Modules.pullbackComp (bcMap f K K') (bcFst f K)).app M ≪≫
    eqToIso (by rw [bcMap_fst])

/-- The base change of a section from `K` to `K'`. -/
def bcMapSection {M : T.Modules} (s : 𝟙_ (bc f K).Modules ⟶ bcMod f K M) :
    𝟙_ (bc f K').Modules ⟶ bcMod f K' M :=
  Scheme.Modules.pullbackSectionFLT (bcMap f K K') s ≫ (bcMapModIso f K K' M).hom

/-- The zero locus of the base change of a section is the preimage of its zero locus. -/
theorem support_bcMapSection {M : T.Modules} (hM : M.IsInvertible)
    (s : 𝟙_ (bc f K).Modules ⟶ bcMod f K M) :
    ((Scheme.Modules.zeroSchemeIdeal (bcMapSection f K K' s)).support : Set (bc f K')) =
      bcMap f K K' ⁻¹' (Scheme.Modules.zeroSchemeIdeal s).support := by
  rw [bcMapSection, Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso,
    ← (Scheme.Modules.IsInvertible.pullback (bcFst f K) hM).comap_zeroSchemeIdeal,
    Scheme.IdealSheafData.support_comap]
  rfl

end Tower

/-- `Spec K' ⟶ Spec K` is surjective for fields. -/
theorem surjective_specMap_of_field (K K' : Type) [Field K] [Field K'] [Algebra K K'] :
    Surjective (Scheme.TwoAffineOpenCover.specMap K K') :=
  ⟨fun _ => ⟨IsLocalRing.closedPoint K', Subsingleton.elim _ _⟩⟩

/-! ## 7. Fibres of a false elliptic curve over field points -/

section Fibres

variable {R : Type} [CommRing R] (B : FEC (Spec (CommRingCat.of R)))

/-- The fibre over a field point is integral: it is smooth, hence has regular local rings, and it
is connected. -/
theorem isIntegral_bc (K : Type) [Field K] [Algebra R K] :
    AlgebraicGeometry.IsIntegral (bc B.F.hom K) := by
  have := B.proper
  have := B.smooth
  have := B.geomConn
  have : Smooth B.F.hom := SmoothOfRelativeDimension.smooth 2 _
  have : Smooth (bcSnd B.F.hom K) := SmoothOfRelativeDimension.smooth 2 _
  have : UniversallyOpen B.F.hom := UniversallyOpen.of_flat _
  have := LocallyOfFiniteType.isLocallyNoetherian (bcSnd B.F.hom K)
  exact isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk _ fun x =>
    have := Smooth.isRegularLocalRing_stalk (bcSnd B.F.hom K) x
    TauCeti.IsRegularLocalRing.isDomain

theorem specMap_closedPoint (K : Type) [Field K] [Algebra R K] (p : PrimeSpectrum R)
    (h : RingHom.ker (algebraMap R K) = p.asIdeal) :
    (Scheme.TwoAffineOpenCover.specMap R K).base (IsLocalRing.closedPoint K) = p := by
  apply PrimeSpectrum.ext
  rw [← h, RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem ker_algebraMap_geomField (p : PrimeSpectrum R) :
    RingHom.ker (algebraMap R (geomField p)) = p.asIdeal := by
  rw [IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField (geomField p),
    RingHom.ker_comp_of_injective _ (algebraMap p.asIdeal.ResidueField (geomField p)).injective,
    Ideal.ker_algebraMap_residueField]

/-- The pullback of `P.s i` to a fibre meeting `W i`: its zero locus is the preimage of the
complement of `W i`, so its complement is a nonempty affine open. -/
theorem exists_section_affine_compl (P : D1Package B) (i : Fin P.n) (x : B.F.left)
    (hx : x ∈ (P.W i : Set B.F.left)) (K : Type) [Field K] [Algebra R K]
    (hxK : B.F.hom.base x =
      (Scheme.TwoAffineOpenCover.specMap R K).base (IsLocalRing.closedPoint K)) :
    ∃ (θ : 𝟙_ (bc B.F.hom K).Modules ⟶ bcMod B.F.hom K (P.L i)) (V : (bc B.F.hom K).Opens),
      IsAffineOpen V ∧ ((Scheme.Modules.zeroSchemeIdeal θ).support : Set (bc B.F.hom K))ᶜ ⊆ V ∧
        ((Scheme.Modules.zeroSchemeIdeal θ).support : Set (bc B.F.hom K))ᶜ.Nonempty := by
  have hsupp : ((Scheme.Modules.zeroSchemeIdeal
      (Scheme.Modules.pullbackSectionFLT (bcFst B.F.hom K) (P.s i))).support :
        Set (bc B.F.hom K)) = bcFst B.F.hom K ⁻¹' (P.W i : Set B.F.left)ᶜ := by
    rw [← (P.isInvertible i).comap_zeroSchemeIdeal, Scheme.IdealSheafData.support_comap,
      ← P.support_eq i]
    rfl
  have : IsAffineHom (Scheme.TwoAffineOpenCover.specMap R K) := by
    unfold Scheme.TwoAffineOpenCover.specMap
    infer_instance
  have : IsAffineHom (bcFst B.F.hom K) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback B.F.hom (Scheme.TwoAffineOpenCover.specMap R K)).flip this
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := B.F.hom)
    (g := Scheme.TwoAffineOpenCover.specMap R K) x (IsLocalRing.closedPoint K) hxK
  refine ⟨Scheme.Modules.pullbackSectionFLT (bcFst B.F.hom K) (P.s i),
    bcFst B.F.hom K ⁻¹ᵁ P.W i, (P.isAffineOpen i).preimage _, ?_, ⟨y, ?_⟩⟩
  · rw [hsupp, Set.preimage_compl, compl_compl]
    exact subset_rfl
  · rw [hsupp, Set.preimage_compl, compl_compl]
    exact (congrArg (fun z => z ∈ (P.W i : Set B.F.left)) hy).mpr hx

/-- A nonzero section over the residue field gives a section on the geometric fibre whose zero
locus has nonempty complement. -/
theorem exists_section_of_one_le_h0 (M : B.F.left.Modules) (hM : M.IsInvertible)
    (p : PrimeSpectrum R) (hp : 1 ≤ h0 B.F.hom M p) :
    ∃ θ : 𝟙_ (bc B.F.hom (geomField p)).Modules ⟶ bcMod B.F.hom (geomField p) M,
      ((Scheme.Modules.zeroSchemeIdeal θ).support : Set (bc B.F.hom (geomField p)))ᶜ.Nonempty := by
  have hnt : Nontrivial ((bcMod B.F.hom p.asIdeal.ResidueField M).presheaf.obj
      (Opposite.op ⊤)) := by
    let _ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (bcSnd B.F.hom p.asIdeal.ResidueField)
      (bcMod B.F.hom p.asIdeal.ResidueField M) ⊤
    exact Module.nontrivial_of_finrank_pos (R := p.asIdeal.ResidueField) hp
  obtain ⟨σ, hσ⟩ :=
    exists_ne (0 : (bcMod B.F.hom p.asIdeal.ResidueField M).presheaf.obj (Opposite.op ⊤))
  have hs0 : Scheme.Modules.homOfGlobalSection _ σ ≠ 0 := by
    intro h
    apply hσ
    rw [← (Scheme.Modules.unitHomAddEquiv _).apply_symm_apply σ,
      Scheme.Modules.unitHomAddEquiv_symm_apply, h, map_zero]
  obtain ⟨s, hs⟩ : ∃ s : 𝟙_ (bc B.F.hom p.asIdeal.ResidueField).Modules ⟶
      bcMod B.F.hom p.asIdeal.ResidueField M, s ≠ 0 := ⟨_, hs0⟩
  have := isIntegral_bc B p.asIdeal.ResidueField
  have hgen := (Scheme.Modules.IsInvertible.pullback (bcFst B.F.hom p.asIdeal.ResidueField)
    hM).genericPoint_notMem_support_zeroSchemeIdeal s hs
  have := surjective_specMap_of_field p.asIdeal.ResidueField (geomField p)
  obtain ⟨y, hy⟩ :=
    (surjective_bcMap B.F.hom p.asIdeal.ResidueField (geomField p)).surj (genericPoint _)
  refine ⟨bcMapSection B.F.hom _ _ s, ⟨y, ?_⟩⟩
  rw [Set.mem_compl_iff, support_bcMapSection _ _ _ hM, Set.mem_preimage, hy]
  exact hgen

end Fibres

/-! ## 8. `D3` -/

/-- The tensor product of the `P.L i` satisfies the fibre condition at every prime. -/
theorem fibreCond_tensorFin {R : Type} [CommRing R] (B : FEC (Spec (CommRingCat.of R)))
    (P : D1Package B) (hh0 : ∀ (i : Fin P.n) (p : PrimeSpectrum R), 1 ≤ h0 B.F.hom (P.L i) p)
    {m : ℕ} (hm : P.n = m + 1) (p : PrimeSpectrum R) :
    FibreCond B.F.hom (tensorFin m fun k => P.L (Fin.cast hm.symm k)) p := by
  have := B.proper
  have := B.smooth
  have := B.geomConn
  have : Smooth (bcSnd B.F.hom (geomField p)) := SmoothOfRelativeDimension.smooth 2 _
  have := isIntegral_bc B (geomField p)
  let _ : GrpObj (Over.mk (bcSnd B.F.hom (geomField p))) :=
    (B.pullback (Scheme.TwoAffineOpenCover.specMap R (geomField p))).grp
  have : IsCommMonObj (Over.mk (bcSnd B.F.hom (geomField p))) := by
    have : IsProper (Over.mk (bcSnd B.F.hom (geomField p))).hom :=
      (inferInstance : IsProper (bcSnd B.F.hom (geomField p)))
    have : Smooth (Over.mk (bcSnd B.F.hom (geomField p))).hom :=
      (inferInstance : Smooth (bcSnd B.F.hom (geomField p)))
    have : GeometricallyIrreducible (Over.mk (bcSnd B.F.hom (geomField p))).hom :=
      GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed (bcSnd B.F.hom (geomField p))
    exact isCommMonObj_of_isProper_of_smooth_of_geometricallyIrreducible _
  obtain ⟨i, x, hx, hxp⟩ := P.cover p
  have hθ : ∀ k : Fin (m + 1), ∃ θ : 𝟙_ (bc B.F.hom (geomField p)).Modules ⟶
      bcMod B.F.hom (geomField p) (P.L (Fin.cast hm.symm k)),
      genericPoint (bc B.F.hom (geomField p)) ∉ (Scheme.Modules.zeroSchemeIdeal θ).support ∧
      (k = Fin.cast hm i → ∃ V : (bc B.F.hom (geomField p)).Opens, IsAffineOpen V ∧
        ((Scheme.Modules.zeroSchemeIdeal θ).support : Set (bc B.F.hom (geomField p)))ᶜ ⊆ V) := by
    intro k
    by_cases hk : k = Fin.cast hm i
    · subst hk
      obtain ⟨θ, V, hV, hθV, hne⟩ := exists_section_affine_compl B P i x hx (geomField p)
        (by rw [specMap_closedPoint _ p (ker_algebraMap_geomField p)]; exact hxp)
      exact ⟨θ, genericPoint_notMem_of_compl_nonempty _ (TopologicalSpace.Closeds.isClosed _) hne,
        fun _ => ⟨V, hV, hθV⟩⟩
    · obtain ⟨θ, hθ⟩ := exists_section_of_one_le_h0 B _ (P.isInvertible _) p (hh0 _ p)
      exact ⟨θ, genericPoint_notMem_of_compl_nonempty _ (TopologicalSpace.Closeds.isClosed _) hθ,
        fun h => absurd h hk⟩
  choose θ hθg hθV using hθ
  obtain ⟨V, hV, hV'⟩ := hθV (Fin.cast hm i) rfl
  have hM : ∀ k : Fin (m + 1),
      (bcMod B.F.hom (geomField p) (P.L (Fin.cast hm.symm k))).IsInvertible := fun k =>
    Scheme.Modules.IsInvertible.pullback _ (P.isInvertible _)
  have hΘ : ∀ y, y ∈ (Scheme.Modules.zeroSchemeIdeal (sectionTensorFin m θ ≫
      (pullbackTensorFinIso (bcFst B.F.hom (geomField p)) m _).inv)).support ↔
      ∃ k, y ∈ (Scheme.Modules.zeroSchemeIdeal (θ k)).support := fun y => by
    rw [Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso]
    exact mem_support_sectionTensorFin m hM θ y
  exact fibreCond_of_section (bcSnd B.F.hom (geomField p)) _
    (Scheme.Modules.IsInvertible.pullback _ (isInvertible_tensorFin m _ fun _ => P.isInvertible _))
    _ V hV (fun y hy => hV' fun hy' => hy ((hΘ y).2 ⟨_, hy'⟩))
    (fun hg => by obtain ⟨k, hk⟩ := (hΘ _).1 hg; exact hθg k hk)

/-- `D3`. -/
theorem d3Prop_holds : D3Prop := by
  intro hB1 U hU hdom P hh0
  obtain ⟨y⟩ : Nonempty (PrimeSpectrum Γ(X1 hB1, U)) := inferInstance
  obtain ⟨i, -⟩ := P.cover y
  obtain ⟨m, hm⟩ : ∃ m, P.n = m + 1 := ⟨P.n - 1, by have := i.2; omega⟩
  exact ⟨_, isInvertible_tensorFin m _ fun _ => P.isInvertible _, fibreCond_tensorFin _ P hh0 hm⟩

end Y3Buzzard.AbProj

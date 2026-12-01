module

public import ZInQKernel.Contrib.OneProof.KatoEtaleBaseChange
public import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaces

/-! Closed base change, formal part

For a commutative square `i' ≫ t = tZ ≫ i` of schemes, we show:

* the composition map `etaleDirectImageSquare` of direct images around the
  square is an isomorphism (`etaleDirectImageSquareIso`);
* after applying `i'^*` and the counit of `i'^* ⊣ i'_*`, the base-change map
  `etaleBaseChangeMap i t i' tZ hsq` becomes `c ≫ tZ^*(ε_i)`, where `c` is an
  isomorphism of composite inverse images (`etaleBaseChangeMap_inverseImage_counit`);
* hence, if the counits of `i^* ⊣ i_*` and `i'^* ⊣ i'_*` are isomorphisms
  (direct image along `i` and `i'` fully faithful), and the square is cartesian
  with `i` a closed immersion, the base-change map is an isomorphism; this is
  checked on stalks at geometric points of `T` (points of `Z'` and of its open
  complement), using Mathlib's conservative family of points of the small étale site
  (`etaleBaseChangeMap_isIso_of_counit`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable {Z' Z T Y : Scheme.{u}} (i : Z ⟶ Y) (t : T ⟶ Y) (i' : Z' ⟶ T) (tZ : Z' ⟶ Z)
  (hsq : i' ≫ t = tZ ≫ i)

/-- Inverse of the composition map of direct images around the square. -/
def etaleDirectImageSquareInv :
    etaleDirectImage i' AddCommGrpCat.{u} ⋙ etaleDirectImage t AddCommGrpCat.{u} ⟶
      etaleDirectImage tZ AddCommGrpCat.{u} ⋙ etaleDirectImage i AddCommGrpCat.{u} where
  app H := (Sheaf.homEquiv).symm
    (whiskerRight (NatTrans.op (etaleBaseChangeSquareIso i t i' tZ hsq).inv) H.obj)
  naturality H H' φ := by
    apply Sheaf.homEquiv.injective
    refine NatTrans.ext (funext fun V => ?_)
    exact (φ.hom.naturality ((etaleBaseChangeSquareIso i t i' tZ hsq).inv.app V.unop).op).symm

/-- The composition map of direct images around the square is an isomorphism. -/
def etaleDirectImageSquareIso :
    etaleDirectImage tZ AddCommGrpCat.{u} ⋙ etaleDirectImage i AddCommGrpCat.{u} ≅
      etaleDirectImage i' AddCommGrpCat.{u} ⋙ etaleDirectImage t AddCommGrpCat.{u} where
  hom := etaleDirectImageSquare i t i' tZ hsq
  inv := etaleDirectImageSquareInv i t i' tZ hsq
  hom_inv_id := by
    refine NatTrans.ext (funext fun H => Sheaf.homEquiv.injective (NatTrans.ext (funext fun V => ?_)))
    change H.obj.map _ ≫ H.obj.map _ = 𝟙 _
    rw [← H.obj.map_comp, NatTrans.op_app, NatTrans.op_app, ← op_comp, Iso.inv_hom_id_app, op_id,
]
    exact H.obj.map_id _
  inv_hom_id := by
    refine NatTrans.ext (funext fun H => Sheaf.homEquiv.injective (NatTrans.ext (funext fun V => ?_)))
    change H.obj.map _ ≫ H.obj.map _ = 𝟙 _
    rw [← H.obj.map_comp, NatTrans.op_app, NatTrans.op_app, ← op_comp, Iso.hom_inv_id_app, op_id,
]
    exact H.obj.map_id _

/-- The comparison of composite inverse images `t^* ⋙ i'^* ≅ i^* ⋙ tZ^*`, the
conjugate of the composition isomorphism of direct images. -/
def etaleInverseImageSquare :
    etaleInverseImage t ⋙ etaleInverseImage i' ⟶ etaleInverseImage i ⋙ etaleInverseImage tZ :=
  (conjugateEquiv ((etaleInverseImageAdjunction i).comp (etaleInverseImageAdjunction tZ))
    ((etaleInverseImageAdjunction t).comp (etaleInverseImageAdjunction i'))).symm
      (etaleDirectImageSquareIso i t i' tZ hsq).hom

instance etaleInverseImageSquare_isIso : IsIso (etaleInverseImageSquare i t i' tZ hsq) := by
  dsimp only [etaleInverseImageSquare]
  infer_instance

/-- After `i'^*` and the counit of `i'^* ⊣ i'_*`, the base-change map is the
comparison of composite inverse images followed by `tZ^*` of the counit of
`i^* ⊣ i_*`. -/
theorem etaleBaseChangeMap_inverseImage_counit (G : EtaleAb Z) :
    (etaleInverseImage i').map ((etaleBaseChangeMap i t i' tZ hsq).app G) ≫
        (etaleInverseImageAdjunction i').counit.app ((etaleInverseImage tZ).obj G) =
      (etaleInverseImageSquare i t i' tZ hsq).app ((etaleDirectImage i AddCommGrpCat.{u}).obj G) ≫
        (etaleInverseImage tZ).map ((etaleInverseImageAdjunction i).counit.app G) := by
  let adjT := etaleInverseImageAdjunction t
  let adjI := etaleInverseImageAdjunction i
  let adjI' := etaleInverseImageAdjunction i'
  let adjTZ := etaleInverseImageAdjunction tZ
  let adjC := adjT.comp adjI'
  let adjD := adjI.comp adjTZ
  let sq := (etaleDirectImageSquareIso i t i' tZ hsq).hom
  let c := etaleInverseImageSquare i t i' tZ hsq
  let iS := etaleDirectImage i AddCommGrpCat.{u}
  let η := adjTZ.unit.app G
  have hBC : (etaleBaseChangeMap i t i' tZ hsq).app G =
      (etaleInverseImage t).map (iS.map η) ≫
        (etaleInverseImage t).map (sq.app ((etaleInverseImage tZ).obj G)) ≫
          adjT.counit.app ((etaleDirectImage i' AddCommGrpCat.{u}).obj
            ((etaleInverseImage tZ).obj G)) := by
    let BC := etaleBaseChangeMap i t i' tZ hsq
    let d := (etaleInverseImage tZ).obj G
    have hn := BC.naturality η
    have hm : (etaleInverseImage t).map (sq.app d) ≫
        adjT.counit.app ((etaleDirectImage i' AddCommGrpCat.{u}).obj d) =
        BC.app ((etaleDirectImage tZ AddCommGrpCat.{u}).obj d) ≫
          (etaleDirectImage i' AddCommGrpCat.{u}).map (adjTZ.counit.app d) :=
      mateEquiv_counit_symm adjTZ adjT (etaleDirectImageSquare i t i' tZ hsq) d
    have htri : (etaleInverseImage tZ).map η ≫ adjTZ.counit.app d = 𝟙 _ :=
      adjTZ.left_triangle_components G
    calc BC.app G
        = (BC.app G ≫ (etaleInverseImage tZ ⋙ etaleDirectImage i' AddCommGrpCat.{u}).map η) ≫
          (etaleDirectImage i' AddCommGrpCat.{u}).map (adjTZ.counit.app d) := by
          rw [Category.assoc, Functor.comp_map, ← CategoryTheory.Functor.map_comp]
          erw [htri]
          simp
      _ = ((iS ⋙ etaleInverseImage t).map η ≫ BC.app _) ≫
          (etaleDirectImage i' AddCommGrpCat.{u}).map (adjTZ.counit.app d) := by
          rw [hn]
          rfl
      _ = _ := by
          rw [Category.assoc]
          erw [← hm]
          rfl
  have h1 := conjugateEquiv_counit_symm adjD adjC sq ((etaleInverseImage tZ).obj G)
  have h2 : (etaleInverseImage t ⋙ etaleInverseImage i').map (iS.map η) ≫
      c.app ((etaleDirectImage tZ AddCommGrpCat.{u} ⋙ iS).obj ((etaleInverseImage tZ).obj G)) =
      c.app (iS.obj G) ≫ (etaleInverseImage i ⋙ etaleInverseImage tZ).map (iS.map η) :=
    c.naturality (iS.map η)
  have h3 : (etaleInverseImage i ⋙ etaleInverseImage tZ).map (iS.map η) ≫
      adjD.counit.app ((etaleInverseImage tZ).obj G) =
      (etaleInverseImage tZ).map (adjI.counit.app G) := by
    rw [Adjunction.comp_counit_app, Functor.comp_map, ← Functor.map_comp_assoc]
    erw [adjI.counit.naturality η]
    rw [Functor.map_comp_assoc]
    erw [adjTZ.left_triangle_components G]
    exact Category.comp_id _
  calc (etaleInverseImage i').map ((etaleBaseChangeMap i t i' tZ hsq).app G) ≫
        adjI'.counit.app ((etaleInverseImage tZ).obj G)
      = (etaleInverseImage t ⋙ etaleInverseImage i').map (iS.map η) ≫
          ((etaleInverseImage t ⋙ etaleInverseImage i').map (sq.app ((etaleInverseImage tZ).obj G)) ≫
            adjC.counit.app ((etaleInverseImage tZ).obj G)) := by
        rw [hBC, Adjunction.comp_counit_app]
        simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    _ = (etaleInverseImage t ⋙ etaleInverseImage i').map (iS.map η) ≫
          c.app ((etaleDirectImage tZ AddCommGrpCat.{u} ⋙ iS).obj ((etaleInverseImage tZ).obj G)) ≫
            adjD.counit.app ((etaleInverseImage tZ).obj G) := by
        rw [h1]
        rfl
    _ = c.app (iS.obj G) ≫ ((etaleInverseImage i ⋙ etaleInverseImage tZ).map (iS.map η) ≫
          adjD.counit.app ((etaleInverseImage tZ).obj G)) := by
        erw [reassoc_of% h2]
        rfl
    _ = _ := by rw [h3]

/-- If the counits of `i^* ⊣ i_*` and `i'^* ⊣ i'_*` are isomorphisms, then
`i'^*` of the base-change map is an isomorphism. -/
theorem etaleBaseChangeMap_inverseImage_isIso
    (hε : ∀ G : EtaleAb Z, IsIso ((etaleInverseImageAdjunction i).counit.app G))
    (hε' : ∀ H : EtaleAb Z', IsIso ((etaleInverseImageAdjunction i').counit.app H))
    (G : EtaleAb Z) :
    IsIso ((etaleInverseImage i').map ((etaleBaseChangeMap i t i' tZ hsq).app G)) := by
  have := hε G
  have := hε' ((etaleInverseImage tZ).obj G)
  have h : IsIso ((etaleInverseImage i').map ((etaleBaseChangeMap i t i' tZ hsq).app G) ≫
      (etaleInverseImageAdjunction i').counit.app ((etaleInverseImage tZ).obj G)) := by
    rw [etaleBaseChangeMap_inverseImage_counit]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((etaleInverseImageAdjunction i').counit.app _)

/-- Closed base change from full faithfulness of the closed direct images: for a
cartesian square `i' ≫ t = tZ ≫ i` with `i` a closed immersion, if the counits of
`i^* ⊣ i_*` and `i'^* ⊣ i'_*` are isomorphisms then the base-change map
`t^* i_* ⟶ i'_* tZ^*` is an isomorphism. Checked on stalks: at geometric points of
`Z'` through `i'^*`, and at geometric points of the open complement of `Z'`, where
both stalks vanish. -/
theorem etaleBaseChangeMap_isIso_of_counit [IsClosedImmersion i]
    (hpb : IsPullback i' tZ t i)
    (hε : ∀ G : EtaleAb Z, IsIso ((etaleInverseImageAdjunction i).counit.app G))
    (hε' : ∀ H : EtaleAb Z', IsIso ((etaleInverseImageAdjunction i').counit.app H)) :
    IsIso (etaleBaseChangeMap i t i' tZ hsq) := by
  have hi' : IsClosedImmersion i' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hpb.flip
      inferInstance
  have hci : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  have hci' : IsClosed (Set.range i') := i'.isClosedEmbedding.isClosed_range
  let O : T.Opens := ⟨(Set.range i')ᶜ, hci'.isOpen_compl⟩
  have hO : Set.range O.ι = (Set.range i')ᶜ := Scheme.Opens.range_ι O
  suffices h : ∀ G, IsIso ((etaleBaseChangeMap i t i' tZ hsq).app G) from
    NatIso.isIso_of_isIso_app _
  intro G
  let Ω : O.toScheme ⊕ Z' → Type u := Sum.elim (fun x => SeparableClosure (O.toScheme.residueField x))
    (fun z => SeparableClosure (Z'.residueField z))
  let _ : ∀ p, Field (Ω p) := fun p => match p with
    | .inl x => (inferInstance : Field (SeparableClosure (O.toScheme.residueField x)))
    | .inr z => (inferInstance : Field (SeparableClosure (Z'.residueField z)))
  let _ : ∀ p, IsSepClosed (Ω p) := fun p => match p with
    | .inl x => (inferInstance : IsSepClosed (SeparableClosure (O.toScheme.residueField x)))
    | .inr z => (inferInstance : IsSepClosed (SeparableClosure (Z'.residueField z)))
  let s : ∀ p, Spec (.of (Ω p)) ⟶ T := fun p => match p with
    | .inl x => etaleResiduePoint O.toScheme x ≫ O.ι
    | .inr z => etaleResiduePoint Z' z ≫ i'
  have hs : ⋃ p, Set.range (s p) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [Set.mem_iUnion]
    by_cases hy : y ∈ Set.range i'
    · obtain ⟨z, rfl⟩ := hy
      refine ⟨.inr z, default, ?_⟩
      change i' (etaleResiduePoint Z' z default) = i' z
      rw [etaleResiduePoint_apply]
    · have hy' : y ∈ Set.range O.ι := by rw [hO]; exact hy
      obtain ⟨x, rfl⟩ := hy'
      refine ⟨.inl x, default, ?_⟩
      change O.ι (etaleResiduePoint O.toScheme x default) = O.ι x
      rw [etaleResiduePoint_apply]
  rw [((Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨Φ, ⟨p⟩⟩
  cases p with
  | inl x =>
    let s₀ := etaleResiduePoint O.toScheme x ≫ O.ι
    change IsIso ((Scheme.pointSmallEtale s₀).sheafFiber.map
      ((etaleBaseChangeMap i t i' tZ hsq).app G))
    have hs₀ : ∀ τ, s₀ τ ∉ Set.range i' := by
      intro τ hτ
      have : s₀ τ ∈ Set.range O.ι := ⟨_, rfl⟩
      rw [hO] at this
      exact this hτ
    have hz₂ : IsZero ((Scheme.pointSmallEtale s₀).sheafFiber.obj
        ((etaleDirectImage i' AddCommGrpCat.{u}).obj ((etaleInverseImage tZ).obj G))) :=
      pointSmallEtale_directImage_isZero_of_not_mem i' hci' s₀ hs₀ _
    have hst : ∀ τ, (s₀ ≫ t) τ ∉ Set.range i := by
      rintro τ ⟨z, hz⟩
      obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback hpb (s₀ τ) z hz.symm
      exact hs₀ τ ⟨q, hq⟩
    have hz₁' : IsZero ((Scheme.pointSmallEtale (s₀ ≫ t)).sheafFiber.obj
        ((etaleDirectImage i AddCommGrpCat.{u}).obj G)) :=
      pointSmallEtale_directImage_isZero_of_not_mem i hci (s₀ ≫ t) hst G
    have hz₁ : IsZero ((Scheme.pointSmallEtale s₀).sheafFiber.obj
        ((etaleInverseImage t).obj ((etaleDirectImage i AddCommGrpCat.{u}).obj G))) :=
      hz₁'.of_iso ((etaleInverseImageStalkIso t s₀).app _)
    exact hz₁.isIso hz₂ _
  | inr z =>
    let s₀ := etaleResiduePoint Z' z
    change IsIso ((Scheme.pointSmallEtale (s₀ ≫ i')).sheafFiber.map
      ((etaleBaseChangeMap i t i' tZ hsq).app G))
    let e := etaleInverseImageStalkIso i' s₀
    have hI := etaleBaseChangeMap_inverseImage_isIso i t i' tZ hsq hε hε' G
    have : IsIso ((etaleInverseImage i' ⋙ (Scheme.pointSmallEtale s₀).sheafFiber).map
        ((etaleBaseChangeMap i t i' tZ hsq).app G)) := by
      rw [Functor.comp_map]
      infer_instance
    have h : (Scheme.pointSmallEtale (s₀ ≫ i')).sheafFiber.map
        ((etaleBaseChangeMap i t i' tZ hsq).app G) = e.inv.app _ ≫
          (etaleInverseImage i' ⋙ (Scheme.pointSmallEtale s₀).sheafFiber).map
            ((etaleBaseChangeMap i t i' tZ hsq).app G) ≫ e.hom.app _ := by
      rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
    rw [h]
    infer_instance

end ZInQ.Manuscript.RC.KatoSupport

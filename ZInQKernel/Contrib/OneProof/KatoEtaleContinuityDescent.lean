module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityBase

/-! # Descent of étale algebras and affine étale schemes along filtered colimits

* `etale_descent_obj`: an étale algebra over a filtered colimit of rings descends to a stage
  (Stacks 00U2 (9)).
* `isColimitRingBaseChangeCocone`: the base changes of a descended algebra to the later stages
  have the original algebra as colimit (pushouts commute with colimits).
* `exists_descent_hom`, `exists_descent_hom_eq`: maps between descended algebras descend, uniquely
  up to passing to a later stage (Stacks 07RP, 00U2 (9)).
* `EtaleProPresentation.exists_descent`: the scheme-level descent of affine étale schemes over a
  presented étale scheme (Stacks 01ZM, 01YT style limit arguments). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 00U2 (9): an étale algebra over a filtered colimit of rings descends to an étale
algebra over some member of the system, with a cocartesian comparison square. The proof uses the
noetherian descent of étale algebras (to a finitely generated `ℤ`-subalgebra) and the fact that
finitely presented algebras are finitely presentable in the category of rings. -/
theorem etale_descent_obj {J : Type u} [SmallCategory J] [IsFiltered J]
    (B : J ⥤ CommRingCat.{u}) (c : Cocone B) (hc : IsColimit c)
    {C : CommRingCat.{u}} (φ : c.pt ⟶ C) (hφ : φ.hom.Etale) :
    ∃ (i : J) (Ci : CommRingCat.{u}) (ψ : B.obj i ⟶ Ci) (θ : Ci ⟶ C),
      ψ.hom.Etale ∧ IsPushout (c.ι.app i) ψ φ θ := by
  let : Algebra c.pt C := φ.hom.toAlgebra
  have : Algebra.Etale c.pt C := hφ
  obtain ⟨A₀, B₀, _, _, hfg, hét, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ c.pt C
  -- `A₀` is finitely presented over `ℤ`
  have hfp : Algebra.FinitePresentation ℤ A₀ :=
    (Algebra.FinitePresentation.of_finiteType).mp ((Subalgebra.fg_iff_finiteType _).mp hfg)
  let R := CommRingCat.of (ULift.{u} ℤ)
  let f : R ⟶ CommRingCat.of A₀ := CommRingCat.isInitial.to _
  have hf : f.hom.FinitePresentation := by
    have : f.hom = (algebraMap ℤ A₀).comp ULift.ringEquiv.toRingHom := by
      ext x; rfl
    rw [this]
    exact (RingHom.finitePresentation_algebraMap.mpr hfp).comp
      (RingHom.FinitePresentation.of_bijective ULift.ringEquiv.bijective)
  let α : (Functor.const J).obj R ⟶ B :=
    { app j := CommRingCat.isInitial.to _
      naturality _ _ _ := CommRingCat.isInitial.hom_ext _ _ }
  let g : CommRingCat.of A₀ ⟶ c.pt := CommRingCat.ofHom A₀.val.toRingHom
  obtain ⟨i, g', -, hg'⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit R B α f c hc
    hf g (fun _ => CommRingCat.isInitial.hom_ext _ _)
  let : Algebra A₀ (B.obj i) := g'.hom.toAlgebra
  let Ci := CommRingCat.of (B.obj i ⊗[A₀] B₀)
  let ψ : B.obj i ⟶ Ci := CommRingCat.ofHom (algebraMap (B.obj i) (B.obj i ⊗[A₀] B₀))
  have hι : (c.ι.app i).hom.comp (algebraMap A₀ (B.obj i)) = algebraMap A₀ c.pt := by
    have := congrArg CommRingCat.Hom.hom hg'
    exact this.symm
  let ιA : B.obj i →ₐ[A₀] c.pt :=
    { (c.ι.app i).hom with commutes' := fun a => congr($hι a) }
  let h₂₂ : Ci ⟶ CommRingCat.of (c.pt ⊗[A₀] B₀) :=
    CommRingCat.ofHom (Algebra.TensorProduct.map ιA (AlgHom.id A₀ B₀)).toRingHom
  have S1 := CommRingCat.isPushout_tensorProduct A₀ (B.obj i) B₀
  have S2 := CommRingCat.isPushout_tensorProduct A₀ c.pt B₀
  have key : IsPushout (c.ι.app i) ψ
      (CommRingCat.ofHom (S := c.pt ⊗[A₀] B₀) Algebra.TensorProduct.includeLeftRingHom) h₂₂ := by
    refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (algebraMap A₀ (B.obj i)))
      (h₂₁ := CommRingCat.ofHom (S := B.obj i ⊗[A₀] B₀)
        Algebra.TensorProduct.includeRight.toRingHom) ?_ ?_ S1
    · have heq1 : CommRingCat.ofHom (algebraMap A₀ (B.obj i)) ≫ c.ι.app i =
          CommRingCat.ofHom (algebraMap A₀ c.pt) := by
        ext x; exact congr($hι x)
      have heq2 : CommRingCat.ofHom (S := B.obj i ⊗[A₀] B₀)
          Algebra.TensorProduct.includeRight.toRingHom ≫ h₂₂ =
          CommRingCat.ofHom (S := c.pt ⊗[A₀] B₀) Algebra.TensorProduct.includeRight.toRingHom := by
        ext x; simp [h₂₂]
      rw [heq1, heq2]; exact S2
    · ext x; simp [h₂₂, ψ, ιA]
  let eC : CommRingCat.of (c.pt ⊗[A₀] B₀) ≅ C := e.symm.toRingEquiv.toCommRingCatIso
  refine ⟨i, Ci, ψ, h₂₂ ≫ eC.hom, ?_, ?_⟩
  · exact (RingHom.etale_algebraMap).mpr inferInstance
  · refine key.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eC (by simp) (by simp) ?_ (by simp)
    ext x
    simp only [eC, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Iso.refl_hom, CommRingCat.hom_id, RingHom.id_apply]
    exact e.symm.commutes x


/-! ## Base change along the system, colimits, and descent of maps (ring level) -/

/-- Dual form: a cocone whose legs are cocartesian under a colimit cocone, with cocartesian
transition squares, is a colimit cocone, provided the index category has an initial object
(pushouts commute with colimits). -/
noncomputable def isColimitOfIsPushoutOfIsInitial {C K : Type*} [Category C] [Category K]
    {D E : K ⥤ C} (τ : D ⟶ E) {V W : C} {π : D ⟶ (Functor.const K).obj V}
    (hπ : IsColimit (Cocone.mk V π)) (g : V ⟶ W) (πW : E ⟶ (Functor.const K).obj W) {k₀ : K}
    (h₀ : IsInitial k₀) (hsq₀ : IsPushout (π.app k₀) (τ.app k₀) g (πW.app k₀))
    (hw : ∀ k, τ.app k ≫ πW.app k = π.app k ≫ g)
    (htr : ∀ {k k' : K} (f : k ⟶ k'), IsPushout (D.map f) (τ.app k) (τ.app k') (E.map f)) :
    IsColimit (Cocone.mk W πW) := by
  have hl : ∀ s : Cocone E, ∀ k, π.app k ≫ hπ.desc ⟨s.pt, τ ≫ s.ι⟩ = τ.app k ≫ s.ι.app k :=
    fun s k => hπ.fac ⟨s.pt, τ ≫ s.ι⟩ k
  have hnat : ∀ {k k' : K} (f : k ⟶ k'), E.map f ≫ πW.app k' = πW.app k := fun f => by
    simp
  refine
    { desc := fun s => hsq₀.desc (hπ.desc ⟨s.pt, τ ≫ s.ι⟩) (s.ι.app k₀) (hl s k₀)
      fac := fun s k => ?_
      uniq := fun s m hm => ?_ }
  · apply (htr (h₀.to k)).hom_ext
    · rw [reassoc_of% (hw k), IsPushout.inl_desc, hl]
    · rw [reassoc_of% (hnat (h₀.to k)), IsPushout.inr_desc]
      exact (s.w _).symm
  · have hm' : g ≫ m = hπ.desc ⟨s.pt, τ ≫ s.ι⟩ := by
      apply hπ.hom_ext
      intro k
      rw [hl]
      change π.app k ≫ g ≫ m = _
      rw [← reassoc_of% (hw k), hm]
    apply hsq₀.hom_ext
    · rw [IsPushout.inl_desc]; exact hm'
    · rw [IsPushout.inr_desc]; exact hm k₀

section RingBaseChange

variable {J : Type*} [Category J] (B : J ⥤ CommRingCat.{u}) {i : J} {Ci : CommRingCat.{u}}
  (ψ : B.obj i ⟶ Ci)

/-- The base change of `ψ : B_i ⟶ C_i` to the later stages `k ∈ Under i`:
`k ↦ B_k ⊗_{B_i} C_i` (as a chosen pushout). -/
noncomputable def ringBaseChange : Under i ⥤ CommRingCat.{u} where
  obj k := pushout (B.map k.hom) ψ
  map {k k'} f := pushout.desc (B.map f.right ≫ pushout.inl _ _) (pushout.inr _ _) (by
    rw [← Category.assoc, ← B.map_comp, Under.w f]
    exact pushout.condition)
  map_id k := by
    apply pushout.hom_ext <;> simp
  map_comp {k k' k''} f f' := by
    apply pushout.hom_ext <;> simp

@[reassoc (attr := simp)]
lemma ringBaseChange_inl_map {k k' : Under i} (f : k ⟶ k') :
    pushout.inl (B.map k.hom) ψ ≫ (ringBaseChange B ψ).map f =
      B.map f.right ≫ pushout.inl (B.map k'.hom) ψ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma ringBaseChange_inr_map {k k' : Under i} (f : k ⟶ k') :
    pushout.inr (B.map k.hom) ψ ≫ (ringBaseChange B ψ).map f = pushout.inr (B.map k'.hom) ψ :=
  pushout.inr_desc _ _ _

/-- The structure maps `B_k ⟶ B_k ⊗_{B_i} C_i` as a natural transformation. -/
noncomputable def ringBaseChangeι : Under.forget i ⋙ B ⟶ ringBaseChange B ψ where
  app k := pushout.inl (B.map k.hom) ψ
  naturality _ _ f := (ringBaseChange_inl_map B ψ f).symm

set_option backward.isDefEq.respectTransparency false in
/-- The transition squares of the base change are cocartesian. -/
lemma ringBaseChange_isPushout_map {k k' : Under i} (f : k ⟶ k') :
    IsPushout (B.map f.right) (pushout.inl (B.map k.hom) ψ) (pushout.inl (B.map k'.hom) ψ)
      ((ringBaseChange B ψ).map f) := by
  refine IsPushout.of_left ?_ (ringBaseChange_inl_map B ψ f).symm
    (IsPushout.of_hasPushout (B.map k.hom) ψ)
  rw [← B.map_comp, Under.w f, ringBaseChange_inr_map]
  exact IsPushout.of_hasPushout _ _

variable {c : Cocone B} {C : CommRingCat.{u}} {φ : c.pt ⟶ C} {θ : Ci ⟶ C}
  (h : IsPushout (c.ι.app i) ψ φ θ)

include h in
lemma ringBaseChangeCocone_aux (k : Under i) :
    B.map k.hom ≫ c.ι.app k.right ≫ φ = ψ ≫ θ := by
  rw [c.w_assoc, h.w]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison maps `B_k ⊗_{B_i} C_i ⟶ C` from the stages to the descended algebra. -/
noncomputable def ringBaseChangeCocone : Cocone (ringBaseChange B ψ) where
  pt := C
  ι :=
    { app k := pushout.desc (c.ι.app k.right ≫ φ) θ (ringBaseChangeCocone_aux B ψ h k)
      naturality {k k'} f := by
        apply pushout.hom_ext
        · simp [ringBaseChange]
        · simp [ringBaseChange] }

@[reassoc (attr := simp)]
lemma ringBaseChange_inl_ι (k : Under i) :
    pushout.inl (B.map k.hom) ψ ≫ (ringBaseChangeCocone B ψ h).ι.app k = c.ι.app k.right ≫ φ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma ringBaseChange_inr_ι (k : Under i) :
    pushout.inr (B.map k.hom) ψ ≫ (ringBaseChangeCocone B ψ h).ι.app k = θ :=
  pushout.inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The stage-`k` base change of a descent datum at `i` is a descent datum at `k`
(pushout pasting). -/
lemma ringBaseChange_isPushout (k : Under i) :
    IsPushout (c.ι.app k.right) (pushout.inl (B.map k.hom) ψ) φ
      ((ringBaseChangeCocone B ψ h).ι.app k) := by
  refine IsPushout.of_left ?_ (ringBaseChange_inl_ι B ψ h k).symm
    (IsPushout.of_hasPushout (B.map k.hom) ψ)
  rw [c.w, ringBaseChange_inr_ι]
  exact h

/-- Stacks 01ZM/00U2 (colimit form): if `C ≅ colim B ⊗_{B_i} C_i`, then `C` is the colimit of
the base changes `B_k ⊗_{B_i} C_i` over `k ∈ Under i`. -/
noncomputable def isColimitRingBaseChangeCocone [IsFiltered J] (hc : IsColimit c) :
    IsColimit (ringBaseChangeCocone B ψ h) :=
  isColimitOfIsPushoutOfIsInitial (ringBaseChangeι B ψ)
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc) φ
    (ringBaseChangeCocone B ψ h).ι Under.mkIdInitial
    (ringBaseChange_isPushout B ψ h _) (fun k => ringBaseChange_inl_ι B ψ h k)
    (fun f => ringBaseChange_isPushout_map B ψ f)


/-- An étale ring map is of finite presentation. -/
lemma etale_finitePresentation {R S : CommRingCat.{u}} {f : R ⟶ S} (hf : f.hom.Etale) :
    f.hom.FinitePresentation := by
  let := f.hom.toAlgebra
  have : Algebra.Etale R S := hf
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

end RingBaseChange

section MapDescent

variable {J : Type u} [SmallCategory J] [IsFiltered J] (B : J ⥤ CommRingCat.{u}) {c : Cocone B}
  (hc : IsColimit c) {i : J} {C C' Ci Ci' : CommRingCat.{u}} {φ : c.pt ⟶ C} {φ' : c.pt ⟶ C'}
  {ψ : B.obj i ⟶ Ci} {ψ' : B.obj i ⟶ Ci'} {θ : Ci ⟶ C} {θ' : Ci' ⟶ C'}
  (h : IsPushout (c.ι.app i) ψ φ θ) (h' : IsPushout (c.ι.app i) ψ' φ' θ')

set_option backward.isDefEq.respectTransparency false in
/-- The structure maps `B_i ⟶ B_k ⟶ B_k ⊗_{B_i} C'_i`. -/
noncomputable def ringBaseChangeUnder : (Functor.const (Under i)).obj (B.obj i) ⟶ ringBaseChange B ψ' where
  app k := B.map k.hom ≫ pushout.inl _ _
  naturality {k k'} f := by
    have := ringBaseChange_inl_map B ψ' f
    simp only [Functor.const_obj_map, Category.assoc] at this ⊢
    erw [Category.id_comp, this, ← B.map_comp_assoc, Under.w f]

set_option backward.isDefEq.respectTransparency false in
include hc h h' in
/-- Map descent, existence (Stacks 00U2 (9), 07RP): with descent data `(C_i, ψ, θ)` for `C` and
`(C'_i, ψ', θ')` for `C'` at a common stage `i` (any two stages can be moved to a common one by
`ringBaseChange_isPushout`), every `colim B`-algebra map `u : C ⟶ C'` comes from a `B_i`-algebra
map `C_i ⟶ B_k ⊗_{B_i} C'_i` at some stage `k ≥ i`, provided `C_i` is finitely presented over
`B_i` (e.g. étale, see `etale_finitePresentation`). -/
theorem exists_descent_hom (hψ : ψ.hom.FinitePresentation) (u : C ⟶ C') (hu : φ ≫ u = φ') :
    ∃ (k : Under i) (v : Ci ⟶ (ringBaseChange B ψ').obj k),
      ψ ≫ v = B.map k.hom ≫ pushout.inl _ _ ∧
      θ ≫ u = v ≫ (ringBaseChangeCocone B ψ' h').ι.app k := by
  obtain ⟨k, v, h1, h2⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit (B.obj i)
    (ringBaseChange B ψ') (ringBaseChangeUnder B) ψ (ringBaseChangeCocone B ψ' h')
    (isColimitRingBaseChangeCocone B ψ' h' hc) hψ (θ ≫ u) (fun k => by
      change ψ ≫ θ ≫ u = (B.map k.hom ≫ pushout.inl _ _) ≫ _
      calc ψ ≫ θ ≫ u = c.ι.app i ≫ φ' := by rw [← reassoc_of% h.w, hu]
        _ = B.map k.hom ≫ c.ι.app k.right ≫ φ' := by rw [c.w_assoc]
        _ = _ := (congrArg (B.map k.hom ≫ ·) (ringBaseChange_inl_ι B ψ' h' k)).symm.trans
          (Category.assoc _ _ _).symm)
  exact ⟨k, v, h1, h2⟩

include hc h' in
/-- Map descent, uniqueness: two stage maps inducing the same map on the colimit agree at a
later stage, provided `C_i` is essentially of finite type over `B_i`. -/
theorem exists_descent_hom_eq (hψ : ψ.hom.EssFiniteType) {k : Under i}
    (v₁ v₂ : Ci ⟶ (ringBaseChange B ψ').obj k)
    (h₁ : ψ ≫ v₁ = B.map k.hom ≫ pushout.inl _ _) (h₂ : ψ ≫ v₂ = B.map k.hom ≫ pushout.inl _ _)
    (he : v₁ ≫ (ringBaseChangeCocone B ψ' h').ι.app k =
      v₂ ≫ (ringBaseChangeCocone B ψ' h').ι.app k) :
    ∃ (l : Under i) (f : k ⟶ l),
      v₁ ≫ (ringBaseChange B ψ').map f = v₂ ≫ (ringBaseChange B ψ').map f := by
  obtain ⟨l, f₁, f₂, e⟩ := RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit (B.obj i)
    (ringBaseChange B ψ') (ringBaseChangeUnder B) ψ (ringBaseChangeCocone B ψ' h')
    (isColimitRingBaseChangeCocone B ψ' h' hc) hψ v₁ h₁ v₂ h₂ he
  refine ⟨IsFiltered.coeq f₁ f₂, f₁ ≫ IsFiltered.coeqHom f₁ f₂, ?_⟩
  rw [Functor.map_comp, reassoc_of% e, ← Functor.map_comp, ← Functor.map_comp,
    IsFiltered.coeq_condition f₁ f₂]

end MapDescent


variable {p}

/-- A cone whose legs are cartesian over a limit cone, with cartesian transition squares, is a
limit cone, provided the index category has a terminal object. -/
noncomputable def isLimitOfIsPullbackOfIsTerminal {C K : Type*} [Category C] [Category K]
    {D E : K ⥤ C} (τ : E ⟶ D) {V W : C} {π : (Functor.const K).obj V ⟶ D}
    (hπ : IsLimit (Cone.mk V π)) (g : W ⟶ V) (πW : (Functor.const K).obj W ⟶ E) {k₀ : K}
    (h₀ : IsTerminal k₀) (hsq₀ : IsPullback (πW.app k₀) g (τ.app k₀) (π.app k₀))
    (hw : ∀ k, πW.app k ≫ τ.app k = g ≫ π.app k)
    (htr : ∀ {k k' : K} (f : k' ⟶ k), IsPullback (E.map f) (τ.app k') (τ.app k) (D.map f)) :
    IsLimit (Cone.mk W πW) := by
  have hl : ∀ s : Cone E, ∀ k, hπ.lift ⟨s.pt, s.π ≫ τ⟩ ≫ π.app k = s.π.app k ≫ τ.app k :=
    fun s k => hπ.fac ⟨s.pt, s.π ≫ τ⟩ k
  have hnat : ∀ {k k' : K} (f : k' ⟶ k), πW.app k' ≫ E.map f = πW.app k := fun f => by
    simpa using (πW.naturality f).symm
  refine
    { lift := fun s => hsq₀.lift (s.π.app k₀) (hπ.lift ⟨s.pt, s.π ≫ τ⟩) (hl s k₀).symm
      fac := fun s k => ?_
      uniq := fun s m hm => ?_ }
  · apply (htr (h₀.from k)).hom_ext
    · simp only [Category.assoc, hnat, IsPullback.lift_fst]
      exact (s.w _).symm
    · simp only [Category.assoc, hw, IsPullback.lift_snd_assoc, hl]
  · have hm' : m ≫ g = hπ.lift ⟨s.pt, s.π ≫ τ⟩ := by
      apply hπ.hom_ext
      intro k
      simp only [Category.assoc, hl]
      change m ≫ g ≫ π.app k = _
      rw [← hw, ← Category.assoc, hm]
    apply hsq₀.hom_ext
    · rw [IsPullback.lift_fst]; exact hm k₀
    · rw [IsPullback.lift_snd]; exact hm'


section DescentConstruction

variable {X : Scheme.{u}} {J : Type*} [Category J] (D : J ⥤ X.AffineEtale)

/-- The ring of an affine étale `X`-scheme as a contravariant functor. -/
noncomputable abbrev etaleDescRingMap {j j' : J} (f : j' ⟶ j) :
    unop (D.obj j).left ⟶ unop (D.obj j').left :=
  (D.map f).left.unop

omit [Category J] in
lemma etaleDescRingMap_comp {J : Type*} [Category J] (D : J ⥤ X.AffineEtale)
    {j j' j'' : J} (f : j' ⟶ j) (f' : j'' ⟶ j') :
    etaleDescRingMap D f ≫ etaleDescRingMap D f' = etaleDescRingMap D (f' ≫ f) := by
  simp only [etaleDescRingMap, Functor.map_comp]
  rfl

lemma etaleDescRingMap_id (j : J) : etaleDescRingMap D (𝟙 j) = 𝟙 _ := by
  change (D.map (𝟙 j)).left.unop = _
  rw [D.map_id]
  rfl

lemma etaleDescRingMap_w {j j' : J} (f : j' ⟶ j) :
    Spec.map (etaleDescRingMap D f) ≫ (D.obj j).hom = (D.obj j').hom :=
  by simpa using (D.map f).w

variable {j₀ j₁ : J} {C₀ : CommRingCat.{u}} (ψ₀ : unop (D.obj j₀).left ⟶ C₀) (t : j₁ ⟶ j₀)

/-- The base change of `ψ₀` to the stage `j`. -/
noncomputable def etaleDescRing (j : Over j₁) : CommRingCat.{u} :=
  pushout (etaleDescRingMap D (j.hom ≫ t)) ψ₀

/-- The structure map of the base change of `ψ₀` to the stage `j`. -/
noncomputable def etaleDescψ (j : Over j₁) : unop (D.obj j.left).left ⟶ etaleDescRing D ψ₀ t j :=
  pushout.inl _ _

/-- The comparison map from the stage `j₀` to the stage `j`. -/
noncomputable def etaleDescκ (j : Over j₁) : C₀ ⟶ etaleDescRing D ψ₀ t j :=
  pushout.inr _ _

lemma etaleDesc_condition (j : Over j₁) :
    etaleDescRingMap D (j.hom ≫ t) ≫ etaleDescψ D ψ₀ t j = ψ₀ ≫ etaleDescκ D ψ₀ t j :=
  pushout.condition

lemma etaleDesc_isPushout (j : Over j₁) :
    IsPushout (etaleDescRingMap D (j.hom ≫ t)) ψ₀ (etaleDescψ D ψ₀ t j) (etaleDescκ D ψ₀ t j) :=
  IsPushout.of_hasPushout _ _

/-- The transition maps between the stages. -/
noncomputable def etaleDescTrans {j j' : Over j₁} (f : j' ⟶ j) :
    etaleDescRing D ψ₀ t j ⟶ etaleDescRing D ψ₀ t j' :=
  pushout.desc (etaleDescRingMap D f.left ≫ etaleDescψ D ψ₀ t j') (etaleDescκ D ψ₀ t j') (by
    rw [← Category.assoc, etaleDescRingMap_comp, ← Category.assoc, Over.w f]
    exact etaleDesc_condition D ψ₀ t j')

@[reassoc (attr := simp)]
lemma etaleDescψ_trans {j j' : Over j₁} (f : j' ⟶ j) :
    etaleDescψ D ψ₀ t j ≫ etaleDescTrans D ψ₀ t f = etaleDescRingMap D f.left ≫ etaleDescψ D ψ₀ t j' :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma etaleDescκ_trans {j j' : Over j₁} (f : j' ⟶ j) :
    etaleDescκ D ψ₀ t j ≫ etaleDescTrans D ψ₀ t f = etaleDescκ D ψ₀ t j' :=
  pushout.inr_desc _ _ _

lemma etaleDescTrans_isPushout {j j' : Over j₁} (f : j' ⟶ j) :
    IsPushout (etaleDescRingMap D f.left) (etaleDescψ D ψ₀ t j) (etaleDescψ D ψ₀ t j')
      (etaleDescTrans D ψ₀ t f) := by
  refine IsPushout.of_left ?_ (etaleDescψ_trans D ψ₀ t f).symm (etaleDesc_isPushout D ψ₀ t j)
  rw [etaleDescRingMap_comp, etaleDescκ_trans, reassoc_of% (Over.w f)]
  exact etaleDesc_isPushout D ψ₀ t j'

lemma etaleDesc_etale (hψ₀ : ψ₀.hom.Etale) (j : Over j₁) :
    Etale (Spec.map (etaleDescψ D ψ₀ t j)) := by
  have h1 : Etale (Spec.map ψ₀) := HasRingHomProperty.Spec_iff.mpr hψ₀
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_SpecMap_of_isPushout _ _ _ _ (etaleDesc_isPushout D ψ₀ t j).flip) h1


section Stage

variable {A Cw : CommRingCat.{u}} (a : ∀ j : J, unop (D.obj j).left ⟶ A)
  (ha : ∀ {j j' : J} (f : j' ⟶ j), etaleDescRingMap D f ≫ a j' = a j)
  (φ : A ⟶ Cw) (θ₀ : C₀ ⟶ Cw) (hpo : IsPushout (a j₀) ψ₀ φ θ₀)

include ha hpo in
lemma etaleDescθ_aux (j : Over j₁) :
    etaleDescRingMap D (j.hom ≫ t) ≫ a j.left ≫ φ = ψ₀ ≫ θ₀ := by
  rw [← Category.assoc, ha, hpo.w]

/-- The map from the stage `j` to the descended ring. -/
noncomputable def etaleDescθ (j : Over j₁) : etaleDescRing D ψ₀ t j ⟶ Cw :=
  pushout.desc (a j.left ≫ φ) θ₀ (etaleDescθ_aux D ψ₀ t a ha φ θ₀ hpo j)

@[reassoc (attr := simp)]
lemma etaleDescψ_θ (j : Over j₁) :
    etaleDescψ D ψ₀ t j ≫ etaleDescθ D ψ₀ t a ha φ θ₀ hpo j = a j.left ≫ φ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma etaleDescκ_θ (j : Over j₁) :
    etaleDescκ D ψ₀ t j ≫ etaleDescθ D ψ₀ t a ha φ θ₀ hpo j = θ₀ :=
  pushout.inr_desc _ _ _

lemma etaleDescθ_isPushout (j : Over j₁) :
    IsPushout (a j.left) (etaleDescψ D ψ₀ t j) φ (etaleDescθ D ψ₀ t a ha φ θ₀ hpo j) := by
  refine IsPushout.of_left ?_ (etaleDescψ_θ D ψ₀ t a ha φ θ₀ hpo j).symm
    (etaleDesc_isPushout D ψ₀ t j)
  rw [ha, etaleDescκ_θ]
  exact hpo

@[reassoc (attr := simp)]
lemma etaleDescTrans_θ {j j' : Over j₁} (f : j' ⟶ j) :
    etaleDescTrans D ψ₀ t f ≫ etaleDescθ D ψ₀ t a ha φ θ₀ hpo j' =
      etaleDescθ D ψ₀ t a ha φ θ₀ hpo j := by
  apply pushout.hom_ext
  · change etaleDescψ D ψ₀ t j ≫ _ = etaleDescψ D ψ₀ t j ≫ _
    rw [etaleDescψ_trans_assoc, etaleDescψ_θ, etaleDescψ_θ, reassoc_of% (ha f.left)]
  · change etaleDescκ D ψ₀ t j ≫ _ = etaleDescκ D ψ₀ t j ≫ _
    simp

end Stage

variable (hψ₀ : ψ₀.hom.Etale)

/-- The stage `j` of the descended affine étale scheme. -/
noncomputable def etaleDescObj (j : Over j₁) : X.AffineEtale :=
  haveI := etaleDesc_etale D ψ₀ t hψ₀ j
  haveI : Etale (D.obj j.left).hom := (D.obj j.left).prop
  Scheme.AffineEtale.mk (Spec.map (etaleDescψ D ψ₀ t j) ≫ (D.obj j.left).hom)

/-- The descended affine étale schemes as a functor on `Over j₁`. -/
noncomputable def etaleDescFunctor : Over j₁ ⥤ X.AffineEtale where
  obj := etaleDescObj D ψ₀ t hψ₀
  map {j j'} f := MorphismProperty.CostructuredArrow.homMk (etaleDescTrans D ψ₀ t f).op trivial (by
    change Spec.map (etaleDescTrans D ψ₀ t f) ≫ Spec.map (etaleDescψ D ψ₀ t j') ≫
      (D.obj j'.left).hom = Spec.map (etaleDescψ D ψ₀ t j) ≫ (D.obj j.left).hom
    rw [← Spec.map_comp_assoc, etaleDescψ_trans, Spec.map_comp_assoc, etaleDescRingMap_w])
  map_id j := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    apply pushout.hom_ext
    · change etaleDescψ D ψ₀ t j ≫ etaleDescTrans D ψ₀ t (𝟙 j) = etaleDescψ D ψ₀ t j ≫ 𝟙 _
      rw [etaleDescψ_trans, Category.comp_id, Over.id_left, etaleDescRingMap_id, Category.id_comp]
    · change etaleDescκ D ψ₀ t j ≫ etaleDescTrans D ψ₀ t (𝟙 j) = etaleDescκ D ψ₀ t j ≫ 𝟙 _
      simp
  map_comp {j j' j''} f f' := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    apply pushout.hom_ext
    · change etaleDescψ D ψ₀ t j'' ≫ etaleDescTrans D ψ₀ t (f ≫ f') =
        etaleDescψ D ψ₀ t j'' ≫ etaleDescTrans D ψ₀ t f' ≫ etaleDescTrans D ψ₀ t f
      rw [etaleDescψ_trans, etaleDescψ_trans_assoc, etaleDescψ_trans, ← Category.assoc,
        etaleDescRingMap_comp]
      rfl
    · change etaleDescκ D ψ₀ t j'' ≫ etaleDescTrans D ψ₀ t (f ≫ f') =
        etaleDescκ D ψ₀ t j'' ≫ etaleDescTrans D ψ₀ t f' ≫ etaleDescTrans D ψ₀ t f
      simp

/-- The descended schemes map to the original presentation. -/
noncomputable def etaleDescτ : etaleDescFunctor D ψ₀ t hψ₀ ⟶ Over.forget j₁ ⋙ D where
  app j := MorphismProperty.CostructuredArrow.homMk (etaleDescψ D ψ₀ t j).op trivial rfl
  naturality {j j'} f := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    exact etaleDescψ_trans D ψ₀ t f

end DescentConstruction


set_option backward.isDefEq.respectTransparency false in
/-- C1: an affine étale `W → V` over a presented `V` descends to some stage `j₀`, and then to
every later stage `j₁ ⟶ j₀`, with cartesian stage squares and cartesian transition squares.

This is the scheme-level form of Stacks 00U2 (9) (see also Stacks 01ZM, 07RP): writing
`V = lim D_j` with `D_j = Spec A_j`, we have `V = Spec (colim A_j)`, the étale algebra
`Γ(W)` descends to an étale `A_{j₀}`-algebra `C₀`, and `W_j := Spec (A_j ⊗_{A_{j₀}} C₀)`. -/
theorem EtaleProPresentation.exists_descent {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W : Y.Etale} (P : EtaleProPresentation p J V) [IsAffine W.left] (g : W ⟶ V) :
    ∃ (j₀ : J), ∀ (j₁ : J) (_ : j₁ ⟶ j₀), ∃ (PW : EtaleProPresentation p (Over j₁) W)
      (h : PW.Hom (P.reindex j₁) g),
      (∀ j, IsPullback (PW.π.app j) g.left ((affineEtaleToScheme X).map (h.τ.app j))
        ((P.reindex j₁).π.app j)) ∧
      (∀ {j j' : Over j₁} (f : j' ⟶ j), IsPullback ((affineEtaleToScheme X).map (PW.D.map f))
        ((affineEtaleToScheme X).map (h.τ.app j')) ((affineEtaleToScheme X).map (h.τ.app j))
        ((affineEtaleToScheme X).map ((P.reindex j₁).D.map f))) := by
  let F : J ⥤ CommRingCat.{u}ᵒᵖ :=
    P.D ⋙ MorphismProperty.CostructuredArrow.forget _ _ _ _ ⋙ CostructuredArrow.proj _ _
  let Bf : Jᵒᵖ ⥤ CommRingCat.{u} := F.leftOp
  let cA := colimit.cocone Bf
  let hL : IsLimit (Scheme.Spec.mapCone (coneOfCoconeLeftOp cA)) :=
    isLimitOfPreserves Scheme.Spec (isLimitConeOfCoconeLeftOp F (colimit.isColimit Bf))
  let eV : V.left ≅ Spec (colimit Bf) := P.isLimit.conePointUniqueUpToIso hL
  have heV : ∀ j, eV.hom ≫ Spec.map (colimit.ι Bf (op j)) = P.π.app j := fun j =>
    P.isLimit.conePointUniqueUpToIso_hom_comp hL j
  let eW := W.left.isoSpec
  let φ : colimit Bf ⟶ Γ(W.left, ⊤) := Spec.preimage (eW.inv ≫ g.left ≫ eV.hom)
  have hφ' : Spec.map φ = eW.inv ≫ g.left ≫ eV.hom := Spec.map_preimage _
  have hgφ : g.left ≫ eV.hom = eW.hom ≫ Spec.map φ := by rw [hφ']; simp
  have hφ : φ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hφ']
    infer_instance
  obtain ⟨i, C₀, ψ₀, θ₀, hψ₀, hpo⟩ := etale_descent_obj Bf cA (colimit.isColimit _) φ hφ
  refine ⟨unop i, fun j₁ t => ?_⟩
  let a : ∀ j : J, unop (P.D.obj j).left ⟶ colimit Bf := fun j => colimit.ι Bf (op j)
  have ha : ∀ {j j' : J} (f : j' ⟶ j), etaleDescRingMap P.D f ≫ a j' = a j := fun f =>
    colimit.w Bf f.op
  let D' := etaleDescFunctor P.D ψ₀ t hψ₀
  let θ := etaleDescθ P.D ψ₀ t a ha φ θ₀ hpo
  let πW : (Functor.const (Over j₁)).obj W.left ⟶ D' ⋙ affineEtaleToScheme X :=
    { app j := eW.hom ≫ Spec.map (θ j)
      naturality {j j'} f := by
        simp only [Functor.const_obj_map, Category.assoc]
        change _ = eW.hom ≫ Spec.map _ ≫ Spec.map (etaleDescTrans P.D ψ₀ t f)
        rw [← Spec.map_comp, etaleDescTrans_θ]
        exact Category.id_comp _ }
  have hsq : ∀ j, IsPullback (πW.app j) g.left (Spec.map (etaleDescψ P.D ψ₀ t j))
      (P.π.app j.left) := by
    intro j
    have h := (isPullback_SpecMap_of_isPushout _ _ _ _
      (etaleDescθ_isPushout P.D ψ₀ t a ha φ θ₀ hpo j)).flip
    refine h.of_iso eW.symm (Iso.refl _) eV.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, πW, Iso.inv_hom_id_assoc]
      rfl
    · rw [hφ']; simp
    · simp
    · simp [← heV j.left, a]
  have htr : ∀ {j j' : Over j₁} (f : j' ⟶ j), IsPullback (Spec.map (etaleDescTrans P.D ψ₀ t f))
      (Spec.map (etaleDescψ P.D ψ₀ t j')) (Spec.map (etaleDescψ P.D ψ₀ t j))
      (Spec.map (etaleDescRingMap P.D f.left)) := fun f =>
    (isPullback_SpecMap_of_isPushout _ _ _ _ (etaleDescTrans_isPushout P.D ψ₀ t f)).flip
  let PW : EtaleProPresentation p (Over j₁) W :=
    { D := D'
      π := πW
      isLimit := isLimitOfIsPullbackOfIsTerminal
        (Functor.whiskerRight (etaleDescτ P.D ψ₀ t hψ₀) (affineEtaleToScheme X))
        (P.reindex j₁).isLimit g.left πW Over.mkIdTerminal (hsq _) (fun j => (hsq j).w)
        (fun f => htr f)
      w j := by
        change πW.app j ≫ Spec.map (etaleDescψ P.D ψ₀ t j) ≫ (P.D.obj j.left).hom = _
        rw [← Category.assoc, (hsq j).w, Category.assoc]
        erw [P.w j.left]
        have hg : g.left ≫ V.hom = W.hom := by simp
        rw [← Category.assoc, hg] }
  exact ⟨PW, ⟨etaleDescτ P.D ψ₀ t hψ₀, fun j => (hsq j).w⟩, hsq, fun f => htr f⟩


end ZInQ.Manuscript.RC.KatoSupport

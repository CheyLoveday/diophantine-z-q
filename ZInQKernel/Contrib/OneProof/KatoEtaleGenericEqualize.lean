module

public import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage
public import ZInQKernel.Contrib.OneProof.EtaleFieldGalois

/-! Two maps of étale schemes over the generic point of an integral affine
scheme, out of the generic fibre of an étale scheme `W`, which agree at a
geometric point become equal after shrinking `W` to a Zariski open
neighbourhood of the image of that point. -/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Contrib.EtaleGenericStalk

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

local instance equalizeHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance equalizeStableAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

/-- Two morphisms `a, a'` over a common base into an étale scheme agree on an open
subscheme containing the image of any morphism that equalises them. -/
theorem exists_opens_equalize {X Y T P : Scheme.{u}} (v : Y ⟶ T) [Etale v]
    (a a' : X ⟶ Y) (ha : a ≫ v = a' ≫ v) (x : P ⟶ X) (hx : x ≫ a = x ≫ a') :
    ∃ U : X.Opens, Set.range x ⊆ U ∧
      ∀ (Z : Scheme.{u}) (g : Z ⟶ X), Set.range g ⊆ U → g ≫ a = g ≫ a' := by
  let e : X ⟶ pullback v v := pullback.lift a a' ha
  have hι : pullback.snd (pullback.diagonal v) e ≫ a =
      pullback.snd (pullback.diagonal v) e ≫ a' := by
    have h1 : e ≫ pullback.fst v v = a := pullback.lift_fst _ _ _
    have h2 : e ≫ pullback.snd v v = a' := pullback.lift_snd _ _ _
    rw [← h1, ← h2, ← pullback.condition_assoc, ← pullback.condition_assoc]
    simp
  refine ⟨(pullback.snd (pullback.diagonal v) e).opensRange, ?_, ?_⟩
  · have hxE : pullback.lift (x ≫ a) x (by
        apply pullback.hom_ext <;> simp [e, hx]) ≫
        pullback.snd (pullback.diagonal v) e = x := pullback.lift_snd _ _ _
    rintro _ ⟨z, rfl⟩
    exact ⟨_, by rw [← hxE, Scheme.Hom.comp_apply]⟩
  · intro Z g hg
    rw [← IsOpenImmersion.lift_fac (pullback.snd (pullback.diagonal v) e) g
      (by simpa using hg), Category.assoc, Category.assoc, hι]

/-- Along a preimmersion, every open subset of the source is the preimage of an
open subset of the target. -/
theorem exists_opens_preimage {X A : Scheme.{u}} (f : X ⟶ A) [IsPreimmersion f]
    (U : X.Opens) : ∃ O : A.Opens, ∀ x, f x ∈ O ↔ x ∈ U := by
  obtain ⟨O, hO, hOU⟩ := f.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  exact ⟨⟨O, hO⟩, fun x => Set.ext_iff.mp hOU x⟩

/-- The base change of an open subscheme `O` along `f` is an open immersion
whose image is the preimage of `O`. -/
theorem isPullback_opens_range {Q X A : Scheme.{u}} {O : A.Opens} {g : Q ⟶ X}
    {f' : Q ⟶ O} {f : X ⟶ A} (sq : IsPullback g f' f O.ι) (U : X.Opens)
    (hU : ∀ x, f x ∈ O ↔ x ∈ U) : IsOpenImmersion g ∧ Set.range g = U := by
  refine ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rw [SetLike.mem_coe, ← hU, ← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact (f' z).2
  · intro hx
    rw [SetLike.mem_coe, ← hU] at hx
    obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback sq x ⟨_, hx⟩ rfl
    exact ⟨q, hq⟩

theorem exists_etale_equalize_aux {S T P : Scheme.{u}} (η : T ⟶ S) [IsPreimmersion η]
    (p : P ⟶ T) {W : S.Etale} {V : T.Etale}
    (s s' : (etaleBaseChange η).obj W ⟶ V)
    (w : Over.mk p ⟶ (Scheme.Etale.forget _).obj ((etaleBaseChange η).obj W))
    (h : w ≫ (Scheme.Etale.forget _).map s = w ≫ (Scheme.Etale.forget _).map s') :
    ∃ (W' : S.Etale) (t : W' ⟶ W)
      (w' : Over.mk p ⟶ (Scheme.Etale.forget _).obj ((etaleBaseChange η).obj W')),
      w' ≫ (Scheme.Etale.forget _).map ((etaleBaseChange η).map t) = w ∧
      (etaleBaseChange η).map t ≫ s = (etaleBaseChange η).map t ≫ s' := by
  have hs : s.left ≫ V.hom = ((etaleBaseChange η).obj W).hom :=
    CategoryTheory.Over.w ((Scheme.Etale.forget _).map s)
  have hs' : s'.left ≫ V.hom = ((etaleBaseChange η).obj W).hom :=
    CategoryTheory.Over.w ((Scheme.Etale.forget _).map s')
  have hw : w.left ≫ s.left = w.left ≫ s'.left := congrArg CommaMorphism.left h
  obtain ⟨U, hxU, hU⟩ := exists_opens_equalize V.hom s.left s'.left (hs.trans hs'.symm) w.left hw
  obtain ⟨O, hO⟩ := exists_opens_preimage (pullback.fst W.hom η) U
  let W' : S.Etale := Scheme.Etale.mk (O.ι ≫ W.hom)
  let t : W' ⟶ W := MorphismProperty.Over.homMk O.ι rfl
  obtain ⟨hgi, hgr⟩ := isPullback_opens_range (etaleBaseChange_isPullback_fst η t) U hO
  have hwg : Set.range w.left ⊆ Set.range ((etaleBaseChange η).map t).left := by
    exact fun x hx => hgr.ge (hxU hx)
  have hg : ((etaleBaseChange η).map t).left ≫ ((etaleBaseChange η).obj W).hom =
      ((etaleBaseChange η).obj W').hom :=
    CategoryTheory.Over.w ((Scheme.Etale.forget _).map ((etaleBaseChange η).map t))
  have hw0 : w.left ≫ ((etaleBaseChange η).obj W).hom = p := CategoryTheory.Over.w w
  refine ⟨W', t, Over.homMk (IsOpenImmersion.lift (H := hgi) _ w.left hwg) ?_, ?_, ?_⟩
  · change _ ≫ ((etaleBaseChange η).obj W').hom = p
    rw [← hg]
    exact (IsOpenImmersion.lift_fac_assoc (H := hgi) _ _ hwg _).trans hw0
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac (H := hgi) _ _ _)
  · exact MorphismProperty.Over.Hom.ext (hU _ _ hgr.le)

theorem exists_etale_equalize (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    {W : (Spec (CommRingCat.of R)).Etale} {V : (Spec (CommRingCat.of K)).Etale}
    (s s' : (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W ⟶ V)
    (w : Fib K Ω ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W))
    (h : w ≫ (Scheme.Etale.forget _).map s = w ≫ (Scheme.Etale.forget _).map s') :
    ∃ (W' : (Spec (CommRingCat.of R)).Etale) (t : W' ⟶ W)
      (w' : Fib K Ω ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W')),
      w' ≫ (Scheme.Etale.forget _).map
          ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map t) = w ∧
      (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map t ≫ s =
        (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map t ≫ s' := by
  have : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  exact exists_etale_equalize_aux _ (geomPt K Ω) s s' w h

end ZInQ.Contrib.EtaleGenericStalk

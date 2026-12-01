import ZInQKernel.Contrib.OneProof.KatoEtaleK16Trace

/-! # Direct image along a split finite étale cover

Let `p : V' ⟶ V` have sections `σ i` (`i : Fin n`) such that `Sigma.desc σ : ∐ V ⟶ V'` is an
isomorphism. For `W` étale over `V`, the arrows `(𝟙, σ i) : W ⟶ W ×_V V'` form a covering family
whose members are monomorphisms with pairwise empty overlaps, so the sheaf condition gives
`H(W ×_V V') ≅ ∏ᵢ H(W)`. Hence `p_* H ≅ ⨁ᵢ (σ i)^{-1} H`, naturally in `H`, and `p_*` preserves
epimorphisms because ordinary restriction along an étale map does (it is a left adjoint).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Split

variable {V' V : Scheme.{u}} (p : V' ⟶ V)

/-- The arrow `(𝟙, a ≫ s) : X ⟶ X ×_V V'` for `a : X ⟶ V` and a section `s` of `p`. -/
def etaleR1Lift (s : V ⟶ V') (hs : s ≫ p = 𝟙 V) {X : Scheme.{u}} (a : X ⟶ V) :
    X ⟶ pullback a p :=
  pullback.lift (𝟙 X) (a ≫ s) (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])

theorem etaleR1Lift_fst (s : V ⟶ V') (hs : s ≫ p = 𝟙 V) {X : Scheme.{u}} (a : X ⟶ V) :
    etaleR1Lift p s hs a ≫ pullback.fst a p = 𝟙 X :=
  pullback.lift_fst _ _ _

theorem etaleR1Lift_snd (s : V ⟶ V') (hs : s ≫ p = 𝟙 V) {X : Scheme.{u}} (a : X ⟶ V) :
    etaleR1Lift p s hs a ≫ pullback.snd a p = a ≫ s :=
  pullback.lift_snd _ _ _

/-- The arrow `(𝟙, a ≫ s)` exhibits `X` as the pullback of `X ×_V V' ⟶ V'` along `s`. -/
theorem etaleR1Lift_isPullback (s : V ⟶ V') (hs : s ≫ p = 𝟙 V) {X : Scheme.{u}}
    (a : X ⟶ V) : IsPullback (etaleR1Lift p s hs a) a (pullback.snd a p) s := by
  refine IsPullback.of_right (h₁₂ := pullback.fst a p) (v₁₃ := a) (h₂₂ := p) ?_
    (etaleR1Lift_snd p s hs a) (IsPullback.of_hasPullback a p)
  rw [etaleR1Lift_fst, hs]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- Naturality of `(𝟙, a ≫ s)` with respect to a map over `V` and the induced map of
fibre products. -/
theorem etaleR1Lift_naturality (s : V ⟶ V') (hs : s ≫ p = 𝟙 V) {X₁ X₂ : Scheme.{u}}
    (a₁ : X₁ ⟶ V) (a₂ : X₂ ⟶ V) (g : X₁ ⟶ X₂) (hg : g ≫ a₂ = a₁)
    (m : pullback a₁ p ⟶ pullback a₂ p) (hm₁ : m ≫ pullback.fst a₂ p = pullback.fst a₁ p ≫ g)
    (hm₂ : m ≫ pullback.snd a₂ p = pullback.snd a₁ p) :
    g ≫ etaleR1Lift p s hs a₂ = etaleR1Lift p s hs a₁ ≫ m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hm₁, etaleR1Lift_fst, reassoc_of% etaleR1Lift_fst,
      Category.comp_id]
  · rw [Category.assoc, Category.assoc, hm₂, etaleR1Lift_snd, etaleR1Lift_snd,
      ← Category.assoc, hg]

/-- For a section `s` of `p` and `W` étale over `V`, the arrow `(𝟙, s) : W ⟶ W ×_V V'`,
as a map of schemes étale over `V'`. -/
def etaleR1SectionArrow (s : V ⟶ V') [Etale s] (hs : s ≫ p = 𝟙 V) (W : V.Etale) :
    (etalePostcompose s).obj W ⟶ (etaleBaseChange p).obj W :=
  MorphismProperty.Over.homMk (etaleR1Lift p s hs W.hom) (etaleR1Lift_snd p s hs W.hom) trivial

/-- The arrows `(𝟙, s)` are natural in `W`. -/
def etaleR1SectionNatTrans (s : V ⟶ V') [Etale s] (hs : s ≫ p = 𝟙 V) :
    etalePostcompose s ⟶ etaleBaseChange p where
  app W := etaleR1SectionArrow p s hs W
  naturality W₁ W₂ g := by
    apply MorphismProperty.Over.Hom.ext
    exact etaleR1Lift_naturality p s hs W₁.hom W₂.hom g.left (MorphismProperty.Over.w g)
      ((etaleBaseChange p).map g).left (etaleBaseChange_isPullback_fst p g).w
      (MorphismProperty.Over.w ((etaleBaseChange p).map g))

/-- Restriction of the direct image along a section: `p_* H ⟶ s^{-1} H`. -/
def etaleR1SectionRestriction (s : V ⟶ V') [Etale s] (hs : s ≫ p = 𝟙 V) :
    etaleDirectImage p AddCommGrpCat.{u} ⟶ etaleOrdinaryRestriction s AddCommGrpCat.{u} :=
  Functor.sheafPushforwardContinuousNatTrans (etaleR1SectionNatTrans p s hs) AddCommGrpCat.{u} _ _

/-- The arrow `(𝟙, a ≫ s)` is a split monomorphism. -/
theorem etaleR1Lift_cancel (s : V ⟶ V') (hs : s ≫ p = 𝟙 V) {Z X : Scheme.{u}} (a : X ⟶ V)
    (f g : Z ⟶ X) (h : f ≫ etaleR1Lift p s hs a = g ≫ etaleR1Lift p s hs a) : f = g := by
  have h' := congrArg (fun k => k ≫ pullback.fst a p) h
  simp only [Category.assoc, etaleR1Lift_fst, Category.comp_id] at h'
  exact h'

/-- Two sections with disjoint images give arrows with empty overlap. -/
theorem etaleR1Lift_isEmpty {ι : Type} (σ : ι → (V ⟶ V')) (hσ : ∀ i, σ i ≫ p = 𝟙 V)
    (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j) {Z X : Scheme.{u}} (a : X ⟶ V)
    (fi fj : Z ⟶ X) {i j : ι}
    (h : fi ≫ etaleR1Lift p (σ i) (hσ i) a = fj ≫ etaleR1Lift p (σ j) (hσ j) a) (hij : i ≠ j) :
    IsEmpty Z := by
  have h' := congrArg (fun k => k ≫ pullback.snd a p) h
  simp only [Category.assoc, etaleR1Lift_snd] at h'
  refine ⟨fun z => hij (hdisj i j (a (fi z)) (a (fj z)) ?_)⟩
  have h'' := congrArg (fun k => k z) h'
  simpa only [Scheme.Hom.comp_apply] using h''

/-- An abelian group which is a zero object has a single element. -/
theorem etaleR1_eq_of_isZero {A : AddCommGrpCat.{u}} (hA : IsZero A) (a b : A) : a = b := by
  have h := hA.eq_of_src (𝟙 A) 0
  have ha : ∀ c : A, c = 0 := fun c => by
    simpa using congrArg (fun k : A ⟶ A => k c) h
  rw [ha a, ha b]

/-- A map into a finite biproduct of abelian groups is an isomorphism when every family of
elements is the family of components of a unique element. -/
theorem etaleR1_isIso_biproductLift {ι : Type} [Finite ι] {A : AddCommGrpCat.{u}}
    (B : ι → AddCommGrpCat.{u}) (r : ∀ i, A ⟶ B i)
    (h : ∀ x : ∀ i, B i, ∃! a : A, ∀ i, r i a = x i) : IsIso (biproduct.lift r) := by
  have hπ : ∀ (y : ↑(⨁ B)) (i : ι), (AddCommGrpCat.biproductIsoPi B).hom y i = biproduct.π B i y := by
    intro y i
    have h1 := AddCommGrpCat.biproductIsoPi_inv_comp_π_apply B i ((AddCommGrpCat.biproductIsoPi B).hom y)
    rw [Iso.hom_inv_id_apply] at h1
    exact h1.symm
  have hsep : ∀ y y' : ↑(⨁ B), (∀ i, biproduct.π B i y = biproduct.π B i y') → y = y' := by
    intro y y' hy
    have e : (AddCommGrpCat.biproductIsoPi B).hom y = (AddCommGrpCat.biproductIsoPi B).hom y' :=
      funext fun i => by rw [hπ, hπ, hy]
    simpa using congrArg (AddCommGrpCat.biproductIsoPi B).inv e
  have hl : ∀ (a : A) (i : ι), biproduct.π B i (biproduct.lift r a) = r i a := fun a i => by
    rw [← ConcreteCategory.comp_apply, biproduct.lift_π]
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a a' haa => ?_, fun y => ?_⟩
  · obtain ⟨t, -, ht⟩ := h (fun i => r i a)
    refine (ht a (fun i => rfl)).trans (ht a' (fun i => ?_)).symm
    rw [← hl, ← hl, haa]
  · obtain ⟨t, ht, -⟩ := h (fun i => biproduct.π B i y)
    exact ⟨t, hsep _ _ (fun i => by rw [hl, ht])⟩

variable {ι : Type} (σ : ι → (V ⟶ V')) [etaleR1SectionEtale : ∀ i, Etale (σ i)]

/-- The sheaf condition for the covering `(𝟙, σ i) : W ⟶ W ×_V V'`: sections over `W ×_V V'`
are families of sections over the copies of `W`. -/
theorem etaleR1_sections_existsUnique (hσ : ∀ i, σ i ≫ p = 𝟙 V) (hcov : ∀ x : V', ∃ i y, σ i y = x)
    (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j) (H : EtaleAb V') (W : V.Etale)
    (x : ∀ i, H.obj.obj (op ((etalePostcompose (σ i)).obj W))) :
    ∃! t : H.obj.obj (op ((etaleBaseChange p).obj W)),
      ∀ i, H.obj.map (etaleR1SectionArrow p (σ i) (hσ i) W).op t = x i := by
  have hS : Sieve.ofArrows _ (fun i => etaleR1SectionArrow p (σ i) (hσ i) W) ∈
      V'.smallEtaleTopology ((etaleBaseChange p).obj W) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i, y, hy⟩ := hcov (pullback.snd W.hom p z)
    obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback
      (etaleR1Lift_isPullback p (σ i) (hσ i) W.hom) z y hy.symm
    exact Set.mem_iUnion.mpr ⟨i, w, hw⟩
  have hF := (isSheaf_iff_isSheaf_of_type _ _).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ H.obj (forget AddCommGrpCat.{u}) H.property)
  have h := (Presieve.isSheafFor_iff_generate _).mpr (hF _ hS)
  refine (Presieve.isSheafFor_arrows_iff _ _).mp h x ?_
  intro i j Z gi gj hij
  by_cases hij' : i = j
  · subst hij'
    have hg : gi = gj := MorphismProperty.Over.Hom.ext
      (etaleR1Lift_cancel p (σ i) (hσ i) W.hom gi.left gj.left (congrArg (fun k => k.left) hij))
    subst hg
    rfl
  · have hZ : IsEmpty Z.left := etaleR1Lift_isEmpty p σ hσ hdisj W.hom gi.left gj.left
      (congrArg (fun k => k.left) hij) hij'
    exact etaleR1_eq_of_isZero (etaleSectionsZeroOfEmpty H Z hZ) _ _

/-- Finite biproducts of abelian étale sheaves (from finite products in an abelian category). -/
local instance etaleR1HasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable [Finite ι]

/-- The comparison `p_* H ⟶ ⨁ᵢ (σ i)^{-1} H` given by the restrictions along the sections. -/
def etaleR1Comparison (hσ : ∀ i, σ i ≫ p = 𝟙 V) (H : EtaleAb V') :
    (etaleDirectImage p AddCommGrpCat.{u}).obj H ⟶
      ⨁ (fun i => (etaleOrdinaryRestriction (σ i) AddCommGrpCat.{u}).obj H) :=
  biproduct.lift (fun i => (etaleR1SectionRestriction p (σ i) (hσ i)).app H)

/-- The comparison is natural in the coefficient sheaf. -/
theorem etaleR1Comparison_naturality (hσ : ∀ i, σ i ≫ p = 𝟙 V) {H H' : EtaleAb V'} (φ : H ⟶ H') :
    (etaleDirectImage p AddCommGrpCat.{u}).map φ ≫ etaleR1Comparison p σ hσ H' =
      etaleR1Comparison p σ hσ H ≫
        biproduct.map (fun i => (etaleOrdinaryRestriction (σ i) AddCommGrpCat.{u}).map φ) := by
  apply biproduct.hom_ext
  intro j
  simp only [etaleR1Comparison, Category.assoc, biproduct.lift_π, biproduct.map_π,
    biproduct.lift_π_assoc]
  exact ((etaleR1SectionRestriction p (σ j) (hσ j)).naturality φ)

/-- The comparison is an isomorphism, by the sheaf condition for the covering by the sections. -/
theorem etaleR1Comparison_isIso (hσ : ∀ i, σ i ≫ p = 𝟙 V) (hcov : ∀ x : V', ∃ i y, σ i y = x)
    (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j) (H : EtaleAb V') :
    IsIso (etaleR1Comparison p σ hσ H) := by
  have happ : ∀ W : (V.Etale)ᵒᵖ, IsIso (((sheafToPresheaf V.smallEtaleTopology
      AddCommGrpCat.{u}).map (etaleR1Comparison p σ hσ H)).app W) := by
    rintro ⟨W⟩
    let E := sheafToPresheaf V.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj (op W)
    let etaleR1EvalAdditive : E.Additive := { map_add := fun {_ _ _ _} => rfl }
    have key : E.map (etaleR1Comparison p σ hσ H) ≫ (E.mapBiproduct _).hom =
        biproduct.lift (fun i => E.map ((etaleR1SectionRestriction p (σ i) (hσ i)).app H)) := by
      apply biproduct.hom_ext
      intro j
      rw [Category.assoc, Functor.mapBiproduct_hom]
      erw [biproduct.lift_π, biproduct.lift_π]
      rw [← E.map_comp, etaleR1Comparison, biproduct.lift_π]
    have hiso : IsIso (biproduct.lift
        (fun i => E.map ((etaleR1SectionRestriction p (σ i) (hσ i)).app H))) :=
      etaleR1_isIso_biproductLift _ _
        (fun x => etaleR1_sections_existsUnique p σ hσ hcov hdisj H W x)
    rw [← key] at hiso
    have h3 : IsIso (E.map (etaleR1Comparison p σ hσ H)) :=
      IsIso.of_isIso_comp_right _ (E.mapBiproduct _).hom
    exact h3
  have hpre : IsIso ((sheafToPresheaf V.smallEtaleTopology AddCommGrpCat.{u}).map
      (etaleR1Comparison p σ hσ H)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (sheafToPresheaf V.smallEtaleTopology AddCommGrpCat.{u})

/-- The direct image along a map with étale sections whose images are disjoint and cover the
source preserves epimorphisms of abelian étale sheaves. -/
theorem etaleR1DirectImage_preservesEpi_of_sections (hσ : ∀ i, σ i ≫ p = 𝟙 V)
    (hcov : ∀ x : V', ∃ i y, σ i y = x)
    (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j) :
    (etaleDirectImage p AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {H H'} φ _ := by
    have hH := etaleR1Comparison_isIso p σ hσ hcov hdisj H
    have hH' := etaleR1Comparison_isIso p σ hσ hcov hdisj H'
    have hepi : ∀ i, Epi ((etaleOrdinaryRestriction (σ i) AddCommGrpCat.{u}).map φ) := fun i => by
      have etaleR1RestrictionLeftAdjoint :=
        (etaleOrdinaryRestrictionAdjunction (σ i) AddCommGrpCat.{u}).isLeftAdjoint
      infer_instance
    have h2 : (etaleDirectImage p AddCommGrpCat.{u}).map φ = etaleR1Comparison p σ hσ H ≫
        biproduct.map (fun i => (etaleOrdinaryRestriction (σ i) AddCommGrpCat.{u}).map φ) ≫
          inv (etaleR1Comparison p σ hσ H') := by
      rw [← reassoc_of% (etaleR1Comparison_naturality p σ hσ φ), IsIso.hom_inv_id,
        Category.comp_id]
    rw [h2]
    infer_instance

end Split

/-- The direct image along a map with `n` sections exhibiting the source as `∐_{Fin n} V`
preserves epimorphisms of abelian étale sheaves. -/
theorem etaleR1DirectImage_preservesEpi_of_split {V' V : Scheme.{u}} (p : V' ⟶ V) {n : ℕ}
    (σ : Fin n → (V ⟶ V')) (hσ : ∀ i, σ i ≫ p = 𝟙 V) (hiso : IsIso (Sigma.desc σ)) :
    (etaleDirectImage p AddCommGrpCat.{u}).PreservesEpimorphisms := by
  have hopen : ∀ i, IsOpenImmersion (σ i) := fun i => by
    rw [← Sigma.ι_comp_desc σ i]
    infer_instance
  have etaleR1SplitEtale : ∀ i, Etale (σ i) := fun i => by
    have etaleR1SplitOpen := hopen i
    infer_instance
  refine etaleR1DirectImage_preservesEpi_of_sections p σ hσ ?_ ?_
  · intro x
    obtain ⟨i, y, hy⟩ :=
      (sigmaOpenCover (fun _ : Fin n => V)).exists_eq ((inv (Sigma.desc σ)) x)
    change Fin n at i
    change V at y
    change (Sigma.ι (fun _ : Fin n => V) i) y = (inv (Sigma.desc σ)) x at hy
    refine ⟨i, y, ?_⟩
    rw [← Sigma.ι_comp_desc σ i, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply,
      IsIso.inv_hom_id]
    rfl
  · intro i j a b h
    have hinj := congrArg (inv (Sigma.desc σ)) h
    rw [← Sigma.ι_comp_desc σ i, ← Sigma.ι_comp_desc σ j] at hinj
    simp only [← Scheme.Hom.comp_apply, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id] at hinj
    exact congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : Fin n => V) i j a b).mp hinj)

end ZInQ.Manuscript.RC.KatoSupport

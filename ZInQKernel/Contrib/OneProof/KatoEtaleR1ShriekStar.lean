import ZInQKernel.Contrib.OneProof.KatoEtaleK16Trace
import Mathlib.RingTheory.TotallySplit

/-! # Extension by zero versus direct image along a separated étale map

For an étale separated `π : U' ⟶ U` and an étale `U'`-scheme `W'`, the graph
`W' ⟶ W' ×_U U'` is the base change of the diagonal of `π`, hence has closed image; its
complement is an open subscheme `C`, and `W'`, `C` cover `W' ×_U U'` with no point in common.
The sheaf condition then extends a section on `W'` by zero on `C`. This gives a natural map
`G ⟶ π^{-1} π_* G`, whose adjoint under `π_! ⊣ π^{-1}` is the canonical comparison
`π_! ⟶ π_*`.

Main results.

* `etaleR1ShriekToStar π : π_! ⟶ π_*` for `π` étale and separated, characterized by
  `etaleR1ShriekToStar_homEquiv`: its adjoint is extension by zero along graphs.
* `etaleR1ShriekToStar_mono`: the comparison is a monomorphism. On the presheaf level
  `π_! G` is spanned by sections over lifts `s : W ⟶ U'` (`etaleR1Phi_surjective`), the map to
  `π_* G` sends them to extensions by zero along the graphs of the lifts (`etaleR1Lanιs_psi`),
  and near every point any two of finitely many lifts either agree or have disjoint graphs,
  since the diagonal of `π` is open and closed.
* `etaleR1ShriekToStar_isIso_of_splitting`: the comparison is an isomorphism if `π` splits over
  an étale surjection, i.e. if over it `U'` becomes a disjoint union of graphs of sections.
* `etaleR1ShriekToStar_isIso_of_finite`: for `π = Spec S ⟶ Spec R` finite étale of constant
  rank the comparison is an isomorphism, using a finite étale faithfully flat `R ⟶ T` with
  `T ⊗[R] S ≅ T^m` (`Algebra.IsFiniteSplit.exists_tensorProduct_of_etale`).
* `etaleR1DirectImageAdjunction`, `etaleR1Trace`: then `π_* ⊣ π^{-1}`, with unit extension by
  zero along graphs and counit the trace `π_* π^{-1} F ⟶ F`; `etaleR1TraceStar_comp` relates the
  trace for `π^*` to the trace `etaleK16Trace` of the K16 ladder. The finite étale affine case
  is `etaleR1DirectImageAdjunctionOfFinite` and `etaleR1TraceOfFinite`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Étale maps are stable under composition (local instance). -/
local instance etaleR1IsStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) where
  comp_mem f g hf hg := by
    let _ : Etale f := hf
    let _ : Etale g := hg
    exact Etale.etale_comp f g

/-- Étale schemes have pullbacks along any map (local instance). -/
local instance etaleR1HasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

/-- Étale maps are stable under base change along any map (local instance). -/
local instance etaleR1IsStableUnderBaseChangeAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)


section ClopenExtension

variable {X : Scheme.{u}} (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- A jointly surjective family of étale maps satisfies the sheaf condition for the
underlying presheaf of sets of an abelian étale sheaf. -/
theorem etaleSheaf_isSheafFor_ofArrows {B : X.Etale} {ι : Type} {Z : ι → X.Etale}
    (f : ∀ i, Z i ⟶ B) (hf : ⋃ i, Set.range (f i).left = Set.univ) :
    Presieve.IsSheafFor (G.obj ⋙ forget AddCommGrpCat.{u}) (Presieve.ofArrows Z f) := by
  have hF : Presieve.IsSheaf X.smallEtaleTopology (G.obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf (J := X.smallEtaleTopology) (P := G.obj)
        (s := forget AddCommGrpCat.{u}) G.property)
  exact hF.isSheafFor _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr hf)

/-- Sections of an abelian étale sheaf over an empty étale scheme are trivial. -/
theorem etaleSheaf_subsingleton_of_isEmpty {Z : X.Etale} (hZ : IsEmpty Z.left) :
    Subsingleton (G.obj.obj (op Z)) := by
  have h := (Presieve.isSheafFor_arrows_iff _ _).mp
    (etaleSheaf_isSheafFor_ofArrows G (Z := fun e : Empty => e.elim) (B := Z)
      (fun e => e.elim) (Set.eq_univ_of_forall fun z => (hZ.false z).elim))
    (fun e => e.elim) (fun e => e.elim)
  obtain ⟨t, -, ht⟩ := h
  exact ⟨fun a b => (ht a fun e => e.elim).trans (ht b fun e => e.elim).symm⟩

/-- Two étale maps into `B`, the first a monomorphism, whose images cover `B` and are disjoint:
the first is the inclusion of an open and closed piece, the second of its complement. -/
structure EtaleClopenPair {A B C : X.Etale} (i : A ⟶ B) (j : C ⟶ B) : Prop where
  mono : Mono i.left
  cover : ∀ b : B.left, b ∈ Set.range i.left ∨ b ∈ Set.range j.left
  disjoint : ∀ (a : A.left) (c : C.left), i.left a ≠ j.left c

variable {A B C : X.Etale} {i : A ⟶ B} {j : C ⟶ B}

/-- A section on the open and closed piece extends uniquely by zero on the complement. -/
theorem EtaleClopenPair.existsUnique (h : EtaleClopenPair i j) (x : G.obj.obj (op A)) :
    ∃! t : G.obj.obj (op B), G.obj.map i.op t = x ∧ G.obj.map j.op t = 0 := by
  let Z : Bool → X.Etale := fun b => Bool.rec C A b
  let f : ∀ b, Z b ⟶ B := fun b => Bool.rec (motive := fun b => Z b ⟶ B) j i b
  have hf : ⋃ b, Set.range (f b).left = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    rcases h.cover p with hp | hp
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
  have hS := (Presieve.isSheafFor_arrows_iff _ _).mp (etaleSheaf_isSheafFor_ofArrows G f hf)
  let y : ∀ b, G.obj.obj (op (Z b)) :=
    fun b => Bool.rec (motive := fun b => G.obj.obj (op (Z b))) 0 x b
  have hempty : ∀ {W : X.Etale} (g₁ : W ⟶ C) (g₂ : W ⟶ A), g₁ ≫ j = g₂ ≫ i →
      IsEmpty W.left := by
    intro W g₁ g₂ hg
    refine ⟨fun w => h.disjoint (g₂.left w) (g₁.left w) ?_⟩
    have e : g₁.left ≫ j.left = g₂.left ≫ i.left := by
      exact congrArg (fun k : W ⟶ B => k.left) hg
    have e' := congrArg (fun k : W.left ⟶ B.left => k w) e
    simpa using e'.symm
  have hy : Presieve.Arrows.Compatible (G.obj ⋙ forget AddCommGrpCat.{u}) f y := by
    intro b₁ b₂ W g₁ g₂ hg
    cases b₁ <;> cases b₂
    · change G.obj.map g₁.op 0 = G.obj.map g₂.op 0
      rw [map_zero, map_zero]
    · exact (etaleSheaf_subsingleton_of_isEmpty G (hempty g₁ g₂ hg)).elim _ _
    · exact (etaleSheaf_subsingleton_of_isEmpty G (hempty g₂ g₁ hg.symm)).elim _ _
    · have hg' : g₁ = g₂ := by
        apply MorphismProperty.Over.Hom.ext
        exact h.mono.right_cancellation _ _ (by exact congrArg (fun k : W ⟶ B => k.left) hg)
      subst hg'
      rfl
  obtain ⟨t, ht, huniq⟩ := hS y hy
  refine ⟨t, ⟨ht true, ht false⟩, fun t' ht' => huniq t' ?_⟩
  intro b
  cases b
  · exact ht'.2
  · exact ht'.1

/-- Extension by zero from an open and closed piece. -/
def EtaleClopenPair.ext (h : EtaleClopenPair i j) : G.obj.obj (op A) ⟶ G.obj.obj (op B) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => (h.existsUnique G x).choose
      map_zero' := ((h.existsUnique G 0).unique (h.existsUnique G 0).choose_spec.1
        ⟨map_zero _, map_zero _⟩)
      map_add' := fun x y => ((h.existsUnique G (x + y)).unique
        (h.existsUnique G (x + y)).choose_spec.1
        ⟨by rw [map_add, (h.existsUnique G x).choose_spec.1.1,
            (h.existsUnique G y).choose_spec.1.1],
          by rw [map_add, (h.existsUnique G x).choose_spec.1.2,
            (h.existsUnique G y).choose_spec.1.2, add_zero]⟩) }

theorem EtaleClopenPair.ext_restrict (h : EtaleClopenPair i j) (x : G.obj.obj (op A)) :
    G.obj.map i.op (h.ext G x) = x :=
  (h.existsUnique G x).choose_spec.1.1

theorem EtaleClopenPair.ext_restrict_compl (h : EtaleClopenPair i j) (x : G.obj.obj (op A)) :
    G.obj.map j.op (h.ext G x) = 0 :=
  (h.existsUnique G x).choose_spec.1.2

theorem EtaleClopenPair.eq_ext (h : EtaleClopenPair i j) {x : G.obj.obj (op A)}
    {t : G.obj.obj (op B)} (h₁ : G.obj.map i.op t = x) (h₂ : G.obj.map j.op t = 0) :
    t = h.ext G x :=
  (h.existsUnique G x).unique ⟨h₁, h₂⟩ (h.existsUnique G x).choose_spec.1

/-- Extension by zero is natural in the sheaf. -/
theorem EtaleClopenPair.ext_naturality (h : EtaleClopenPair i j)
    {G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : G ⟶ G') (x : G.obj.obj (op A)) :
    φ.hom.app (op B) (h.ext G x) = h.ext G' (φ.hom.app (op A) x) := by
  refine h.eq_ext G' ?_ ?_
  · rw [← ConcreteCategory.comp_apply, ← φ.hom.naturality, ConcreteCategory.comp_apply,
      h.ext_restrict]
  · rw [← ConcreteCategory.comp_apply, ← φ.hom.naturality, ConcreteCategory.comp_apply,
      h.ext_restrict_compl, map_zero]

end ClopenExtension

section Graph

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π]

/-- Postcomposition with `π` is left adjoint to base change along `π`; the unit is the graph. -/
def etaleR1GraphAdj : etalePostcompose π ⊣ etaleBaseChange π :=
  MorphismProperty.Over.mapPullbackAdj @Etale ⊤ π (inferInstance : Etale π) trivial

/-- The étale `U'`-scheme `W' ×_U U'`. -/
abbrev etaleR1Fiber (W' : U'.Etale) : U'.Etale :=
  (etaleBaseChange π).obj ((etalePostcompose π).obj W')

/-- The graph `W' ⟶ W' ×_U U'`. -/
abbrev etaleR1Graph (W' : U'.Etale) : W' ⟶ etaleR1Fiber π W' :=
  (etaleR1GraphAdj π).unit.app W'

theorem etaleR1Graph_left (W' : U'.Etale) :
    (etaleR1Graph π W').left = pullback.lift (𝟙 W'.left) W'.hom (Category.id_comp _) :=
  rfl

/-- A graph is a monomorphism. -/
theorem etaleR1_lift_mono {Y X S : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ S) :
    Mono (pullback.lift (𝟙 Y) g (by simp) : Y ⟶ pullback (g ≫ f) f) :=
  mono_of_mono_fac (pullback.lift_fst _ _ _)

/-- The map `W' ×_U U' ⟶ U' ×_U U'`. -/
def etaleR1DiagMap (W' : U'.Etale) : pullback (W'.hom ≫ π) π ⟶ pullback π π :=
  pullback.map (W'.hom ≫ π) π π π W'.hom (𝟙 U') (𝟙 U) (by simp) (by simp)

/-- The graph is the base change of the diagonal. -/
theorem etaleR1Graph_isPullback (W' : U'.Etale) :
    IsPullback W'.hom (etaleR1Graph π W').left (pullback.diagonal π) (etaleR1DiagMap π W') := by
  rw [etaleR1Graph_left]
  exact pullback_lift_diagonal_isPullback W'.hom π

variable [IsSeparated π]

/-- The preimage of the complement of the closed diagonal under a map to `U' ×_U U'`. -/
def etaleR1ComplOpensGen {P : Scheme.{u}} (q : P ⟶ pullback π π) : P.Opens :=
  ⟨q ⁻¹' (Set.range (pullback.diagonal π))ᶜ,
    q.continuous.isOpen_preimage _
      (pullback.diagonal π).isClosedEmbedding.isClosed_range.isOpen_compl⟩

omit [Etale π] in
theorem etaleR1ComplOpensGen_mem {P : Scheme.{u}} (q : P ⟶ pullback π π)
    (c : (etaleR1ComplOpensGen π q).toScheme) :
    q ((etaleR1ComplOpensGen π q).ι c) ∉ Set.range (pullback.diagonal π) :=
  c.2

omit [Etale π] in
theorem etaleR1ComplOpensGen_range {P : Scheme.{u}} (q : P ⟶ pullback π π) :
    Set.range (etaleR1ComplOpensGen π q).ι = {b | q b ∉ Set.range (pullback.diagonal π)} :=
  Scheme.Opens.range_ι _

/-- A map compatible with the maps to `U' ×_U U'` restricts to the complements. -/
def etaleR1ComplLiftGen {P₁ P₂ : Scheme.{u}} (q₁ : P₁ ⟶ pullback π π)
    (q₂ : P₂ ⟶ pullback π π) (g : P₁ ⟶ P₂) (hg : g ≫ q₂ = q₁) :
    (etaleR1ComplOpensGen π q₁).toScheme ⟶ (etaleR1ComplOpensGen π q₂).toScheme :=
  IsOpenImmersion.lift (etaleR1ComplOpensGen π q₂).ι ((etaleR1ComplOpensGen π q₁).ι ≫ g) (by
    rintro _ ⟨c, rfl⟩
    rw [etaleR1ComplOpensGen_range]
    change q₂ (g ((etaleR1ComplOpensGen π q₁).ι c)) ∉ _
    rw [← Scheme.Hom.comp_apply, hg]
    exact etaleR1ComplOpensGen_mem π q₁ c)

omit [Etale π] in
theorem etaleR1ComplLiftGen_fac {P₁ P₂ : Scheme.{u}} (q₁ : P₁ ⟶ pullback π π)
    (q₂ : P₂ ⟶ pullback π π) (g : P₁ ⟶ P₂) (hg : g ≫ q₂ = q₁) :
    etaleR1ComplLiftGen π q₁ q₂ g hg ≫ (etaleR1ComplOpensGen π q₂).ι =
      (etaleR1ComplOpensGen π q₁).ι ≫ g :=
  IsOpenImmersion.lift_fac _ _ _

omit [Etale π] in
theorem etaleR1ComplLiftGen_w {P₁ P₂ T : Scheme.{u}} (q₁ : P₁ ⟶ pullback π π)
    (q₂ : P₂ ⟶ pullback π π) (g : P₁ ⟶ P₂) (hg : g ≫ q₂ = q₁) (h₁ : P₁ ⟶ T) (h₂ : P₂ ⟶ T)
    (hh : g ≫ h₂ = h₁) :
    etaleR1ComplLiftGen π q₁ q₂ g hg ≫ (etaleR1ComplOpensGen π q₂).ι ≫ h₂ =
      (etaleR1ComplOpensGen π q₁).ι ≫ h₁ := by
  rw [← Category.assoc, etaleR1ComplLiftGen_fac, Category.assoc, hh]

/-- A map whose composite to `U' ×_U U'` avoids the diagonal factors through the complement. -/
def etaleR1ComplLiftTo {P Y : Scheme.{u}} (q : P ⟶ pullback π π) (f : Y ⟶ P)
    (hf : ∀ y, q (f y) ∉ Set.range (pullback.diagonal π)) :
    Y ⟶ (etaleR1ComplOpensGen π q).toScheme :=
  IsOpenImmersion.lift (etaleR1ComplOpensGen π q).ι f (by
    rintro _ ⟨y, rfl⟩
    rw [etaleR1ComplOpensGen_range]
    exact hf y)

omit [Etale π] in
theorem etaleR1ComplLiftTo_fac {P Y : Scheme.{u}} (q : P ⟶ pullback π π) (f : Y ⟶ P)
    (hf : ∀ y, q (f y) ∉ Set.range (pullback.diagonal π)) :
    etaleR1ComplLiftTo π q f hf ≫ (etaleR1ComplOpensGen π q).ι = f :=
  IsOpenImmersion.lift_fac _ _ _

/-- The complement of the graph: the preimage of the complement of the closed diagonal. -/
abbrev etaleR1ComplOpens (W' : U'.Etale) : (pullback (W'.hom ≫ π) π).Opens :=
  etaleR1ComplOpensGen π (etaleR1DiagMap π W')

/-- The complement of the graph as an étale `U'`-scheme. -/
def etaleR1Compl (W' : U'.Etale) : U'.Etale :=
  MorphismProperty.Over.mk ⊤ ((etaleR1ComplOpens π W').ι ≫ (etaleR1Fiber π W').hom)
    (MorphismProperty.comp_mem (@Etale : MorphismProperty Scheme.{u}) _ _ (by infer_instance)
      (etaleR1Fiber π W').prop)

/-- The inclusion of the complement of the graph. -/
def etaleR1ComplIncl (W' : U'.Etale) : etaleR1Compl π W' ⟶ etaleR1Fiber π W' :=
  MorphismProperty.Over.homMk (etaleR1ComplOpens π W').ι rfl trivial

theorem etaleR1ComplIncl_mem (W' : U'.Etale) (c : (etaleR1Compl π W').left) :
    etaleR1DiagMap π W' ((etaleR1ComplIncl π W').left c) ∉ Set.range (pullback.diagonal π) :=
  etaleR1ComplOpensGen_mem π (etaleR1DiagMap π W') c

/-- The graph and its complement form an open and closed decomposition of `W' ×_U U'`. -/
theorem etaleR1GraphPair (W' : U'.Etale) :
    EtaleClopenPair (etaleR1Graph π W') (etaleR1ComplIncl π W') where
  mono := by
    rw [etaleR1Graph_left]
    exact etaleR1_lift_mono W'.hom π
  cover b := by
    by_cases hb : etaleR1DiagMap π W' b ∈ Set.range (pullback.diagonal π)
    · left
      obtain ⟨y, hy⟩ := hb
      obtain ⟨p, -, hp⟩ :=
        Scheme.exists_preimage_of_isPullback (etaleR1Graph_isPullback π W') y b hy
      exact ⟨p, hp⟩
    · right
      change b ∈ Set.range (etaleR1ComplOpensGen π (etaleR1DiagMap π W')).ι
      rw [etaleR1ComplOpensGen_range]
      exact hb
  disjoint a c hac := by
    apply etaleR1ComplIncl_mem π W' c
    rw [← hac]
    refine ⟨W'.hom a, ?_⟩
    have w := (etaleR1Graph_isPullback π W').w
    exact congrArg (fun k : W'.left ⟶ pullback π π => k a) w

omit [IsSeparated π] in
/-- The graph is natural in the étale `U'`-scheme. -/
theorem etaleR1Graph_naturality {W₁ W₂ : U'.Etale} (f : W₁ ⟶ W₂) :
    etaleR1Graph π W₁ ≫ (etaleBaseChange π).map ((etalePostcompose π).map f) =
      f ≫ etaleR1Graph π W₂ :=
  ((etaleR1GraphAdj π).unit.naturality f).symm

omit [Etale π] [IsSeparated π] in
theorem etaleR1_pullbackMap_diag {W₁ W₂ : Scheme.{u}} (a₁ : W₁ ⟶ U') (a₂ : W₂ ⟶ U')
    (f : W₁ ⟶ W₂) (hf : f ≫ a₂ = a₁) :
    pullback.map (a₁ ≫ π) π (a₂ ≫ π) π f (𝟙 U') (𝟙 U) (by simp [← hf]) (by simp) ≫
      pullback.map (a₂ ≫ π) π π π a₂ (𝟙 U') (𝟙 U) (by simp) (by simp) =
      pullback.map (a₁ ≫ π) π π π a₁ (𝟙 U') (𝟙 U) (by simp) (by simp) := by
  apply pullback.hom_ext <;> simp [hf]

omit [IsSeparated π] in
theorem etaleR1DiagMap_naturality {W₁ W₂ : U'.Etale} (f : W₁ ⟶ W₂) :
    ((etaleBaseChange π).map ((etalePostcompose π).map f)).left ≫ etaleR1DiagMap π W₂ =
      etaleR1DiagMap π W₁ :=
  etaleR1_pullbackMap_diag π W₁.hom W₂.hom f.left (MorphismProperty.Over.w f)

/-- Base change maps the complement of the graph into the complement of the graph. -/
def etaleR1ComplMap {W₁ W₂ : U'.Etale} (f : W₁ ⟶ W₂) :
    etaleR1Compl π W₁ ⟶ etaleR1Compl π W₂ :=
  MorphismProperty.Over.homMk
    (etaleR1ComplLiftGen π _ _ _ (etaleR1DiagMap_naturality π f))
    (by
      exact etaleR1ComplLiftGen_w π _ _ _ (etaleR1DiagMap_naturality π f) _ _
        (MorphismProperty.Over.w ((etaleBaseChange π).map ((etalePostcompose π).map f))))
    trivial

theorem etaleR1ComplMap_fac {W₁ W₂ : U'.Etale} (f : W₁ ⟶ W₂) :
    etaleR1ComplMap π f ≫ etaleR1ComplIncl π W₂ =
      etaleR1ComplIncl π W₁ ≫ (etaleBaseChange π).map ((etalePostcompose π).map f) :=
  MorphismProperty.Over.Hom.ext
    (by exact etaleR1ComplLiftGen_fac π _ _ _ (etaleR1DiagMap_naturality π f))

variable (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

/-- Extension by zero along graphs is natural in the étale `U'`-scheme. -/
theorem etaleR1GraphExt_naturality {W₁ W₂ : U'.Etale} (f : W₁ ⟶ W₂) (x : G.obj.obj (op W₂)) :
    G.obj.map ((etaleBaseChange π).map ((etalePostcompose π).map f)).op
        ((etaleR1GraphPair π W₂).ext G x) =
      (etaleR1GraphPair π W₁).ext G (G.obj.map f.op x) := by
  refine (etaleR1GraphPair π W₁).eq_ext G ?_ ?_
  · rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp, etaleR1Graph_naturality,
      op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, EtaleClopenPair.ext_restrict]
  · rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp, ← etaleR1ComplMap_fac,
      op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, EtaleClopenPair.ext_restrict_compl,
      map_zero]

/-- The map `G ⟶ π^{-1} π_* G`: extension by zero along the graph `W' ⟶ W' ×_U U'`. -/
def etaleR1UnitApp :
    G ⟶ (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj
      ((etaleDirectImage π AddCommGrpCat.{u}).obj G) :=
  ObjectProperty.homMk
    { app := fun W => (etaleR1GraphPair π W.unop).ext G
      naturality := fun W₁ W₂ f => by
        ext x
        exact (etaleR1GraphExt_naturality π G f.unop x).symm }

theorem etaleR1UnitApp_app (W : U'.Etaleᵒᵖ) :
    (etaleR1UnitApp π G).hom.app W = (etaleR1GraphPair π W.unop).ext G :=
  rfl

/-- The natural transformation `𝟭 ⟶ π_* ⋙ π^{-1}` given by extension by zero along graphs. -/
def etaleR1Unit : 𝟭 (Sheaf U'.smallEtaleTopology AddCommGrpCat.{u}) ⟶
    etaleDirectImage π AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{u} where
  app G := etaleR1UnitApp π G
  naturality G G' φ := by
    ext W x
    exact ((etaleR1GraphPair π W.unop).ext_naturality G φ x).symm

end Graph

section Comparison

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]

/-- **The canonical comparison `π_! ⟶ π_*`** for an étale separated map: the adjoint, under
`π_! ⊣ π^{-1}`, of extension by zero along the graph `G ⟶ π^{-1} π_* G`. -/
def etaleR1ShriekToStar :
    etaleExtensionByZero π ⟶ etaleDirectImage π AddCommGrpCat.{u} :=
  (Functor.leftUnitor _).inv ≫ Functor.whiskerRight (etaleR1Unit π) (etaleExtensionByZero π) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (etaleDirectImage π AddCommGrpCat.{u})
      (etaleExtensionByZeroAdjunction π).counit ≫ (Functor.rightUnitor _).hom

/-- The comparison corresponds under `π_! ⊣ π^{-1}` to extension by zero along graphs. -/
theorem etaleR1ShriekToStar_homEquiv (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleExtensionByZeroAdjunction π).homEquiv _ _ ((etaleR1ShriekToStar π).app G) =
      etaleR1UnitApp π G := by
  have h : (etaleR1ShriekToStar π).app G =
      ((etaleExtensionByZeroAdjunction π).homEquiv _ _).symm (etaleR1UnitApp π G) := by
    rw [Adjunction.homEquiv_counit]
    simp [etaleR1ShriekToStar, etaleR1Unit]
  rw [h, Equiv.apply_symm_apply]

end Comparison

section GraphLift

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π]

omit [Etale π] in
/-- The graph of `s : Y ⟶ U'` over `a = s ≫ π` is the base change of the diagonal. -/
theorem etaleR1_isPullback_graph {Y : Scheme.{u}} (a : Y ⟶ U) (s : Y ⟶ U') (hs : s ≫ π = a) :
    IsPullback s (pullback.lift (𝟙 Y) s (by simp [hs]) : Y ⟶ pullback a π) (pullback.diagonal π)
      (pullback.map a π π π s (𝟙 U') (𝟙 U) (by simp [hs]) (by simp)) := by
  subst hs
  exact pullback_lift_diagonal_isPullback s π

variable {W : U.Etale}

/-- The graph `W ⟶ W ×_U U'` of a lift `s`. -/
def etaleR1GraphLeft (s : etaleLifts π W) : W.left ⟶ pullback W.hom π :=
  pullback.lift (𝟙 W.left) s.1 (by simp [s.2])

/-- The map `W ×_U U' ⟶ U' ×_U U'` induced by a lift `s`. -/
def etaleR1QMap (s : etaleLifts π W) : pullback W.hom π ⟶ pullback π π :=
  pullback.map W.hom π π π s.1 (𝟙 U') (𝟙 U) (by simp [s.2]) (by simp)

omit [Etale π] in
theorem etaleR1GraphLeft_isPullback (s : etaleLifts π W) :
    IsPullback s.1 (etaleR1GraphLeft π s) (pullback.diagonal π) (etaleR1QMap π s) :=
  etaleR1_isPullback_graph π W.hom s.1 s.2

/-- The pair of lifts `W ⟶ U' ×_U U'`. -/
def etaleR1EqMap (s t : etaleLifts π W) : W.left ⟶ pullback π π :=
  pullback.lift s.1 t.1 (by rw [s.2, t.2])

omit [Etale π] in
theorem etaleR1_lift_map_eq {Y : Scheme.{u}} (a : Y ⟶ U) (s t : Y ⟶ U') (hs : s ≫ π = a)
    (ht : t ≫ π = a) :
    (pullback.lift (𝟙 Y) s (by simp [hs]) : Y ⟶ pullback a π) ≫
      pullback.map a π π π t (𝟙 U') (𝟙 U) (by simp [ht]) (by simp) =
      pullback.lift t s (by rw [hs, ht]) := by
  apply pullback.hom_ext <;> simp

omit [Etale π] in
theorem etaleR1GraphLeft_QMap (s t : etaleLifts π W) :
    etaleR1GraphLeft π s ≫ etaleR1QMap π t = etaleR1EqMap π t s :=
  etaleR1_lift_map_eq π W.hom s.1 t.1 s.2 t.2

omit [Etale π] in
theorem etaleR1GraphLeft_QMap_apply (s t : etaleLifts π W) (a : W.left) :
    etaleR1QMap π t (etaleR1GraphLeft π s a) = etaleR1EqMap π t s a := by
  rw [← Scheme.Hom.comp_apply, etaleR1GraphLeft_QMap]

omit [Etale π] in
theorem etaleR1GraphLeft_range (s : etaleLifts π W) :
    Set.range (etaleR1GraphLeft π s) =
      {b | etaleR1QMap π s b ∈ Set.range (pullback.diagonal π)} := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨s.1 a, ?_⟩
    have w := (etaleR1GraphLeft_isPullback π s).w
    exact congrArg (fun k : W.left ⟶ pullback π π => k a) w
  · rintro ⟨y, hy⟩
    obtain ⟨p, -, hp⟩ :=
      Scheme.exists_preimage_of_isPullback (etaleR1GraphLeft_isPullback π s) y b hy
    exact ⟨p, hp⟩

omit [Etale π] in
/-- If the pair `(t, s)` meets the diagonal at `a`, the graph of `s` at `a` lies on the graph
of `t`. -/
theorem etaleR1_graph_mem_of_eqMap (s t : etaleLifts π W) (a : W.left)
    (h : etaleR1EqMap π t s a ∈ Set.range (pullback.diagonal π)) :
    ∃ a', etaleR1GraphLeft π t a' = etaleR1GraphLeft π s a := by
  have hr : etaleR1GraphLeft π s a ∈ Set.range (etaleR1GraphLeft π t) := by
    rw [etaleR1GraphLeft_range]
    change etaleR1QMap π t (etaleR1GraphLeft π s a) ∈ Set.range (pullback.diagonal π)
    rw [etaleR1GraphLeft_QMap_apply]
    exact h
  exact hr

/-- Two lifts whose pair lands in the diagonal coincide. -/
theorem etaleR1_lift_eq_of_range (s t : etaleLifts π W)
    (h : ∀ a, etaleR1EqMap π s t a ∈ Set.range (pullback.diagonal π)) : s = t := by
  have hsub : Set.range (etaleR1EqMap π s t) ⊆ Set.range (pullback.diagonal π) := by
    rintro _ ⟨a, rfl⟩
    exact h a
  let k := IsOpenImmersion.lift (pullback.diagonal π) (etaleR1EqMap π s t) hsub
  have hk : k ≫ pullback.diagonal π = etaleR1EqMap π s t := IsOpenImmersion.lift_fac _ _ _
  apply Subtype.ext
  have h1 : etaleR1EqMap π s t ≫ pullback.fst π π = s.1 := pullback.lift_fst _ _ _
  have h2 : etaleR1EqMap π s t ≫ pullback.snd π π = t.1 := pullback.lift_snd _ _ _
  rw [← h1, ← h2, ← hk, Category.assoc, Category.assoc, pullback.diagonal_fst,
    pullback.diagonal_snd]

end GraphLift

section GraphLiftPair

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π] {W : U.Etale}

/-- The graph of a lift, as a map of étale `U'`-schemes `(W, s) ⟶ W ×_U U'`. -/
def etaleR1GraphG (s : etaleLifts π W) : etaleLiftObj π s ⟶ (etaleBaseChange π).obj W :=
  MorphismProperty.Over.homMk (etaleR1GraphLeft π s) (by exact pullback.lift_snd _ _ _) trivial

/-- The complement of the graph of a lift. -/
def etaleR1ComplG (s : etaleLifts π W) : U'.Etale :=
  MorphismProperty.Over.mk ⊤
    ((etaleR1ComplOpensGen π (etaleR1QMap π s)).ι ≫ ((etaleBaseChange π).obj W).hom)
    (MorphismProperty.comp_mem (@Etale : MorphismProperty Scheme.{u}) _ _ (by infer_instance)
      ((etaleBaseChange π).obj W).prop)

/-- The inclusion of the complement of the graph of a lift. -/
def etaleR1ComplInclG (s : etaleLifts π W) : etaleR1ComplG π s ⟶ (etaleBaseChange π).obj W :=
  MorphismProperty.Over.homMk (etaleR1ComplOpensGen π (etaleR1QMap π s)).ι rfl trivial

/-- The graph of a lift and its complement decompose `W ×_U U'`. -/
theorem etaleR1PairG (s : etaleLifts π W) :
    EtaleClopenPair (etaleR1GraphG π s) (etaleR1ComplInclG π s) where
  mono := by
    change Mono (pullback.lift (𝟙 W.left) s.1 _ : W.left ⟶ pullback W.hom π)
    exact mono_of_mono_fac (pullback.lift_fst _ _ _)
  cover b := by
    by_cases hb : etaleR1QMap π s b ∈ Set.range (pullback.diagonal π)
    · left
      change b ∈ Set.range (etaleR1GraphLeft π s)
      rw [etaleR1GraphLeft_range]
      exact hb
    · right
      change b ∈ Set.range (etaleR1ComplOpensGen π (etaleR1QMap π s)).ι
      rw [etaleR1ComplOpensGen_range]
      exact hb
  disjoint a c hac := by
    apply etaleR1ComplOpensGen_mem π (etaleR1QMap π s) c
    change etaleR1QMap π s ((etaleR1ComplInclG π s).left c) ∈ _
    rw [← hac]
    have hr : (etaleR1GraphG π s).left a ∈ Set.range (etaleR1GraphLeft π s) := ⟨a, rfl⟩
    rw [etaleR1GraphLeft_range] at hr
    exact hr

omit [Etale π] [IsSeparated π] in
theorem etaleR1GraphToCompl_hf (s t : etaleLifts π W)
    (h : ∀ a, etaleR1EqMap π t s a ∉ Set.range (pullback.diagonal π)) (a : W.left) :
    etaleR1QMap π t (etaleR1GraphLeft π s a) ∉ Set.range (pullback.diagonal π) := by
  rw [etaleR1GraphLeft_QMap_apply]
  exact h a

/-- If the pair `(t, s)` avoids the diagonal, the graph of `s` lies in the complement of the
graph of `t`. -/
def etaleR1GraphToCompl (s t : etaleLifts π W)
    (h : ∀ a, etaleR1EqMap π t s a ∉ Set.range (pullback.diagonal π)) :
    etaleLiftObj π s ⟶ etaleR1ComplG π t :=
  MorphismProperty.Over.homMk
    (etaleR1ComplLiftTo π (etaleR1QMap π t) (etaleR1GraphLeft π s)
      (etaleR1GraphToCompl_hf π s t h))
    (by
      change etaleR1ComplLiftTo π _ _ _ ≫ (etaleR1ComplOpensGen π (etaleR1QMap π t)).ι ≫
        pullback.snd W.hom π = s.1
      rw [← Category.assoc, etaleR1ComplLiftTo_fac]
      exact pullback.lift_snd _ _ _)
    trivial

theorem etaleR1GraphToCompl_fac (s t : etaleLifts π W)
    (h : ∀ a, etaleR1EqMap π t s a ∉ Set.range (pullback.diagonal π)) :
    etaleR1GraphToCompl π s t h ≫ etaleR1ComplInclG π t = etaleR1GraphG π s :=
  MorphismProperty.Over.Hom.ext
    (by exact etaleR1ComplLiftTo_fac π _ _ (etaleR1GraphToCompl_hf π s t h))

end GraphLiftPair

section LanElements

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π]
  (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

/-- Presheaf extension by zero of the sheaf `G` along `π`. -/
abbrev etaleR1Lan : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((etalePostcompose π).op.lan : (U'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ _).obj G.obj

/-- The canonical map `G(V) ⟶ (π_! G)(W)` attached to an étale `U'`-scheme `V` and a map
`W ⟶ V` over `U`. -/
def etaleR1Lanι {W : U.Etale} (V : U'.Etale) (h : W ⟶ (etalePostcompose π).obj V) :
    G.obj.obj (op V) ⟶ (etaleR1Lan π G).obj (op W) :=
  (((etalePostcompose π).op.lanUnit.app G.obj).app (op V) : _) ≫ (etaleR1Lan π G).map h.op

theorem etaleR1Lanι_map {W W₀ : U.Etale} (V : U'.Etale) (h : W ⟶ (etalePostcompose π).obj V)
    (g : W₀ ⟶ W) :
    etaleR1Lanι π G V h ≫ (etaleR1Lan π G).map g.op = etaleR1Lanι π G V (g ≫ h) := by
  rw [etaleR1Lanι, etaleR1Lanι, Category.assoc, ← Functor.map_comp, ← op_comp]

theorem etaleR1Lanι_comp {W : U.Etale} {V V' : U'.Etale} (m : V' ⟶ V)
    (h : W ⟶ (etalePostcompose π).obj V') :
    etaleR1Lanι π G V (h ≫ (etalePostcompose π).map m) =
      G.obj.map m.op ≫ etaleR1Lanι π G V' h := by
  have hn := ((etalePostcompose π).op.lanUnit.app G.obj).naturality m.op
  rw [etaleR1Lanι, etaleR1Lanι, op_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  exact hn.symm

variable [IsSeparated π]

/-- The presheaf map `π_! G ⟶ π_* G` adjoint to extension by zero along graphs. -/
def etaleR1Psi : etaleR1Lan π G ⟶ ((etaleDirectImage π AddCommGrpCat.{u}).obj G).obj :=
  (((etalePostcompose π).op.lanAdjunction AddCommGrpCat.{u}).homEquiv _ _).symm
    (etaleR1UnitApp π G).hom

theorem etaleR1Lanι_psi {W : U.Etale} (V : U'.Etale) (h : W ⟶ (etalePostcompose π).obj V) :
    etaleR1Lanι π G V h ≫ (etaleR1Psi π G).app (op W) =
      (etaleR1UnitApp π G).hom.app (op V) ≫
        ((etaleDirectImage π AddCommGrpCat.{u}).obj G).obj.map h.op := by
  have h1 := Adjunction.homEquiv_unit ((etalePostcompose π).op.lanAdjunction AddCommGrpCat.{u})
    G.obj _ (etaleR1Psi π G)
  have h0 : (((etalePostcompose π).op.lanAdjunction AddCommGrpCat.{u}).homEquiv _ _)
      (etaleR1Psi π G) = (etaleR1UnitApp π G).hom :=
    Equiv.apply_symm_apply _ _
  rw [h0, Functor.lanAdjunction_unit] at h1
  have h2 : (etaleR1UnitApp π G).hom.app (op V) =
      (((etalePostcompose π).op.lanUnit.app G.obj).app (op V) : _) ≫
        (etaleR1Psi π G).app (op ((etalePostcompose π).obj V)) :=
    congrArg (fun φ => NatTrans.app φ (op V)) h1
  rw [h2, etaleR1Lanι, Category.assoc]
  exact (congrArg (fun k => (((etalePostcompose π).op.lanUnit.app G.obj).app (op V) : _) ≫ k)
    ((etaleR1Psi π G).naturality h.op)).trans (Category.assoc _ _ _).symm

end LanElements

section LanLifts

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π]
  (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

/-- The canonical map `G(W, s) ⟶ (π_! G)(W)` attached to a lift `s`. -/
def etaleR1Lanιs {W : U.Etale} (s : etaleLifts π W) :
    G.obj.obj (op (etaleLiftObj π s)) ⟶ (etaleR1Lan π G).obj (op W) :=
  etaleR1Lanι π G (etaleLiftObj π s) (etaleLiftUnit π s)

/-- Restriction of a lift along a map of étale `U`-schemes. -/
def etaleR1LiftComp {W W₀ : U.Etale} (s : etaleLifts π W) (g : W₀ ⟶ W) : etaleLifts π W₀ :=
  ⟨g.left ≫ s.1, by rw [Category.assoc, s.2]; exact MorphismProperty.Over.w g⟩

/-- The map of lift objects induced by restricting a lift. -/
def etaleR1LiftCompMap {W W₀ : U.Etale} (s : etaleLifts π W) (g : W₀ ⟶ W) :
    etaleLiftObj π (etaleR1LiftComp π s g) ⟶ etaleLiftObj π s :=
  MorphismProperty.Over.homMk g.left rfl trivial

theorem etaleR1LiftUnit_comp {W W₀ : U.Etale} (s : etaleLifts π W) (g : W₀ ⟶ W) :
    g ≫ etaleLiftUnit π s =
      etaleLiftUnit π (etaleR1LiftComp π s g) ≫
        (etalePostcompose π).map (etaleR1LiftCompMap π s g) :=
  MorphismProperty.Over.Hom.ext (by exact (Category.comp_id _).trans (Category.id_comp _).symm)

theorem etaleR1Lanιs_map {W W₀ : U.Etale} (s : etaleLifts π W) (g : W₀ ⟶ W) :
    etaleR1Lanιs π G s ≫ (etaleR1Lan π G).map g.op =
      G.obj.map (etaleR1LiftCompMap π s g).op ≫ etaleR1Lanιs π G (etaleR1LiftComp π s g) := by
  rw [etaleR1Lanιs, etaleR1Lanι_map, etaleR1LiftUnit_comp, etaleR1Lanι_comp]
  rfl

/-- The lift determined by a map `W ⟶ V` over `U`. -/
def etaleR1LiftOf {W : U.Etale} {V : U'.Etale} (h : W ⟶ (etalePostcompose π).obj V) :
    etaleLifts π W :=
  ⟨h.left ≫ V.hom, (Category.assoc _ _ _).trans (MorphismProperty.Over.w h)⟩

/-- The map from the lift object to `V`. -/
def etaleR1LiftOfMap {W : U.Etale} {V : U'.Etale} (h : W ⟶ (etalePostcompose π).obj V) :
    etaleLiftObj π (etaleR1LiftOf π h) ⟶ V :=
  MorphismProperty.Over.homMk h.left rfl trivial

theorem etaleR1LiftOf_fac {W : U.Etale} {V : U'.Etale} (h : W ⟶ (etalePostcompose π).obj V) :
    etaleLiftUnit π (etaleR1LiftOf π h) ≫ (etalePostcompose π).map (etaleR1LiftOfMap π h) = h :=
  MorphismProperty.Over.Hom.ext (by exact Category.id_comp _)

theorem etaleR1Lanι_eq_lanιs {W : U.Etale} {V : U'.Etale} (h : W ⟶ (etalePostcompose π).obj V) :
    etaleR1Lanι π G V h = G.obj.map (etaleR1LiftOfMap π h).op ≫
      etaleR1Lanιs π G (etaleR1LiftOf π h) := by
  conv_lhs => rw [← etaleR1LiftOf_fac π h]
  rw [etaleR1Lanι_comp]
  rfl

end LanLifts

section PsiLifts

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]
  (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

omit [Etale π] [IsSeparated π] in
theorem etaleR1_graph_unit {Y : Scheme.{u}} (a : Y ⟶ U) (s : Y ⟶ U') (hs : s ≫ π = a) :
    (pullback.lift (𝟙 Y) s (by simp [hs]) : Y ⟶ pullback a π) ≫
      pullback.map a π (s ≫ π) π (𝟙 Y) (𝟙 U') (𝟙 U) (by simp [hs]) (by simp) =
      (pullback.lift (𝟙 Y) s (Category.id_comp _) : Y ⟶ pullback (s ≫ π) π) := by
  apply pullback.hom_ext <;> simp

omit [Etale π] [IsSeparated π] in
theorem etaleR1_q_unit {Y : Scheme.{u}} (a : Y ⟶ U) (s : Y ⟶ U') (hs : s ≫ π = a) :
    pullback.map a π (s ≫ π) π (𝟙 Y) (𝟙 U') (𝟙 U) (by simp [hs]) (by simp) ≫
      pullback.map (s ≫ π) π π π s (𝟙 U') (𝟙 U) (by simp) (by simp) =
      pullback.map a π π π s (𝟙 U') (𝟙 U) (by simp [hs]) (by simp) := by
  apply pullback.hom_ext <;> simp

variable {W : U.Etale}

omit [IsSeparated π] in
theorem etaleR1GraphG_unit (s : etaleLifts π W) :
    etaleR1GraphG π s ≫ (etaleBaseChange π).map (etaleLiftUnit π s) =
      etaleR1Graph π (etaleLiftObj π s) :=
  MorphismProperty.Over.Hom.ext (by exact etaleR1_graph_unit π W.hom s.1 s.2)

omit [IsSeparated π] in
theorem etaleR1QMap_unit (s : etaleLifts π W) :
    ((etaleBaseChange π).map (etaleLiftUnit π s)).left ≫
      etaleR1DiagMap π (etaleLiftObj π s) = etaleR1QMap π s :=
  etaleR1_q_unit π W.hom s.1 s.2

/-- The complement of the graph of a lift maps to the complement of the graph of the lift
object. -/
def etaleR1ComplToCompl (s : etaleLifts π W) :
    etaleR1ComplG π s ⟶ etaleR1Compl π (etaleLiftObj π s) :=
  MorphismProperty.Over.homMk (etaleR1ComplLiftGen π _ _ _ (etaleR1QMap_unit π s))
    (by
      exact etaleR1ComplLiftGen_w π _ _ _ (etaleR1QMap_unit π s) _ _
        (MorphismProperty.Over.w ((etaleBaseChange π).map (etaleLiftUnit π s))))
    trivial

theorem etaleR1ComplToCompl_fac (s : etaleLifts π W) :
    etaleR1ComplToCompl π s ≫ etaleR1ComplIncl π (etaleLiftObj π s) =
      etaleR1ComplInclG π s ≫ (etaleBaseChange π).map (etaleLiftUnit π s) :=
  MorphismProperty.Over.Hom.ext (by exact etaleR1ComplLiftGen_fac π _ _ _ (etaleR1QMap_unit π s))

/-- On the summand of a lift `s`, the map `π_! G ⟶ π_* G` is extension by zero along the
graph of `s`. -/
theorem etaleR1Lanιs_psi (s : etaleLifts π W) :
    etaleR1Lanιs π G s ≫ (etaleR1Psi π G).app (op W) = (etaleR1PairG π s).ext G := by
  rw [etaleR1Lanιs, etaleR1Lanι_psi]
  ext x
  refine (etaleR1PairG π s).eq_ext G ?_ ?_
  · change G.obj.map (etaleR1GraphG π s).op (G.obj.map
      ((etaleBaseChange π).map (etaleLiftUnit π s)).op
        ((etaleR1GraphPair π (etaleLiftObj π s)).ext G x)) = x
    rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp, etaleR1GraphG_unit,
      EtaleClopenPair.ext_restrict]
  · change G.obj.map (etaleR1ComplInclG π s).op (G.obj.map
      ((etaleBaseChange π).map (etaleLiftUnit π s)).op
        ((etaleR1GraphPair π (etaleLiftObj π s)).ext G x)) = 0
    rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp, ← etaleR1ComplToCompl_fac,
      op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, EtaleClopenPair.ext_restrict_compl,
      map_zero]

end PsiLifts

section Generation

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π]
  (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

/-- Finite formal sums of sections over lift objects map to `(π_! G)(W)`. -/
def etaleR1Phi (W : U.Etale) [DecidableEq (etaleLifts π W)] :
    (Π₀ s : etaleLifts π W, G.obj.obj (op (etaleLiftObj π s))) →+
      (etaleR1Lan π G).obj (op W) :=
  DFinsupp.sumAddHom fun s => (etaleR1Lanιs π G s).hom

theorem etaleR1Phi_single {W : U.Etale} [DecidableEq (etaleLifts π W)] (s : etaleLifts π W)
    (x : G.obj.obj (op (etaleLiftObj π s))) :
    etaleR1Phi π G W (DFinsupp.single s x) = etaleR1Lanιs π G s x :=
  DFinsupp.sumAddHom_single _ _ _

/-- Every section of the presheaf extension by zero is a finite sum over lifts. -/
theorem etaleR1Phi_surjective {W : U.Etale} [DecidableEq (etaleLifts π W)] :
    Function.Surjective (etaleR1Phi π G W) := by
  intro y
  let H := (etaleR1Phi π G W).range
  have hmem : ∀ (V : U'.Etale) (h : W ⟶ (etalePostcompose π).obj V) (x : G.obj.obj (op V)),
      etaleR1Lanι π G V h x ∈ H := by
    intro V h x
    rw [etaleR1Lanι_eq_lanιs, ConcreteCategory.comp_apply]
    exact ⟨DFinsupp.single _ _, etaleR1Phi_single π G _ _⟩
  let Q : ((etalePostcompose π).op.leftKanExtension G.obj).obj (op W) ⟶
      AddCommGrpCat.of (((etaleR1Lan π G).obj (op W)) ⧸ H) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  let e := (etalePostcompose π).op.leftKanExtensionObjIsoColimit G.obj (op W)
  have h1 : e.inv ≫ Q = 0 := by
    apply colimit.hom_ext
    intro f
    rw [comp_zero, ← Category.assoc, Functor.ι_leftKanExtensionObjIsoColimit_inv]
    ext x
    change QuotientAddGroup.mk' H (etaleR1Lanι π G f.left.unop f.hom.unop x) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hmem _ _ x)
  have h2 : Q = 0 := by
    rw [← Category.id_comp Q, ← e.hom_inv_id, Category.assoc, h1, comp_zero]
  have h3 : QuotientAddGroup.mk' H y = 0 := congrArg (fun φ => φ y) h2
  exact (QuotientAddGroup.eq_zero_iff y).mp h3

end Generation

section Restriction

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π]
  (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

/-- Restriction of finite sums over lifts along `g : W₀ ⟶ W`. -/
def etaleR1Restrict {W W₀ : U.Etale} (g : W₀ ⟶ W) [DecidableEq (etaleLifts π W)]
    [DecidableEq (etaleLifts π W₀)] :
    (Π₀ s : etaleLifts π W, G.obj.obj (op (etaleLiftObj π s))) →+
      (Π₀ s : etaleLifts π W₀, G.obj.obj (op (etaleLiftObj π s))) :=
  DFinsupp.sumAddHom fun s =>
    (DFinsupp.singleAddHom (fun s : etaleLifts π W₀ => G.obj.obj (op (etaleLiftObj π s)))
      (etaleR1LiftComp π s g)).comp (G.obj.map (etaleR1LiftCompMap π s g).op).hom

theorem etaleR1Phi_restrict {W W₀ : U.Etale} (g : W₀ ⟶ W) [DecidableEq (etaleLifts π W)]
    [DecidableEq (etaleLifts π W₀)]
    (f : Π₀ s : etaleLifts π W, G.obj.obj (op (etaleLiftObj π s))) :
    (etaleR1Lan π G).map g.op (etaleR1Phi π G W f) =
      etaleR1Phi π G W₀ (etaleR1Restrict π G g f) := by
  have h : ((etaleR1Lan π G).map g.op).hom.comp (etaleR1Phi π G W) =
      (etaleR1Phi π G W₀).comp (etaleR1Restrict π G g) := by
    refine DFinsupp.addHom_ext fun s x => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, etaleR1Phi_single, etaleR1Restrict,
      DFinsupp.sumAddHom_single, AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply,
      etaleR1Phi_single]
    change (etaleR1Lanιs π G s ≫ (etaleR1Lan π G).map g.op) x = _
    rw [etaleR1Lanιs_map]
    rfl
  exact congrArg (fun φ => φ f) h

theorem etaleR1Restrict_ne_zero {W W₀ : U.Etale} (g : W₀ ⟶ W) [DecidableEq (etaleLifts π W)]
    [DecidableEq (etaleLifts π W₀)]
    (f : Π₀ s : etaleLifts π W, G.obj.obj (op (etaleLiftObj π s))) (i : etaleLifts π W₀)
    (hi : etaleR1Restrict π G g f i ≠ 0) : ∃ s, f s ≠ 0 ∧ etaleR1LiftComp π s g = i := by
  classical
  by_contra hne
  simp only [not_exists, not_and] at hne
  apply hi
  rw [etaleR1Restrict, DFinsupp.sumAddHom_apply, DFinsupp.sum_apply, DFinsupp.sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply, DFinsupp.single_eq_of_ne]
  exact fun h => hne s (DFinsupp.mem_support_iff.mp hs) h.symm

end Restriction

section Neighborhoods

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] {W : U.Etale}

/-- The locus where two lifts agree: the preimage of the diagonal. -/
def etaleR1EqLocus (s t : etaleLifts π W) : Set W.left :=
  {a | etaleR1EqMap π s t a ∈ Set.range (pullback.diagonal π)}

theorem etaleR1EqLocus_isOpen (s t : etaleLifts π W) : IsOpen (etaleR1EqLocus π s t) :=
  (pullback.diagonal π).isOpenEmbedding.isOpen_range.preimage (etaleR1EqMap π s t).continuous

omit [Etale π] in
theorem etaleR1EqLocus_isClosed [IsSeparated π] (s t : etaleLifts π W) :
    IsClosed (etaleR1EqLocus π s t) :=
  (pullback.diagonal π).isClosedEmbedding.isClosed_range.preimage (etaleR1EqMap π s t).continuous

/-- A Zariski neighborhood of `w` on which each pair of lifts from `F` either agrees
everywhere or nowhere. -/
def etaleR1Nbhd [IsSeparated π] (F : Finset (etaleLifts π W)) (w : W.left) : W.left.Opens :=
  ⟨⋂ s ∈ F, ⋂ t ∈ F, {a | a ∈ etaleR1EqLocus π s t ↔ w ∈ etaleR1EqLocus π s t}, by
    refine isOpen_biInter_finset fun s _ => isOpen_biInter_finset fun t _ => ?_
    by_cases hw : w ∈ etaleR1EqLocus π s t
    · have e : {a | a ∈ etaleR1EqLocus π s t ↔ w ∈ etaleR1EqLocus π s t} =
          etaleR1EqLocus π s t := by
        ext a
        simp only [Set.mem_ofPred_eq, hw, iff_true]
      rw [e]
      exact etaleR1EqLocus_isOpen π s t
    · have e : {a | a ∈ etaleR1EqLocus π s t ↔ w ∈ etaleR1EqLocus π s t} =
          (etaleR1EqLocus π s t)ᶜ := by
        ext a
        simp only [Set.mem_ofPred_eq, hw, iff_false, Set.mem_compl_iff]
      rw [e]
      exact (etaleR1EqLocus_isClosed π s t).isOpen_compl⟩

theorem etaleR1Nbhd_mem_self [IsSeparated π] (F : Finset (etaleLifts π W)) (w : W.left) :
    w ∈ etaleR1Nbhd π F w :=
  Set.mem_iInter₂.mpr fun _ _ => Set.mem_iInter₂.mpr fun _ _ => Iff.rfl

/-- The neighborhood as an étale `U`-scheme. -/
def etaleR1NbhdObj [IsSeparated π] (F : Finset (etaleLifts π W)) (w : W.left) : U.Etale :=
  MorphismProperty.Over.mk ⊤ ((etaleR1Nbhd π F w).ι ≫ W.hom)
    (MorphismProperty.comp_mem (@Etale : MorphismProperty Scheme.{u}) _ _ (by infer_instance)
      W.prop)

/-- Its inclusion. -/
def etaleR1NbhdMap [IsSeparated π] (F : Finset (etaleLifts π W)) (w : W.left) :
    etaleR1NbhdObj π F w ⟶ W :=
  MorphismProperty.Over.homMk (etaleR1Nbhd π F w).ι rfl trivial

omit [Etale π] in
theorem etaleR1_lift_comp_eq {Y Z : Scheme.{u}} (g : Z ⟶ Y) (s t : Y ⟶ U')
    (h : s ≫ π = t ≫ π) :
    (pullback.lift (g ≫ s) (g ≫ t) (by simp [h]) : Z ⟶ pullback π π) =
      g ≫ pullback.lift s t h := by
  apply pullback.hom_ext <;> simp

omit [Etale π] in
theorem etaleR1EqMap_comp {W₀ : U.Etale} (g : W₀ ⟶ W) (s t : etaleLifts π W) :
    etaleR1EqMap π (etaleR1LiftComp π s g) (etaleR1LiftComp π t g) =
      g.left ≫ etaleR1EqMap π s t :=
  etaleR1_lift_comp_eq π g.left s.1 t.1 (by rw [s.2, t.2])

omit [Etale π] in
theorem etaleR1EqMap_comp_apply {W₀ : U.Etale} (g : W₀ ⟶ W) (s t : etaleLifts π W)
    (a : W₀.left) :
    etaleR1EqMap π (etaleR1LiftComp π s g) (etaleR1LiftComp π t g) a =
      etaleR1EqMap π s t (g.left a) := by
  rw [etaleR1EqMap_comp, Scheme.Hom.comp_apply]

theorem etaleR1NbhdMap_mem [IsSeparated π] (F : Finset (etaleLifts π W)) (w : W.left)
    (a : (etaleR1NbhdObj π F w).left) : (etaleR1NbhdMap π F w).left a ∈ etaleR1Nbhd π F w :=
  a.2

theorem etaleR1Nbhd_eq_of_mem [IsSeparated π] (F : Finset (etaleLifts π W)) (w : W.left)
    {s t : etaleLifts π W} (hs : s ∈ F) (ht : t ∈ F) (hw : w ∈ etaleR1EqLocus π s t) :
    etaleR1LiftComp π s (etaleR1NbhdMap π F w) = etaleR1LiftComp π t (etaleR1NbhdMap π F w) := by
  apply etaleR1_lift_eq_of_range
  intro a
  rw [etaleR1EqMap_comp_apply]
  have ha := etaleR1NbhdMap_mem π F w a
  have ha' : (etaleR1NbhdMap π F w).left a ∈
      {a | a ∈ etaleR1EqLocus π s t ↔ w ∈ etaleR1EqLocus π s t} :=
    Set.mem_iInter₂.mp (Set.mem_iInter₂.mp ha s hs) t ht
  exact ha'.mpr hw

theorem etaleR1Nbhd_disjoint [IsSeparated π] (F : Finset (etaleLifts π W)) (w : W.left)
    {s t : etaleLifts π W} (hs : s ∈ F) (ht : t ∈ F)
    (hne : etaleR1LiftComp π s (etaleR1NbhdMap π F w) ≠
      etaleR1LiftComp π t (etaleR1NbhdMap π F w)) (a : (etaleR1NbhdObj π F w).left) :
    etaleR1EqMap π (etaleR1LiftComp π t (etaleR1NbhdMap π F w))
      (etaleR1LiftComp π s (etaleR1NbhdMap π F w)) a ∉ Set.range (pullback.diagonal π) := by
  have hw : w ∉ etaleR1EqLocus π t s := fun hw =>
    hne (etaleR1Nbhd_eq_of_mem π F w ht hs hw).symm
  rw [etaleR1EqMap_comp_apply]
  have ha := etaleR1NbhdMap_mem π F w a
  have ha' : (etaleR1NbhdMap π F w).left a ∈
      {a | a ∈ etaleR1EqLocus π t s ↔ w ∈ etaleR1EqLocus π t s} :=
    Set.mem_iInter₂.mp (Set.mem_iInter₂.mp ha t ht) s hs
  exact fun h => hw (ha'.mp h)

theorem etaleR1Nbhd_covers [IsSeparated π] (F : Finset (etaleLifts π W)) :
    Sieve.ofArrows _ (fun w => etaleR1NbhdMap π F w) ∈ U.smallEtaleTopology W := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr ⟨w, ?_⟩
  exact ⟨⟨w, etaleR1Nbhd_mem_self π F w⟩, rfl⟩

end Neighborhoods

section Injectivity

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]
  (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

/-- On finite sums over lifts, `π_! G ⟶ π_* G` is the sum of the extensions by zero. -/
theorem etaleR1Psi_phi {W : U.Etale} [DecidableEq (etaleLifts π W)]
    (f : Π₀ s : etaleLifts π W, G.obj.obj (op (etaleLiftObj π s))) :
    (etaleR1Psi π G).app (op W) (etaleR1Phi π G W f) =
      DFinsupp.sumAddHom (fun s => ((etaleR1PairG π s).ext G).hom) f := by
  have h : ((etaleR1Psi π G).app (op W)).hom.comp (etaleR1Phi π G W) =
      DFinsupp.sumAddHom (fun s => ((etaleR1PairG π s).ext G).hom) := by
    refine DFinsupp.addHom_ext fun s x => ?_
    rw [AddMonoidHom.comp_apply, etaleR1Phi_single]
    refine Eq.trans ?_
      (DFinsupp.sumAddHom_single (fun s => ((etaleR1PairG π s).ext G).hom) s x).symm
    rw [← etaleR1Lanιs_psi π G s]
    rfl
  exact congrArg (fun φ => φ f) h

/-- Graphs of distinct lifts in the support are disjoint, so a vanishing sum of extensions by
zero has all terms zero. -/
theorem etaleR1_eq_zero_of_disjoint {W : U.Etale} [DecidableEq (etaleLifts π W)]
    (f : Π₀ s : etaleLifts π W, G.obj.obj (op (etaleLiftObj π s)))
    (hdisj : ∀ s t, f s ≠ 0 → f t ≠ 0 → s ≠ t →
      ∀ a, etaleR1EqMap π t s a ∉ Set.range (pullback.diagonal π))
    (h : DFinsupp.sumAddHom (fun s => ((etaleR1PairG π s).ext G).hom) f = 0) : f = 0 := by
  classical
  ext s
  by_contra hs
  apply hs
  have key := congrArg (G.obj.map (etaleR1GraphG π s).op).hom h
  rw [map_zero, ← AddMonoidHom.comp_apply, DFinsupp.comp_sumAddHom,
    DFinsupp.sumAddHom_apply, DFinsupp.sum, Finset.sum_eq_single_of_mem s
      (DFinsupp.mem_support_iff.mpr hs)] at key
  · rw [AddMonoidHom.comp_apply] at key
    have e := (etaleR1PairG π s).ext_restrict G (f s)
    exact e.symm.trans key
  · intro t ht hts
    rw [AddMonoidHom.comp_apply]
    have hft : f t ≠ 0 := DFinsupp.mem_support_iff.mp ht
    change G.obj.map (etaleR1GraphG π s).op ((etaleR1PairG π t).ext G (f t)) = 0
    rw [← etaleR1GraphToCompl_fac π s t (hdisj s t hs hft (Ne.symm hts)), op_comp,
      G.obj.map_comp, ConcreteCategory.comp_apply, EtaleClopenPair.ext_restrict_compl, map_zero]

/-- The presheaf map `π_! G ⟶ π_* G` is locally injective for every separated étale `π`. -/
theorem etaleR1Psi_isLocallyInjective :
    Presheaf.IsLocallyInjective U.smallEtaleTopology (etaleR1Psi π G) where
  equalizerSieve_mem {X} x y hxy := by
    classical
    obtain ⟨f, hf⟩ := etaleR1Phi_surjective π G (W := X.unop) (x - y)
    refine U.smallEtaleTopology.superset_covering ?_ (etaleR1Nbhd_covers π f.support)
    rintro Z _ ⟨T, a, b, ⟨w⟩, rfl⟩
    apply (Presheaf.equalizerSieve x y).downward_closed
    let g := etaleR1NbhdMap π f.support w
    have hsum : DFinsupp.sumAddHom (fun s => ((etaleR1PairG π s).ext G).hom)
        (etaleR1Restrict π G g f) = 0 := by
      rw [← etaleR1Psi_phi, ← etaleR1Phi_restrict, hf]
      have hn := congrArg (fun φ => φ (x - y)) ((etaleR1Psi π G).naturality g.op)
      simp only [ConcreteCategory.comp_apply] at hn
      change (etaleR1Psi π G).app (op (etaleR1NbhdObj π f.support w))
        ((etaleR1Lan π G).map g.op (x - y)) = 0
      rw [hn, map_sub, map_sub, hxy, sub_self]
    have hdisj : ∀ i j, etaleR1Restrict π G g f i ≠ 0 → etaleR1Restrict π G g f j ≠ 0 →
        i ≠ j → ∀ a, etaleR1EqMap π j i a ∉ Set.range (pullback.diagonal π) := by
      intro i j hi hj hij a
      obtain ⟨s, hs, rfl⟩ := etaleR1Restrict_ne_zero π G g f i hi
      obtain ⟨t, ht, rfl⟩ := etaleR1Restrict_ne_zero π G g f j hj
      exact etaleR1Nbhd_disjoint π f.support w (DFinsupp.mem_support_iff.mpr hs)
        (DFinsupp.mem_support_iff.mpr ht) hij a
    have hzero := etaleR1_eq_zero_of_disjoint π G _ hdisj hsum
    change (etaleR1Lan π G).map g.op x = (etaleR1Lan π G).map g.op y
    rw [← sub_eq_zero, ← map_sub, ← hf, etaleR1Phi_restrict, hzero, map_zero]

end Injectivity

section Surjectivity

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]

/-- A splitting of `π` over an étale `U`-scheme `W`: finitely many lifts `W ⟶ U'` whose graphs
cover `W ×_U U'` and are pairwise disjoint. -/
structure EtaleR1Splitting (W : U.Etale) (n : ℕ) where
  /-- The lifts. -/
  lift : Fin n → etaleLifts π W
  /-- The graphs cover `W ×_U U'`. -/
  cover : ∀ b : ((etaleBaseChange π).obj W).left,
    ∃ m, b ∈ Set.range (etaleR1GraphLeft π (lift m))
  /-- Distinct graphs are disjoint. -/
  disjoint : ∀ m l, m ≠ l → ∀ a,
    etaleR1EqMap π (lift l) (lift m) a ∉ Set.range (pullback.diagonal π)

variable (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

/-- Over a scheme where `π` splits, every section of `π_* G` comes from `π_! G`. -/
theorem etaleR1Psi_surjective_of_splitting {W : U.Etale} {n : ℕ} (σ : EtaleR1Splitting π W n)
    (y : G.obj.obj (op ((etaleBaseChange π).obj W))) :
    ∃ x, (etaleR1Psi π G).app (op W) x = y := by
  let f : ∀ m, etaleLiftObj π (σ.lift m) ⟶ (etaleBaseChange π).obj W :=
    fun m => etaleR1GraphG π (σ.lift m)
  let x : ∀ m, G.obj.obj (op (etaleLiftObj π (σ.lift m))) := fun m => G.obj.map (f m).op y
  have hcov : ⋃ m, Set.range (f m).left = Set.univ :=
    Set.eq_univ_of_forall fun b => Set.mem_iUnion.mpr (σ.cover b)
  have hS := (Presieve.isSheafFor_arrows_iff _ _).mp (etaleSheaf_isSheafFor_ofArrows G f hcov)
  have hcompat : Presieve.Arrows.Compatible (G.obj ⋙ forget AddCommGrpCat.{u}) f x := by
    intro i j Z gi gj hg
    change G.obj.map gi.op (G.obj.map (f i).op y) = G.obj.map gj.op (G.obj.map (f j).op y)
    rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp, hg, op_comp, G.obj.map_comp,
      ConcreteCategory.comp_apply]
  obtain ⟨t, -, ht⟩ := hS x hcompat
  have hz : ∀ l, G.obj.map (f l).op (∑ m, (etaleR1PairG π (σ.lift m)).ext G (x m)) = x l := by
    intro l
    rw [map_sum, Finset.sum_eq_single l]
    · exact (etaleR1PairG π (σ.lift l)).ext_restrict G (x l)
    · intro m _ hml
      change G.obj.map (etaleR1GraphG π (σ.lift l)).op ((etaleR1PairG π (σ.lift m)).ext G (x m)) = 0
      rw [← etaleR1GraphToCompl_fac π (σ.lift l) (σ.lift m) (σ.disjoint l m (Ne.symm hml)),
        op_comp, G.obj.map_comp, ConcreteCategory.comp_apply,
        EtaleClopenPair.ext_restrict_compl, map_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  refine ⟨∑ m, etaleR1Lanιs π G (σ.lift m) (x m), ?_⟩
  rw [map_sum]
  have h1 : ∀ m, (etaleR1Psi π G).app (op W) (etaleR1Lanιs π G (σ.lift m) (x m)) =
      (etaleR1PairG π (σ.lift m)).ext G (x m) := fun m => by
    rw [← ConcreteCategory.comp_apply, etaleR1Lanιs_psi]
    rfl
  rw [Finset.sum_congr rfl fun m _ => h1 m]
  exact (ht _ hz).trans (ht y fun _ => rfl).symm

omit [IsSeparated π] in
omit [Etale π] in
theorem etaleR1_pullbackMap_comp {W W₀ : Scheme.{u}} (a : W ⟶ U) (a₀ : W₀ ⟶ U) (g : W₀ ⟶ W)
    (hg : g ≫ a = a₀) (s : W ⟶ U') (hs : s ≫ π = a) :
    pullback.map a₀ π π π (g ≫ s) (𝟙 U') (𝟙 U) (by simp [hs, hg]) (by simp) =
      pullback.map a₀ π a π g (𝟙 U') (𝟙 U) (by simp [hg]) (by simp) ≫
        pullback.map a π π π s (𝟙 U') (𝟙 U) (by simp [hs]) (by simp) := by
  apply pullback.hom_ext <;> simp

omit [IsSeparated π] in
omit [Etale π] in
theorem etaleR1QMap_comp_apply {W W₀ : U.Etale} (s : etaleLifts π W) (g : W₀ ⟶ W)
    (b : ((etaleBaseChange π).obj W₀).left) :
    etaleR1QMap π (etaleR1LiftComp π s g) b =
      etaleR1QMap π s (((etaleBaseChange π).map g).left b) := by
  have h : etaleR1QMap π (etaleR1LiftComp π s g) =
      ((etaleBaseChange π).map g).left ≫ etaleR1QMap π s :=
    etaleR1_pullbackMap_comp π W.hom W₀.hom g.left (MorphismProperty.Over.w g) s.1 s.2
  rw [h]
  rfl

/-- A splitting restricts along any map of étale `U`-schemes. -/
def EtaleR1Splitting.comp {W W₀ : U.Etale} {n : ℕ} (σ : EtaleR1Splitting π W n) (g : W₀ ⟶ W) :
    EtaleR1Splitting π W₀ n where
  lift m := etaleR1LiftComp π (σ.lift m) g
  cover b := by
    obtain ⟨m, hm⟩ := σ.cover (((etaleBaseChange π).map g).left b)
    refine ⟨m, ?_⟩
    rw [etaleR1GraphLeft_range] at hm ⊢
    change etaleR1QMap π (etaleR1LiftComp π (σ.lift m) g) b ∈ Set.range (pullback.diagonal π)
    rw [etaleR1QMap_comp_apply]
    exact hm
  disjoint m l hml a := by
    rw [etaleR1EqMap_comp_apply]
    exact σ.disjoint m l hml _

/-- The fiber product `W ×_U V` as an étale `U`-scheme. -/
def etaleR1PullbackObj (W V : U.Etale) : U.Etale :=
  MorphismProperty.Over.mk ⊤ (pullback.fst W.hom V.hom ≫ W.hom)
    (MorphismProperty.comp_mem (@Etale : MorphismProperty Scheme.{u}) _ _
      (MorphismProperty.pullback_fst (P := @Etale) _ _ V.prop) W.prop)

/-- The first projection. -/
def etaleR1PullbackFst (W V : U.Etale) : etaleR1PullbackObj W V ⟶ W :=
  MorphismProperty.Over.homMk (pullback.fst W.hom V.hom) rfl trivial

/-- The second projection. -/
def etaleR1PullbackSnd (W V : U.Etale) : etaleR1PullbackObj W V ⟶ V :=
  MorphismProperty.Over.homMk (pullback.snd W.hom V.hom) pullback.condition.symm trivial

/-- If `π` splits over an étale surjection `V ⟶ U`, then `π_! G ⟶ π_* G` is locally
surjective. -/
theorem etaleR1Psi_isLocallySurjective_of_splitting {V : U.Etale}
    (hV : Function.Surjective V.hom) {n : ℕ} (σ : EtaleR1Splitting π V n) :
    Presheaf.IsLocallySurjective U.smallEtaleTopology (etaleR1Psi π G) where
  imageSieve_mem {W} y := by
    have hcov : Sieve.ofArrows _ (fun _ : Unit => etaleR1PullbackFst W V) ∈
        U.smallEtaleTopology W := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      refine Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr ⟨(), ?_⟩
      change w ∈ Set.range (pullback.fst W.hom V.hom)
      rw [Scheme.Pullback.range_fst, Set.range_eq_univ.mpr hV]
      trivial
    refine U.smallEtaleTopology.superset_covering ?_ hcov
    rintro Z _ ⟨T, a, b, ⟨⟩, rfl⟩
    apply (Presheaf.imageSieve _ y).downward_closed
    exact etaleR1Psi_surjective_of_splitting π G (σ.comp π (etaleR1PullbackSnd W V)) _

end Surjectivity

section Sheafify

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]
  (G : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u})

theorem etaleR1_toSheafify_comp :
    toSheafify U.smallEtaleTopology (etaleR1Lan π G) ≫ ((etaleR1ShriekToStar π).app G).hom =
      etaleR1Psi π G := by
  have h := congrArg (fun φ => (sheafToPresheaf _ _).map φ) (etaleR1ShriekToStar_homEquiv π G)
  have h2 := Adjunction.restrictFullyFaithful_homEquiv_apply
    (((etalePostcompose π).op.lanAdjunction AddCommGrpCat.{u}).comp
      (sheafificationAdjunction U.smallEtaleTopology AddCommGrpCat.{u}))
    (L := etaleExtensionByZero π) (R := etaleOrdinaryRestriction π AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
    ((etaleR1ShriekToStar π).app G)
  have h3 := (congrArg (fun φ => (sheafToPresheaf _ _).map φ) h2).symm.trans h
  have h4 := ((fullyFaithfulSheafToPresheaf U'.smallEtaleTopology AddCommGrpCat.{u}).map_preimage
    _).symm.trans h3
  have h0 : (((etalePostcompose π).op.lanAdjunction AddCommGrpCat.{u}).homEquiv _ _)
      (etaleR1Psi π G) = (etaleR1UnitApp π G).hom :=
    Equiv.apply_symm_apply _ _
  apply (((etalePostcompose π).op.lanAdjunction AddCommGrpCat.{u}).homEquiv _ _).injective
  refine Eq.trans ?_ (h4.trans h0.symm)
  rw [Adjunction.homEquiv_unit]
  simp [Adjunction.comp_unit_app]
  ext X x
  rfl

omit [Etale π] [IsSeparated π] in
theorem etaleR1_sheaf_isLocallyInjective_of_fac {P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}}
    (θ : (presheafToSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj P ⟶ F) (ψ : P ⟶ F.obj)
    (fac : toSheafify U.smallEtaleTopology P ≫ θ.hom = ψ)
    (hψ : Presheaf.IsLocallyInjective U.smallEtaleTopology ψ) : Sheaf.IsLocallyInjective θ :=
  Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
    U.smallEtaleTopology ψ fac

omit [Etale π] [IsSeparated π] in
theorem etaleR1_sheaf_isLocallySurjective_of_fac {P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}}
    (θ : (presheafToSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj P ⟶ F) (ψ : P ⟶ F.obj)
    (fac : toSheafify U.smallEtaleTopology P ≫ θ.hom = ψ)
    (hψ : Presheaf.IsLocallySurjective U.smallEtaleTopology ψ) : Sheaf.IsLocallySurjective θ :=
  Presheaf.isLocallySurjective_of_isLocallySurjective_fac U.smallEtaleTopology fac

/-- The comparison `π_! G ⟶ π_* G` is locally injective. -/
theorem etaleR1ShriekToStar_app_isLocallyInjective :
    Sheaf.IsLocallyInjective ((etaleR1ShriekToStar π).app G) :=
  etaleR1_sheaf_isLocallyInjective_of_fac _ _ (etaleR1_toSheafify_comp π G)
    (etaleR1Psi_isLocallyInjective π G)

/-- **The comparison `π_! ⟶ π_*` is a monomorphism** for every separated étale `π`. -/
theorem etaleR1ShriekToStar_app_mono : Mono ((etaleR1ShriekToStar π).app G) := by
  have h := etaleR1ShriekToStar_app_isLocallyInjective π G
  exact Sheaf.mono_of_isLocallyInjective _

theorem etaleR1ShriekToStar_mono : Mono (etaleR1ShriekToStar π) := by
  have h := fun G => etaleR1ShriekToStar_app_mono π G
  exact NatTrans.mono_of_mono_app _

/-- The comparison is an isomorphism at `G` as soon as `π_! G ⟶ π_* G` is locally surjective
before sheafification. -/
theorem etaleR1ShriekToStar_app_isIso_of_isLocallySurjective
    (h : Presheaf.IsLocallySurjective U.smallEtaleTopology (etaleR1Psi π G)) :
    IsIso ((etaleR1ShriekToStar π).app G) := by
  have h₁ := etaleR1ShriekToStar_app_isLocallyInjective π G
  have h₂ : Sheaf.IsLocallySurjective ((etaleR1ShriekToStar π).app G) :=
    etaleR1_sheaf_isLocallySurjective_of_fac _ _ (etaleR1_toSheafify_comp π G) h
  exact (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨h₁, h₂⟩

/-- If `π` splits over an étale surjection `V ⟶ U`, the comparison `π_! ⟶ π_*` is an
isomorphism. -/
theorem etaleR1ShriekToStar_isIso_of_splitting {V : U.Etale}
    (hV : Function.Surjective V.hom) {n : ℕ} (σ : EtaleR1Splitting π V n) :
    IsIso (etaleR1ShriekToStar π) := by
  have h : ∀ G, IsIso ((etaleR1ShriekToStar π).app G) := fun G =>
    etaleR1ShriekToStar_app_isIso_of_isLocallySurjective π G
      (etaleR1Psi_isLocallySurjective_of_splitting π G hV σ)
  exact NatIso.isIso_of_isIso_app _

end Sheafify

section Adjoint

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]

/-- When the comparison `π_! ⟶ π_*` is invertible, the direct image is left adjoint to
ordinary restriction. -/
def etaleR1DirectImageAdjunction (h : IsIso (etaleR1ShriekToStar π)) :
    etaleDirectImage π AddCommGrpCat.{u} ⊣ etaleOrdinaryRestriction π AddCommGrpCat.{u} :=
  (etaleExtensionByZeroAdjunction π).ofNatIsoLeft (@asIso _ _ _ _ (etaleR1ShriekToStar π) h)

/-- Its unit is extension by zero along graphs. -/
theorem etaleR1DirectImageAdjunction_unit (h : IsIso (etaleR1ShriekToStar π)) :
    (etaleR1DirectImageAdjunction π h).unit = etaleR1Unit π := by
  refine NatTrans.ext (funext fun G => ?_)
  change (etaleExtensionByZeroAdjunction π).unit.app G ≫
    (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map ((etaleR1ShriekToStar π).app G) =
      etaleR1UnitApp π G
  exact ((etaleExtensionByZeroAdjunction π).homEquiv_unit _ _ _).symm.trans
    (etaleR1ShriekToStar_homEquiv π G)

/-- The trace `π_* π^{-1} F ⟶ F`: the counit of `π_* ⊣ π^{-1}`. -/
def etaleR1Trace (h : IsIso (etaleR1ShriekToStar π)) :
    etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙ etaleDirectImage π AddCommGrpCat.{u} ⟶
      𝟭 (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :=
  (etaleR1DirectImageAdjunction π h).counit

/-- Precomposed with the comparison, the trace is the counit of `π_! ⊣ π^{-1}`. -/
theorem etaleR1Trace_comp (h : IsIso (etaleR1ShriekToStar π)) :
    Functor.whiskerLeft (etaleOrdinaryRestriction π AddCommGrpCat.{u}) (etaleR1ShriekToStar π) ≫
      etaleR1Trace π h = (etaleExtensionByZeroAdjunction π).counit := by
  refine NatTrans.ext (funext fun F => ?_)
  exact Iso.hom_inv_id_app_assoc (@asIso _ _ _ _ (etaleR1ShriekToStar π) h) _ _

/-- The trace `π_* π^* F ⟶ F` for the inverse image `π^*`. -/
def etaleR1TraceStar (h : IsIso (etaleR1ShriekToStar π)) :
    etaleInverseImage π ⋙ etaleDirectImage π AddCommGrpCat.{u} ⟶
      𝟭 (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :=
  Functor.whiskerRight (etaleK16RestrictionIso π).inv (etaleDirectImage π AddCommGrpCat.{u}) ≫
    etaleR1Trace π h

/-- Precomposed with the comparison, it is the trace `π_! π^* F ⟶ F` of the K16 ladder. -/
theorem etaleR1TraceStar_comp (h : IsIso (etaleR1ShriekToStar π)) :
    Functor.whiskerLeft (etaleInverseImage π) (etaleR1ShriekToStar π) ≫ etaleR1TraceStar π h =
      etaleK16Trace π := by
  refine NatTrans.ext (funext fun F => ?_)
  have hn := (etaleR1ShriekToStar π).naturality ((etaleK16RestrictionIso π).inv.app F)
  have ht := congrArg (fun φ => NatTrans.app φ F) (etaleR1Trace_comp π h)
  change (etaleR1ShriekToStar π).app _ ≫
      ((etaleDirectImage π AddCommGrpCat.{u}).map ((etaleK16RestrictionIso π).inv.app F) ≫
        (etaleR1Trace π h).app F) =
    (etaleExtensionByZero π).map ((etaleK16RestrictionIso π).inv.app F) ≫
      (etaleExtensionByZeroAdjunction π).counit.app F
  rw [← Category.assoc, ← hn, Category.assoc]
  congr 1

end Adjoint

section SplitAlgebra

open TensorProduct

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  {m : ℕ} (e : T ⊗[R] S ≃ₐ[T] (Fin m → T))

/-- The `i`-th projection `T ⊗[R] S ⟶ T` of a splitting. -/
def etaleR1SplitProj (i : Fin m) : T ⊗[R] S →+* T :=
  (Pi.evalRingHom (fun _ : Fin m => T) i).comp e.toRingHom

/-- The `i`-th section `S ⟶ T` of a splitting. -/
def etaleR1SplitHom (i : Fin m) : S →+* T :=
  (etaleR1SplitProj e i).comp Algebra.TensorProduct.includeRight.toRingHom

theorem etaleR1SplitProj_includeLeft (i : Fin m) :
    (etaleR1SplitProj e i).comp Algebra.TensorProduct.includeLeftRingHom = RingHom.id T := by
  ext t
  have h : t ⊗ₜ[R] (1 : S) = algebraMap T (T ⊗[R] S) t := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  simp only [etaleR1SplitProj, RingHom.comp_apply, Pi.evalRingHom_apply, RingHom.id_apply]
  change e (t ⊗ₜ[R] (1 : S)) i = t
  rw [h, e.commutes]
  rfl

theorem etaleR1SplitHom_comp (i : Fin m) :
    (etaleR1SplitHom e i).comp (algebraMap R S) = algebraMap R T := by
  ext r
  have h : (algebraMap R T r) ⊗ₜ[R] (1 : S) = algebraMap T (T ⊗[R] S) (algebraMap R T r) := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  simp [etaleR1SplitHom, etaleR1SplitProj]
  rw [h, e.commutes]
  rfl

example [Algebra.Etale R S] : Etale (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

theorem etaleR1SplitHom_spec (i : Fin m) :
    Spec.map (CommRingCat.ofHom (etaleR1SplitHom e i)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, etaleR1SplitHom_comp]

theorem etaleR1_split_graph_eq (i : Fin m) :
    (pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (etaleR1SplitHom e i)))
        (by rw [Category.id_comp, etaleR1SplitHom_spec]) :
        Spec (.of T) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R T)))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))) =
      Spec.map (CommRingCat.ofHom (etaleR1SplitProj e i)) ≫ (pullbackSpecIso R T S).inv := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, etaleR1SplitProj_includeLeft, CommRingCat.ofHom_id, Spec.map_id]
  · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl

theorem etaleR1_split_graph_apply (i : Fin m) (a : Spec (.of T)) :
    (pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (etaleR1SplitHom e i)))
        (by rw [Category.id_comp, etaleR1SplitHom_spec]) :
        Spec (.of T) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R T)))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))) a =
      (pullbackSpecIso R T S).inv (PrimeSpectrum.comap (etaleR1SplitProj e i) a) := by
  rw [etaleR1_split_graph_eq, Scheme.Hom.comp_apply]
  rfl

theorem etaleR1_comap_symm_splitProj (k : Fin m) (c : PrimeSpectrum T) :
    PrimeSpectrum.comap e.symm.toRingHom (PrimeSpectrum.comap (etaleR1SplitProj e k) c) =
      PrimeSpectrum.sigmaToPi (fun _ : Fin m => T) ⟨k, c⟩ := by
  rw [← PrimeSpectrum.comap_comp_apply, etaleR1SplitProj, RingHom.comp_assoc]
  have : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun x => by simp
  rw [this, RingHom.comp_id]
  rfl

theorem etaleR1_comap_splitProj_of_sigma (k : Fin m) (c : PrimeSpectrum T)
    (p : PrimeSpectrum (T ⊗[R] S))
    (hq : PrimeSpectrum.sigmaToPi (fun _ : Fin m => T) ⟨k, c⟩ =
      PrimeSpectrum.comap e.symm.toRingHom p) :
    PrimeSpectrum.comap (etaleR1SplitProj e k) c = p := by
  rw [etaleR1SplitProj, PrimeSpectrum.comap_comp_apply]
  change PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.sigmaToPi _ ⟨k, c⟩) = p
  rw [hq, ← PrimeSpectrum.comap_comp_apply]
  have : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext fun x => by simp
  rw [this, PrimeSpectrum.comap_id]

theorem etaleR1_split_cover (b : (pullback (Spec.map (CommRingCat.ofHom (algebraMap R T)))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) : Scheme.{u})) :
    ∃ i a, (pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (etaleR1SplitHom e i)))
        (by rw [Category.id_comp, etaleR1SplitHom_spec]) :
        Spec (.of T) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R T)))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))) a = b := by
  let p : PrimeSpectrum (T ⊗[R] S) := (pullbackSpecIso R T S).hom b
  obtain ⟨⟨i, a⟩, hq⟩ := (PrimeSpectrum.sigmaToPi_bijective (fun _ : Fin m => T)).surjective
    (PrimeSpectrum.comap e.symm.toRingHom p)
  refine ⟨i, a, (etaleR1_split_graph_apply e i a).trans ?_⟩
  rw [etaleR1_comap_splitProj_of_sigma e i a p hq]
  change ((pullbackSpecIso R T S).hom ≫ (pullbackSpecIso R T S).inv) b = b
  rw [Iso.hom_inv_id]
  rfl

theorem etaleR1_split_disjoint {i j : Fin m} (a a' : Spec (.of T))
    (h : (pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (etaleR1SplitHom e i)))
        (by rw [Category.id_comp, etaleR1SplitHom_spec]) :
        Spec (.of T) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R T)))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))) a =
      (pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (etaleR1SplitHom e j)))
        (by rw [Category.id_comp, etaleR1SplitHom_spec]) :
        Spec (.of T) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R T)))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))) a') : i = j := by
  rw [etaleR1_split_graph_apply, etaleR1_split_graph_apply] at h
  have key : ∀ (k : Fin m) (c : PrimeSpectrum T), PrimeSpectrum.comap e.symm.toRingHom
      ((pullbackSpecIso R T S).hom ((pullbackSpecIso R T S).inv
        (PrimeSpectrum.comap (etaleR1SplitProj e k) c))) =
        PrimeSpectrum.sigmaToPi (fun _ : Fin m => T) ⟨k, c⟩ := by
    intro k c
    change PrimeSpectrum.comap e.symm.toRingHom
      (((pullbackSpecIso R T S).inv ≫ (pullbackSpecIso R T S).hom)
        (PrimeSpectrum.comap (etaleR1SplitProj e k) c)) = _
    rw [Iso.inv_hom_id]
    exact etaleR1_comap_symm_splitProj e k c
  have h1 := congrArg
    (fun b => PrimeSpectrum.comap e.symm.toRingHom ((pullbackSpecIso R T S).hom b)) h
  have h2 : PrimeSpectrum.sigmaToPi (fun _ : Fin m => T) ⟨i, a⟩ =
      PrimeSpectrum.sigmaToPi (fun _ : Fin m => T) ⟨j, a'⟩ :=
    (key i a).symm.trans (h1.trans (key j a'))
  exact congrArg Sigma.fst (PrimeSpectrum.sigmaToPi_injective _ h2)

end SplitAlgebra

section Affine

open TensorProduct

/-- `Spec` of an étale algebra is étale (local instance). -/
local instance etaleR1SpecMapEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]

/-- The étale `Spec R`-scheme `Spec T`. -/
def etaleR1SpecObj (T : Type u) [CommRing T] [Algebra R T] [Algebra.Etale R T] :
    (Spec (CommRingCat.of R)).Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap R T))) etaleR1SpecMapEtale

/-- A splitting `T ⊗[R] S ≅ T^m` gives a splitting of `Spec S ⟶ Spec R` over `Spec T`. -/
def etaleR1SplittingOfEquiv {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T] {m : ℕ}
    (e : T ⊗[R] S ≃ₐ[T] (Fin m → T)) :
    EtaleR1Splitting (Spec.map (CommRingCat.ofHom (algebraMap R S))) (etaleR1SpecObj T) m where
  lift i := ⟨Spec.map (CommRingCat.ofHom (etaleR1SplitHom e i)), etaleR1SplitHom_spec e i⟩
  cover b := by
    obtain ⟨i, a, h⟩ := etaleR1_split_cover e b
    exact ⟨i, a, h⟩
  disjoint i j hij a ha := by
    obtain ⟨a', ha'⟩ := etaleR1_graph_mem_of_eqMap _ _ _ a ha
    exact hij (etaleR1_split_disjoint e a a' ha'.symm)

/-- **For a finite étale `π : Spec S ⟶ Spec R` of constant rank, the comparison `π_! ⟶ π_*`
is an isomorphism.** -/
theorem etaleR1ShriekToStar_isIso_of_finite [Module.Finite R S] {n : ℕ}
    (hn : Module.rankAtStalk (R := R) S = n) :
    IsIso (etaleR1ShriekToStar (Spec.map (CommRingCat.ofHom (algebraMap R S)))) := by
  obtain ⟨T, hT₁, hT₂, hT₃, hT₄, hT₅, hT₆⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hn
  obtain ⟨m, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun T (T ⊗[R] S)
  have hV : Function.Surjective (etaleR1SpecObj (R := R) T).hom :=
    PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := T)
  exact etaleR1ShriekToStar_isIso_of_splitting _ hV (etaleR1SplittingOfEquiv e)

/-- **For a finite étale `π : Spec S ⟶ Spec R` of constant rank, `π_*` is left adjoint to
`π^{-1}`.** -/
def etaleR1DirectImageAdjunctionOfFinite [Module.Finite R S] {n : ℕ}
    (hn : Module.rankAtStalk (R := R) S = n) :
    etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u} ⊣
      etaleOrdinaryRestriction (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u} :=
  etaleR1DirectImageAdjunction _ (etaleR1ShriekToStar_isIso_of_finite hn)

/-- The trace `π_* π^{-1} F ⟶ F` of a finite étale `π : Spec S ⟶ Spec R` of constant rank. -/
def etaleR1TraceOfFinite [Module.Finite R S] {n : ℕ} (hn : Module.rankAtStalk (R := R) S = n) :
    etaleOrdinaryRestriction (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u} ⋙
        etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u} ⟶
      𝟭 (Sheaf (Spec (CommRingCat.of R)).smallEtaleTopology AddCommGrpCat.{u}) :=
  etaleR1Trace _ (etaleR1ShriekToStar_isIso_of_finite hn)

end Affine

end ZInQ.Manuscript.RC.KatoSupport

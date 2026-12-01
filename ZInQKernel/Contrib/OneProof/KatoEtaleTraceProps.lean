import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisCover

/-! # Properties of the trace of a separated étale map

For a separated étale `π` whose comparison `π_! ⟶ π_*` is invertible, the trace
`etaleR1Trace π h : π_* π^{-1} ⟶ 𝟭` is the counit of `π_* ⊣ π^{-1}`, whose unit is extension
by zero along graphs. All three results below are proved by the same method: two maps out of
`π_* (-)` agree when their adjoints agree, and the adjoints are compared on sections, where
extension by zero is characterized by its restrictions to the graph and to its complement.

Main results.

* `etaleTrTrace_split`: on a cover `p` with finitely many étale sections `σ i` whose images are
  disjoint and cover, the trace precomposed with the inverse of the splitting
  `p_* p^{-1} H ≅ ⨁ᵢ (σ i)^{-1} p^{-1} H` is the sum of the identifications
  `(σ i)^{-1} p^{-1} H ≅ (σ i ≫ p)^{-1} H = H` (uninverted form `etaleTrTrace_split_comp`).
* `etaleTrTrace_baseChange`: for a cartesian square `ρ' ≫ π = πV ≫ ρ` with `ρ`, `ρ'` étale,
  the base change of the trace of `π` along `ρ` is the trace of `πV`.
* `etaleTrTrace_comp`: the trace of `ρ ≫ π` is the trace of `ρ` followed by the trace of `π`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Étale maps are stable under composition (local instance). -/
local instance etaleTrIsStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) where
  comp_mem f g hf hg := by
    let _ : Etale f := hf
    let _ : Etale g := hg
    exact Etale.etale_comp f g

/-- Étale schemes have pullbacks along any map (local instance). -/
local instance etaleTrHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

/-- Étale maps are stable under base change along any map (local instance). -/
local instance etaleTrIsStableUnderBaseChangeAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

/-- `(f ≫ g)_♯ W ⟶ g_♯ f_♯ W`, the identity on the underlying scheme. -/
def etaleTrCompHom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Etale g]
    (W : X.Etale) :
    (etalePostcompose (f ≫ g)).obj W ⟶ (etalePostcompose g).obj ((etalePostcompose f).obj W) :=
  MorphismProperty.Over.homMk (𝟙 W.left) (by
    change 𝟙 _ ≫ (W.hom ≫ f) ≫ g = W.hom ≫ f ≫ g
    rw [Category.id_comp, Category.assoc]) trivial

/-- `g_♯ f_♯ W ⟶ (f ≫ g)_♯ W`, the identity on the underlying scheme. -/
def etaleTrCompInv {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Etale g]
    (W : X.Etale) :
    (etalePostcompose g).obj ((etalePostcompose f).obj W) ⟶ (etalePostcompose (f ≫ g)).obj W :=
  MorphismProperty.Over.homMk (𝟙 W.left) (by
    change 𝟙 _ ≫ W.hom ≫ f ≫ g = (W.hom ≫ f) ≫ g
    rw [Category.id_comp, Category.assoc]) trivial

/-- `W ⟶ f_♯ W` for an étale endomorphism `f = 𝟙`. -/
def etaleTrIdHom {X : Scheme.{u}} (f : X ⟶ X) [Etale f] (hf : f = 𝟙 X) (W : X.Etale) :
    W ⟶ (etalePostcompose f).obj W :=
  MorphismProperty.Over.homMk (𝟙 W.left) (by
    change 𝟙 _ ≫ W.hom ≫ f = W.hom
    rw [hf, Category.id_comp]
    exact Category.comp_id _) trivial

/-- Postcomposition along `f ≫ g` is postcomposition along `f`, then along `g`. -/
def etaleTrPostcomposeComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Etale g] :
    etalePostcompose (f ≫ g) ≅ etalePostcompose f ⋙ etalePostcompose g :=
  MorphismProperty.Over.mapComp (P := (@Etale : MorphismProperty Scheme.{u})) (Q := ⊤)
    ‹Etale f› ‹Etale g›

/-- Restriction along `f ≫ g` is restriction along `g`, then along `f`:
`f^{-1} g^{-1} G ≅ (f ≫ g)^{-1} G`. -/
def etaleTrRestrictionCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Etale g]
    (G : EtaleAb Z) :
    (etaleOrdinaryRestriction f AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction g AddCommGrpCat.{u}).obj G) ≅
      (etaleOrdinaryRestriction (f ≫ g) AddCommGrpCat.{u}).obj G :=
  (Functor.sheafPushforwardContinuousComp' (etaleTrPostcomposeComp f g).symm
    AddCommGrpCat.{u} X.smallEtaleTopology Y.smallEtaleTopology Z.smallEtaleTopology).app G

theorem etaleTrRestrictionCompIso_hom_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Etale f] [Etale g] (G : EtaleAb Z) (W : X.Etale) (x) :
    (etaleTrRestrictionCompIso f g G).hom.hom.app (op W) x =
      G.obj.map (etaleTrCompHom f g W).op x := rfl

theorem etaleTrRestrictionCompIso_inv_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Etale f] [Etale g] (G : EtaleAb Z) (W : X.Etale) (x) :
    (etaleTrRestrictionCompIso f g G).inv.hom.app (op W) x =
      G.obj.map (etaleTrCompInv f g W).op x := rfl

/-- Postcomposition along an étale endomorphism equal to the identity is the identity. -/
def etaleTrPostcomposeId {X : Scheme.{u}} (f : X ⟶ X) [Etale f] (hf : f = 𝟙 X) :
    etalePostcompose f ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun W => MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ W.hom = W.hom ≫ f
      rw [hf, Category.id_comp]
      exact (Category.comp_id _).symm))
    (fun g => MorphismProperty.Over.Hom.ext (by
      change g.left ≫ 𝟙 _ = 𝟙 _ ≫ g.left
      rw [Category.id_comp, Category.comp_id]))

/-- Restriction along an étale endomorphism equal to the identity is the identity functor. -/
def etaleTrRestrictionId {X : Scheme.{u}} (f : X ⟶ X) [Etale f] (hf : f = 𝟙 X) :
    etaleOrdinaryRestriction f AddCommGrpCat.{u} ≅ 𝟭 (EtaleAb X) :=
  Functor.sheafPushforwardContinuousId' (etaleTrPostcomposeId f hf) AddCommGrpCat.{u} _

theorem etaleTrRestrictionId_hom_apply {X : Scheme.{u}} (f : X ⟶ X) [Etale f] (hf : f = 𝟙 X)
    (G : EtaleAb X) (W : X.Etale) (x) :
    ((etaleTrRestrictionId f hf).hom.app G).hom.app (op W) x =
      G.obj.map (etaleTrIdHom f hf W).op x := rfl

/-- Postcomposition along equal étale maps. -/
def etaleTrPostcomposeEq {X Y : Scheme.{u}} (f g : X ⟶ Y) [Etale f] [Etale g] (hfg : f = g) :
    etalePostcompose f ≅ etalePostcompose g :=
  NatIso.ofComponents (fun W => MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ W.hom ≫ g = W.hom ≫ f
      rw [hfg]
      exact Category.id_comp _))
    (fun k => MorphismProperty.Over.Hom.ext (by
      change k.left ≫ 𝟙 _ = 𝟙 _ ≫ k.left
      rw [Category.id_comp, Category.comp_id]))

/-- Restriction along equal étale maps. -/
def etaleTrRestrictionEq {X Y : Scheme.{u}} (f g : X ⟶ Y) [Etale f] [Etale g] (hfg : f = g) :
    etaleOrdinaryRestriction f AddCommGrpCat.{u} ≅ etaleOrdinaryRestriction g AddCommGrpCat.{u} :=
  Functor.sheafPushforwardContinuousIso (etaleTrPostcomposeEq f g hfg) AddCommGrpCat.{u} _ _

theorem etaleTrRestrictionEq_hom_apply {X Y : Scheme.{u}} (f g : X ⟶ Y) [Etale f] [Etale g]
    (hfg : f = g) (G : EtaleAb Y) (W : X.Etale) (x) :
    ((etaleTrRestrictionEq f g hfg).hom.app G).hom.app (op W) x =
      G.obj.map ((etaleTrPostcomposeEq f g hfg).inv.app W).op x := rfl

theorem etaleTr_map_map {X : Scheme.{u}} (G : EtaleAb X) {A B C : X.Etale} (a : A ⟶ B)
    (b : B ⟶ C) (y : G.obj.obj (op C)) :
    G.obj.map a.op (G.obj.map b.op y) = G.obj.map (a ≫ b).op y := by
  rw [op_comp, G.obj.map_comp, ConcreteCategory.comp_apply]

theorem etaleTr_sum_apply {X : Scheme.{u}} {P Q : EtaleAb X} {κ : Type} (s : Finset κ)
    (f : κ → (P ⟶ Q)) (W : X.Etaleᵒᵖ) (x : P.obj.obj W) :
    (∑ i ∈ s, f i).hom.app W x = ∑ i ∈ s, (f i).hom.app W x := by
  let e : (P ⟶ Q) →+ Q.obj.obj W :=
    { toFun := fun g => g.hom.app W x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum e f s

theorem etaleTr_ext_of_cover {X : Scheme.{u}} (G : EtaleAb X) {B : X.Etale} {κ : Type}
    {Z : κ → X.Etale} (f : ∀ i, Z i ⟶ B) (hf : ⋃ i, Set.range (f i).left = Set.univ)
    {s t : G.obj.obj (op B)} (h : ∀ i, G.obj.map (f i).op s = G.obj.map (f i).op t) : s = t := by
  have hS := (Presieve.isSheafFor_arrows_iff _ _).mp (etaleSheaf_isSheafFor_ofArrows G f hf)
  obtain ⟨_, _, hu⟩ := hS (fun i => G.obj.map (f i).op t) (by
    intro i j Y gi gj hg
    change G.obj.map gi.op (G.obj.map (f i).op t) = G.obj.map gj.op (G.obj.map (f j).op t)
    rw [etaleTr_map_map, etaleTr_map_map, hg])
  exact (hu s h).trans (hu t (fun _ => rfl)).symm

/-- Finite biproducts of abelian étale sheaves. -/
local instance etaleTrHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

section Split

variable {V' V : Scheme.{u}} (p : V' ⟶ V) [Etale p] [IsSeparated p] {ι : Type} [Finite ι]
  (σ : ι → (V ⟶ V')) [etaleTrSectionEtale : ∀ i, Etale (σ i)] (hσ : ∀ i, σ i ≫ p = 𝟙 V)

/-- `(σ i)^{-1} p^{-1} H ≅ H`. -/
def etaleTrSectionIso (i : ι) (H : EtaleAb V) :
    (etaleOrdinaryRestriction (σ i) AddCommGrpCat.{u}).obj
      ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H) ≅ H :=
  etaleTrRestrictionCompIso (σ i) p H ≪≫ (etaleTrRestrictionId _ (hσ i)).app H

variable (W : V'.Etale)

/-- The piece of `W` lying over the image of `σ i`. -/
def etaleTrPiece (i : ι) : V'.Etale :=
  MorphismProperty.Over.mk ⊤ (pullback.fst W.hom (σ i) ≫ W.hom)
    (MorphismProperty.comp_mem (@Etale : MorphismProperty Scheme.{u}) _ _ (by infer_instance)
      W.prop)

/-- Its inclusion into `W`. -/
def etaleTrPieceMap (i : ι) : etaleTrPiece σ W i ⟶ W :=
  MorphismProperty.Over.homMk (pullback.fst W.hom (σ i)) rfl trivial

omit [Finite ι] in
theorem etaleTrPiece_cover (hcov : ∀ x : V', ∃ i y, σ i y = x) :
    ⋃ i, Set.range (etaleTrPieceMap σ W i).left = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  obtain ⟨i, v, hv⟩ := hcov (W.hom w)
  obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback W.hom (σ i)) w v hv.symm
  exact Set.mem_iUnion.mpr ⟨i, q, hq⟩

/-- The arrow `(𝟙, σ j ∘ p) : W ⟶ W ×_V V'` over `V`. -/
def etaleTrSectionHom (j : ι) :
    (etalePostcompose p).obj W ⟶ (etalePostcompose p).obj (etaleR1Fiber p W) :=
  MorphismProperty.Over.homMk (etaleR1Lift p (σ j) (hσ j) (W.hom ≫ p)) (by
    change etaleR1Lift p (σ j) (hσ j) (W.hom ≫ p) ≫ pullback.snd (W.hom ≫ p) p ≫ p = W.hom ≫ p
    rw [← Category.assoc, etaleR1Lift_snd, Category.assoc, hσ, Category.comp_id]) trivial

omit [Finite ι] [IsSeparated p] in
theorem etaleTrSectionHom_eq (j : ι) :
    etaleTrIdHom (σ j ≫ p) (hσ j) _ ≫ etaleTrCompHom (σ j) p _ ≫
      (etalePostcompose p).map (etaleR1SectionArrow p (σ j) (hσ j) ((etalePostcompose p).obj W)) =
      etaleTrSectionHom p σ hσ W j :=
  MorphismProperty.Over.Hom.ext ((Category.id_comp _).trans (Category.id_comp _))

omit [Finite ι] [IsSeparated p] in
theorem etaleTrSectionTerm (j : ι) (H : EtaleAb V) (y) :
    ((etaleR1SectionRestriction p (σ j) (hσ j)).app
        ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H) ≫
          (etaleTrSectionIso p σ hσ j H).hom).hom.app (op ((etalePostcompose p).obj W)) y =
      H.obj.map (etaleTrSectionHom p σ hσ W j).op y :=
  (congrArg (H.obj.map (etaleTrIdHom (σ j ≫ p) (hσ j) _).op) (etaleTr_map_map H _ _ y)).trans
    ((etaleTr_map_map H _ _ _).trans
      (congrArg (fun m => H.obj.map (Quiver.Hom.op m) y) (etaleTrSectionHom_eq p σ hσ W j)))

omit [Finite ι] [IsSeparated p] in
theorem etaleTrPiece_same (i : ι) :
    (etalePostcompose p).map (etaleTrPieceMap σ W i) ≫ etaleTrSectionHom p σ hσ W i =
      (etalePostcompose p).map (etaleTrPieceMap σ W i ≫ etaleR1Graph p W) := by
  apply MorphismProperty.Over.Hom.ext
  change pullback.fst W.hom (σ i) ≫ etaleR1Lift p (σ i) (hσ i) (W.hom ≫ p) =
    pullback.fst W.hom (σ i) ≫ pullback.lift (𝟙 W.left) W.hom (Category.id_comp _)
  apply pullback.hom_ext
  · simp [etaleR1Lift]
  · simp [etaleR1Lift, pullback.condition, pullback.condition_assoc, reassoc_of% (hσ i)]

omit [Finite ι] in
theorem etaleTrPiece_other (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j) (i j : ι)
    (hji : j ≠ i) :
    ∃ m : (etalePostcompose p).obj (etaleTrPiece σ W i) ⟶
        (etalePostcompose p).obj (etaleR1Compl p W),
      (etalePostcompose p).map (etaleTrPieceMap σ W i) ≫ etaleTrSectionHom p σ hσ W j =
        m ≫ (etalePostcompose p).map (etaleR1ComplIncl p W) := by
  let a := (etalePostcompose p).map (etaleTrPieceMap σ W i) ≫ etaleTrSectionHom p σ hσ W j
  let aL : pullback W.hom (σ i) ⟶ pullback (W.hom ≫ p) p :=
    pullback.fst W.hom (σ i) ≫ etaleR1Lift p (σ j) (hσ j) (W.hom ≫ p)
  have hA : aL ≫ etaleR1DiagMap p W ≫ pullback.fst p p = pullback.snd W.hom (σ i) ≫ σ i := by
    simp [aL, etaleR1DiagMap, etaleR1Lift, pullback.condition]
  have hB : aL ≫ etaleR1DiagMap p W ≫ pullback.snd p p = pullback.snd W.hom (σ i) ≫ σ j := by
    simp [aL, etaleR1DiagMap, etaleR1Lift, pullback.condition_assoc, reassoc_of% (hσ i)]
  have hpt : ∀ y, etaleR1DiagMap p W (aL y) ∉ Set.range (pullback.diagonal p) := by
    rintro y ⟨z, hz⟩
    have h1 := congrArg (pullback.fst p p) hz
    have h2 := congrArg (pullback.snd p p) hz
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      pullback.diagonal_fst, hA, Scheme.Hom.comp_apply] at h1
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      pullback.diagonal_snd, hB, Scheme.Hom.comp_apply] at h2
    exact hji (hdisj j i _ _ (h2.symm.trans h1))
  refine ⟨MorphismProperty.Over.homMk (etaleR1ComplLiftTo p (etaleR1DiagMap p W) aL hpt)
    ?_ trivial, ?_⟩
  · change etaleR1ComplLiftTo p (etaleR1DiagMap p W) aL hpt ≫
      ((etaleR1ComplOpens p W).ι ≫ pullback.snd (W.hom ≫ p) p) ≫ p =
        (pullback.fst W.hom (σ i) ≫ W.hom) ≫ p
    rw [← Category.assoc, ← Category.assoc, etaleR1ComplLiftTo_fac, Category.assoc]
    exact MorphismProperty.Over.w a
  · exact MorphismProperty.Over.Hom.ext (etaleR1ComplLiftTo_fac p _ aL hpt).symm

/-- Extension by zero along the graph, for `p^{-1} H`, written on sections of `H`. -/
def etaleTrExt (H : EtaleAb V) (x : H.obj.obj (op ((etalePostcompose p).obj W))) :
    H.obj.obj (op ((etalePostcompose p).obj (etaleR1Fiber p W))) :=
  (etaleR1GraphPair p W).ext ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H) x

theorem etaleTrExt_restrict (H : EtaleAb V) (x : H.obj.obj (op ((etalePostcompose p).obj W))) :
    H.obj.map ((etalePostcompose p).map (etaleR1Graph p W)).op (etaleTrExt p W H x) = x :=
  (etaleR1GraphPair p W).ext_restrict ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H) x

theorem etaleTrExt_restrict_compl (H : EtaleAb V)
    (x : H.obj.obj (op ((etalePostcompose p).obj W))) :
    H.obj.map ((etalePostcompose p).map (etaleR1ComplIncl p W)).op (etaleTrExt p W H x) = 0 :=
  (etaleR1GraphPair p W).ext_restrict_compl ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H) x

omit [Finite ι] in
/-- The key identity on sections: the sum over the sections of the restrictions of the
extension by zero of `x` is `x`. -/
theorem etaleTrSplit_sum [Fintype ι] (hcov : ∀ x : V', ∃ i y, σ i y = x)
    (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j) (H : EtaleAb V)
    (x : H.obj.obj (op ((etalePostcompose p).obj W))) :
    ∑ j, H.obj.map (etaleTrSectionHom p σ hσ W j).op (etaleTrExt p W H x) = x := by
  apply etaleTr_ext_of_cover ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H)
    (etaleTrPieceMap σ W) (etaleTrPiece_cover σ W hcov)
  intro i
  change H.obj.map ((etalePostcompose p).map (etaleTrPieceMap σ W i)).op
      (∑ j, H.obj.map (etaleTrSectionHom p σ hσ W j).op (etaleTrExt p W H x)) =
        H.obj.map ((etalePostcompose p).map (etaleTrPieceMap σ W i)).op x
  rw [map_sum, Finset.sum_eq_single i]
  · rw [etaleTr_map_map, etaleTrPiece_same, Functor.map_comp, ← etaleTr_map_map,
      etaleTrExt_restrict]
  · intro j _ hji
    obtain ⟨m, hm⟩ := etaleTrPiece_other p σ hσ W hdisj i j hji
    rw [etaleTr_map_map, hm, ← etaleTr_map_map, etaleTrExt_restrict_compl, map_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **The trace on a split cover is the sum over the sections**: precomposed with the
inverse of the splitting `p_* p^{-1} H ≅ ⨁ᵢ (σ i)^{-1} p^{-1} H`, the trace is the sum of the
identifications `(σ i)^{-1} p^{-1} H ≅ (σ i ≫ p)^{-1} H = H`. Uninverted form. -/
theorem etaleTrTrace_split_comp (h : IsIso (etaleR1ShriekToStar p))
    (hcov : ∀ x : V', ∃ i y, σ i y = x) (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j)
    (H : EtaleAb V) :
    (etaleR1Trace p h).app H = etaleR1Comparison p σ hσ _ ≫
      biproduct.desc (fun i => (etaleTrSectionIso p σ hσ i H).hom) := by
  let etaleTrFintype : Fintype ι := Fintype.ofFinite ι
  rw [etaleR1Comparison, biproduct.lift_desc]
  apply ((etaleR1DirectImageAdjunction p h).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  unfold etaleR1Trace
  rw [(etaleR1DirectImageAdjunction p h).right_triangle_components H,
    etaleR1DirectImageAdjunction_unit]
  symm
  ext W x
  exact (etaleTr_sum_apply Finset.univ (fun j => (etaleR1SectionRestriction p (σ j) (hσ j)).app
        ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H) ≫
          (etaleTrSectionIso p σ hσ j H).hom) (op ((etalePostcompose p).obj W.unop))
      (etaleTrExt p W.unop H x)).trans
    ((Finset.sum_congr rfl (fun j _ => etaleTrSectionTerm p σ hσ W.unop j H _)).trans
      (etaleTrSplit_sum p σ hσ W.unop hcov hdisj H x))

/-- **The trace on a split cover is the sum over the sections** (T2). -/
theorem etaleTrTrace_split (h : IsIso (etaleR1ShriekToStar p))
    (hcov : ∀ x : V', ∃ i y, σ i y = x) (hdisj : ∀ i j (a b : V), σ i a = σ j b → i = j)
    (H : EtaleAb V) :
    @inv _ _ _ _ (etaleR1Comparison p σ hσ ((etaleOrdinaryRestriction p AddCommGrpCat.{u}).obj H))
        (etaleR1Comparison_isIso p σ hσ hcov hdisj _) ≫
        (etaleR1Trace p h).app H =
      biproduct.desc (fun i => (etaleTrSectionIso p σ hσ i H).hom) := by
  rw [IsIso.inv_comp_eq]
  exact etaleTrTrace_split_comp p σ hσ h hcov hdisj H

end Split

section Graph

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]

omit [IsSeparated π] in
/-- A point outside the graph lies over the complement of the diagonal. -/
theorem etaleTr_diag_notMem (Z : U'.Etale) (q : (etaleR1Fiber π Z).left)
    (hq : q ∉ Set.range (etaleR1Graph π Z).left) :
    etaleR1DiagMap π Z q ∉ Set.range (pullback.diagonal π) := by
  rintro ⟨y, hy⟩
  obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback (etaleR1Graph_isPullback π Z) y q hy
  exact hq ⟨w, hw⟩

/-- A map to `Z ×_U U'` avoiding the graph factors through the complement of the graph. -/
theorem etaleTr_factor_compl (Z : U'.Etale) {A : U'.Etale} (a : A ⟶ etaleR1Fiber π Z)
    (ha : ∀ t, a.left t ∉ Set.range (etaleR1Graph π Z).left) :
    ∃ m : A ⟶ etaleR1Compl π Z, a = m ≫ etaleR1ComplIncl π Z := by
  have hpt : ∀ t, etaleR1DiagMap π Z (a.left t) ∉ Set.range (pullback.diagonal π) :=
    fun t => etaleTr_diag_notMem π Z _ (ha t)
  refine ⟨MorphismProperty.Over.homMk (etaleR1ComplLiftTo π (etaleR1DiagMap π Z) a.left hpt)
    ?_ trivial, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ (etaleR1Fiber π Z).hom)
        (etaleR1ComplLiftTo_fac π _ a.left hpt)).trans (MorphismProperty.Over.w a))
  · exact MorphismProperty.Over.Hom.ext (etaleR1ComplLiftTo_fac π _ a.left hpt).symm

/-- The trace sends the extension by zero of a section along the graph back to the section. -/
theorem etaleTrTrace_ext (h : IsIso (etaleR1ShriekToStar π)) (F : EtaleAb U) (Z : U'.Etale)
    (x : F.obj.obj (op ((etalePostcompose π).obj Z))) :
    ((etaleR1Trace π h).app F).hom.app (op ((etalePostcompose π).obj Z))
      ((etaleR1GraphPair π Z).ext ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) x) =
      x := by
  have e := congrArg (fun φ => φ.hom.app (op Z) x)
    ((etaleR1DirectImageAdjunction π h).right_triangle_components F)
  rw [etaleR1DirectImageAdjunction_unit] at e
  exact e

/-- Extension by zero along the graph, for `π^{-1} F`, written on sections of `F`. -/
def etaleTrExtF (F : EtaleAb U) (W : U'.Etale) (x : F.obj.obj (op ((etalePostcompose π).obj W))) :
    F.obj.obj (op ((etalePostcompose π).obj (etaleR1Fiber π W))) :=
  (etaleR1GraphPair π W).ext ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) x

theorem etaleTrExtF_restrict (F : EtaleAb U) (W : U'.Etale)
    (x : F.obj.obj (op ((etalePostcompose π).obj W))) :
    F.obj.map ((etalePostcompose π).map (etaleR1Graph π W)).op (etaleTrExtF π F W x) = x :=
  (etaleR1GraphPair π W).ext_restrict ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) x

theorem etaleTrExtF_restrict_compl (F : EtaleAb U) (W : U'.Etale)
    (x : F.obj.obj (op ((etalePostcompose π).obj W))) :
    F.obj.map ((etalePostcompose π).map (etaleR1ComplIncl π W)).op (etaleTrExtF π F W x) = 0 :=
  (etaleR1GraphPair π W).ext_restrict_compl
    ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) x

theorem etaleTrExtF_unique (F : EtaleAb U) (W : U'.Etale)
    {x : F.obj.obj (op ((etalePostcompose π).obj W))}
    {t : F.obj.obj (op ((etalePostcompose π).obj (etaleR1Fiber π W)))}
    (h₁ : F.obj.map ((etalePostcompose π).map (etaleR1Graph π W)).op t = x)
    (h₂ : F.obj.map ((etalePostcompose π).map (etaleR1ComplIncl π W)).op t = 0) :
    t = etaleTrExtF π F W x :=
  (etaleR1GraphPair π W).eq_ext ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) h₁ h₂

end Graph

theorem etaleTr_inj_of_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X)
    {a b : X} (hab : f a = f b) : a = b := by
  have e := congrArg g hab
  simpa [← Scheme.Hom.comp_apply, h] using e

section BaseChange

variable {U' U V V' : Scheme.{u}} (π : U' ⟶ U) (ρ : V ⟶ U) (ρ' : V' ⟶ U') (πV : V' ⟶ V)
  [Etale π] [Etale ρ] [Etale ρ'] [Etale πV] (hpb : IsPullback ρ' πV π ρ)

/-- `ρ_♯ πV_♯ W ≅ π_♯ ρ'_♯ W`, the identity on the underlying scheme. -/
def etaleTrSquareIso (W : V'.Etale) :
    (etalePostcompose ρ).obj ((etalePostcompose πV).obj W) ≅
      (etalePostcompose π).obj ((etalePostcompose ρ').obj W) :=
  MorphismProperty.Over.isoMk (Iso.refl W.left) (by
    change 𝟙 _ ≫ (W.hom ≫ ρ') ≫ π = (W.hom ≫ πV) ≫ ρ
    rw [Category.id_comp, Category.assoc, hpb.w, Category.assoc])

/-- The comparison `ρ'_♯ (W ×_V V') ≅ (ρ'_♯ W) ×_U U'` of étale `U'`-schemes. -/
def etaleTrPhi (W : V'.Etale) :
    (etalePostcompose ρ').obj (etaleR1Fiber πV W) ≅ etaleR1Fiber π ((etalePostcompose ρ').obj W) :=
  etaleR1PullbackIso π ρ ρ' πV hpb ((etalePostcompose πV).obj W) ≪≫
    (etaleBaseChange π).mapIso (etaleTrSquareIso π ρ ρ' πV hpb W)

theorem etaleTrPhi_graph (W : V'.Etale) :
    (etalePostcompose ρ').map (etaleR1Graph πV W) ≫ (etaleTrPhi π ρ ρ' πV hpb W).hom =
      etaleR1Graph π ((etalePostcompose ρ').obj W) := by
  apply MorphismProperty.Over.Hom.ext
  change pullback.lift (𝟙 W.left) W.hom (Category.id_comp _) ≫
      (etaleR1_isPullback_paste π ρ ρ' πV hpb (W.hom ≫ πV)).isoPullback.hom ≫
        pullback.lift (pullback.fst _ _ ≫ 𝟙 W.left) (pullback.snd _ _) _ =
    pullback.lift (𝟙 W.left) (W.hom ≫ ρ') (Category.id_comp _)
  apply pullback.hom_ext <;> simp

theorem etaleTrPhi_compl [IsSeparated πV] (W : V'.Etale) (c : (etaleR1Compl πV W).left) :
    (etaleTrPhi π ρ ρ' πV hpb W).hom.left ((etaleR1ComplIncl πV W).left c) ∉
      Set.range (etaleR1Graph π ((etalePostcompose ρ').obj W)).left := by
  rintro ⟨w, hw⟩
  have hl : (etaleR1Graph πV W).left ≫ (etaleTrPhi π ρ ρ' πV hpb W).hom.left =
      (etaleR1Graph π ((etalePostcompose ρ').obj W)).left :=
    congrArg (fun k => k.left) (etaleTrPhi_graph π ρ ρ' πV hpb W)
  have hinv : (etaleTrPhi π ρ ρ' πV hpb W).hom.left ≫ (etaleTrPhi π ρ ρ' πV hpb W).inv.left =
      𝟙 _ :=
    congrArg (fun k => k.left) (etaleTrPhi π ρ ρ' πV hpb W).hom_inv_id
  refine (etaleR1GraphPair πV W).disjoint w c ?_
  exact etaleTr_inj_of_comp_id _ _ hinv
    ((Scheme.Hom.comp_apply _ _ w).symm.trans ((congrArg (fun k => k w) hl).trans hw))

/-- Extension by zero along the graph of `πV` is the base change of extension by zero along
the graph of `π`. -/
theorem etaleTrPhi_ext [IsSeparated π] [IsSeparated πV] (G : EtaleAb U') (W : V'.Etale)
    (x : G.obj.obj (op ((etalePostcompose ρ').obj W))) :
    G.obj.map (etaleTrPhi π ρ ρ' πV hpb W).hom.op
        ((etaleR1GraphPair π ((etalePostcompose ρ').obj W)).ext G x) =
      (etaleR1GraphPair πV W).ext ((etaleOrdinaryRestriction ρ' AddCommGrpCat.{u}).obj G) x := by
  refine (etaleR1GraphPair πV W).eq_ext ((etaleOrdinaryRestriction ρ' AddCommGrpCat.{u}).obj G)
    (x := x) ?_ ?_
  · change G.obj.map ((etalePostcompose ρ').map (etaleR1Graph πV W)).op
        (G.obj.map (etaleTrPhi π ρ ρ' πV hpb W).hom.op
          ((etaleR1GraphPair π ((etalePostcompose ρ').obj W)).ext G x)) = x
    rw [etaleTr_map_map, etaleTrPhi_graph]
    exact (etaleR1GraphPair π _).ext_restrict G x
  · change G.obj.map ((etalePostcompose ρ').map (etaleR1ComplIncl πV W)).op
        (G.obj.map (etaleTrPhi π ρ ρ' πV hpb W).hom.op
          ((etaleR1GraphPair π ((etalePostcompose ρ').obj W)).ext G x)) = 0
    rw [etaleTr_map_map]
    obtain ⟨m, hm⟩ := etaleTr_factor_compl π ((etalePostcompose ρ').obj W)
      ((etalePostcompose ρ').map (etaleR1ComplIncl πV W) ≫ (etaleTrPhi π ρ ρ' πV hpb W).hom)
      (fun t => etaleTrPhi_compl π ρ ρ' πV hpb W t)
    rw [hm, ← etaleTr_map_map, (etaleR1GraphPair π _).ext_restrict_compl G x, map_zero]

/-- `ρ'^{-1} π^{-1} F ≅ πV^{-1} ρ^{-1} F`, from `ρ' ≫ π = πV ≫ ρ`. -/
def etaleTrSquareRestrictionIso (F : EtaleAb U) :
    (etaleOrdinaryRestriction ρ' AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≅
      (etaleOrdinaryRestriction πV AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj F) :=
  etaleTrRestrictionCompIso ρ' π F ≪≫ (etaleTrRestrictionEq _ _ hpb.w).app F ≪≫
    (etaleTrRestrictionCompIso πV ρ F).symm

theorem etaleTrSquareRestrictionIso_hom_apply (F : EtaleAb U) (W : V'.Etale)
    (x : F.obj.obj (op ((etalePostcompose π).obj ((etalePostcompose ρ').obj W)))) :
    (etaleTrSquareRestrictionIso π ρ ρ' πV hpb F).hom.hom.app (op W) x =
      F.obj.map (etaleTrSquareIso π ρ ρ' πV hpb W).hom.op x :=
  (congrArg (F.obj.map (etaleTrCompInv πV ρ W).op) (etaleTr_map_map F
      ((etaleTrPostcomposeEq _ _ hpb.w).inv.app W) (etaleTrCompHom ρ' π W) x)).trans
    ((etaleTr_map_map F _ _ x).trans (congrArg (fun m => F.obj.map (Quiver.Hom.op m) x)
      (MorphismProperty.Over.Hom.ext ((Category.id_comp _).trans (Category.id_comp _)))))

omit [Etale π] [Etale πV] in
theorem etaleTrBC_inv_apply (G : EtaleAb U') (W : V.Etale) (y) :
    ((etaleR1DirectImageBaseChange π ρ ρ' πV hpb).inv.app G).hom.app (op W) y =
      G.obj.map (etaleR1PullbackIso π ρ ρ' πV hpb W).inv.op (G.obj.map (𝟙 _).op y) := rfl

theorem etaleTrBC_key [IsSeparated π] [IsSeparated πV] (h : IsIso (etaleR1ShriekToStar π))
    (F : EtaleAb U) (W : V'.Etale)
    (x : F.obj.obj (op ((etalePostcompose π).obj ((etalePostcompose ρ').obj W)))) :
    ((etaleR1Trace π h).app F).hom.app (op ((etalePostcompose ρ).obj ((etalePostcompose πV).obj W)))
      (((etaleR1DirectImageBaseChange π ρ ρ' πV hpb).inv.app
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app
          (op ((etalePostcompose πV).obj W))
        ((etaleR1GraphPair πV W).ext ((etaleOrdinaryRestriction ρ' AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) x)) =
      F.obj.map (etaleTrSquareIso π ρ ρ' πV hpb W).hom.op x := by
  let G := (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F
  let Z := (etalePostcompose ρ').obj W
  let c := (etaleTrSquareIso π ρ ρ' πV hpb W).hom
  have h1 : ((etaleR1DirectImageBaseChange π ρ ρ' πV hpb).inv.app G).hom.app
        (op ((etalePostcompose πV).obj W))
        ((etaleR1GraphPair πV W).ext ((etaleOrdinaryRestriction ρ' AddCommGrpCat.{u}).obj G) x) =
      G.obj.map ((etaleBaseChange π).map c).op ((etaleR1GraphPair π Z).ext G x) := by
    let pI := etaleR1PullbackIso π ρ ρ' πV hpb ((etalePostcompose πV).obj W)
    have hmor : pI.inv ≫ 𝟙 ((etalePostcompose ρ').obj (etaleR1Fiber πV W)) ≫
        (etaleTrPhi π ρ ρ' πV hpb W).hom = (etaleBaseChange π).map c := by
      simp [pI, etaleTrPhi, c]
    exact (etaleTrBC_inv_apply π ρ ρ' πV hpb G _ _).trans <|
      (congrArg (fun y => G.obj.map pI.inv.op
          (G.obj.map (𝟙 ((etalePostcompose ρ').obj (etaleR1Fiber πV W))).op y))
        (etaleTrPhi_ext π ρ ρ' πV hpb G W x).symm).trans <|
      (congrArg (G.obj.map pI.inv.op) (etaleTr_map_map G _ _ _)).trans <|
      (etaleTr_map_map G _ _ _).trans
        (congrArg (fun m => G.obj.map (Quiver.Hom.op m) ((etaleR1GraphPair π Z).ext G x)) hmor)
  have hn := congrArg (fun k => k ((etaleR1GraphPair π Z).ext G x))
    (((etaleR1Trace π h).app F).hom.naturality c.op)
  exact (congrArg (((etaleR1Trace π h).app F).hom.app
      (op ((etalePostcompose ρ).obj ((etalePostcompose πV).obj W)))) h1).trans
    (hn.trans (congrArg (F.obj.map c.op) (etaleTrTrace_ext π h F Z x)))

/-- **Base change of the trace** (T1): for a cartesian square `ρ' ≫ π = πV ≫ ρ` with `ρ, ρ'`
étale and `π, πV` separated étale with invertible comparison maps, the base change of the
trace of `π` along `ρ` is the trace of `πV`. -/
theorem etaleTrTrace_baseChange [IsSeparated π] [IsSeparated πV]
    (h : IsIso (etaleR1ShriekToStar π)) (hV : IsIso (etaleR1ShriekToStar πV)) (F : EtaleAb U) :
    (etaleR1DirectImageBaseChange π ρ ρ' πV hpb).hom.app
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
      (etaleDirectImage πV AddCommGrpCat.{u}).map
        (etaleTrSquareRestrictionIso π ρ ρ' πV hpb F).hom ≫
      (etaleR1Trace πV hV).app ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj F) =
    (etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map ((etaleR1Trace π h).app F) := by
  suffices hs : (etaleDirectImage πV AddCommGrpCat.{u}).map
        (etaleTrSquareRestrictionIso π ρ ρ' πV hpb F).hom ≫
      (etaleR1Trace πV hV).app ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj F) =
      (etaleR1DirectImageBaseChange π ρ ρ' πV hpb).inv.app
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
      (etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map ((etaleR1Trace π h).app F) by
    rw [hs, Iso.hom_inv_id_app_assoc]
  apply ((etaleR1DirectImageAdjunction πV hV).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  unfold etaleR1Trace
  rw [(etaleR1DirectImageAdjunction πV hV).right_triangle_components, Category.comp_id,
    etaleR1DirectImageAdjunction_unit]
  ext W x
  exact (etaleTrSquareRestrictionIso_hom_apply π ρ ρ' πV hpb F W.unop x).trans
    (etaleTrBC_key π ρ ρ' πV hpb h F W.unop x).symm

end BaseChange

section Comp

variable {U'' U' U : Scheme.{u}} (ρ : U'' ⟶ U') (π : U' ⟶ U) [Etale ρ] [Etale π]

/-- `(ρ ≫ π)_* (ρ ≫ π)^{-1} F ≅ π_* ρ_* ρ^{-1} π^{-1} F`. -/
def etaleTrCompDirectImageIso (F : EtaleAb U) :
    (etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj F) ≅
      (etaleDirectImage π AddCommGrpCat.{u}).obj ((etaleDirectImage ρ AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) :=
  (etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapIso (etaleTrRestrictionCompIso ρ π F).symm ≪≫
    ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).app _).symm

theorem etaleTrCompDirectImageIso_hom_apply (F : EtaleAb U) (B : U.Etale) (y) :
    (etaleTrCompDirectImageIso ρ π F).hom.hom.app (op B) y =
      F.obj.map ((etalePostcompose π).map ((etalePostcompose ρ).map
        ((etaleBaseChangeComp ρ π).inv.app B))).op
        (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj B)).op y) := rfl

theorem etaleTrCompInv_natural {Y Y' : U''.Etale} (k : Y ⟶ Y') :
    etaleTrCompInv ρ π Y ≫ (etalePostcompose (ρ ≫ π)).map k =
      (etalePostcompose π).map ((etalePostcompose ρ).map k) ≫ etaleTrCompInv ρ π Y' :=
  MorphismProperty.Over.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)

variable (W : U''.Etale)

/-- The comparison `W ×_{U'} U'' ⟶ W ×_U U''` through `(ρ_♯ W) ×_U U'`. -/
def etaleTrKappa :
    etaleR1Fiber ρ W ⟶ etaleR1Fiber (ρ ≫ π) W :=
  (etaleBaseChange ρ).map (etaleR1Graph π ((etalePostcompose ρ).obj W) ≫
      (etaleBaseChange π).map (etaleTrCompInv ρ π W)) ≫
    (etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)

omit [Etale ρ] [Etale π] in
theorem etaleTrBeta_fst (B : U.Etale) :
    ((etaleBaseChangeComp ρ π).inv.app B).left ≫ pullback.fst B.hom (ρ ≫ π) =
      pullback.fst (pullback.snd B.hom π) ρ ≫ pullback.fst B.hom π := by
  change ((pullbackLeftPullbackSndIso B.hom π ρ).hom ≫
    (pullback.congrHom rfl rfl : pullback B.hom (ρ ≫ π) ≅ _).inv) ≫ _ = _
  simp

omit [Etale ρ] [Etale π] in
theorem etaleTrBeta_snd (B : U.Etale) :
    ((etaleBaseChangeComp ρ π).inv.app B).left ≫ pullback.snd B.hom (ρ ≫ π) =
      pullback.snd (pullback.snd B.hom π) ρ := by
  change ((pullbackLeftPullbackSndIso B.hom π ρ).hom ≫
    (pullback.congrHom rfl rfl : pullback B.hom (ρ ≫ π) ≅ _).inv) ≫ _ = _
  simp

theorem etaleTrBeta_fst' :
    ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)).left ≫
        pullback.fst (W.hom ≫ ρ ≫ π) (ρ ≫ π) =
      pullback.fst (pullback.snd (W.hom ≫ ρ ≫ π) π) ρ ≫ pullback.fst (W.hom ≫ ρ ≫ π) π :=
  etaleTrBeta_fst ρ π _

theorem etaleTrBeta_snd' :
    ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)).left ≫
        pullback.snd (W.hom ≫ ρ ≫ π) (ρ ≫ π) =
      pullback.snd (pullback.snd (W.hom ≫ ρ ≫ π) π) ρ :=
  etaleTrBeta_snd ρ π _

theorem etaleTrKappa_left :
    (etaleTrKappa ρ π W).left =
      pullback.lift (f := pullback.snd (W.hom ≫ ρ ≫ π) π) (g := ρ)
        (pullback.fst (W.hom ≫ ρ) ρ ≫
          pullback.lift (f := (W.hom ≫ ρ) ≫ π) (g := π) (𝟙 W.left) (W.hom ≫ ρ)
            (Category.id_comp _) ≫
          pullback.lift (f := W.hom ≫ ρ ≫ π) (g := π)
            (pullback.fst ((W.hom ≫ ρ) ≫ π) π ≫ 𝟙 W.left) (pullback.snd ((W.hom ≫ ρ) ≫ π) π)
            (by simpa using pullback.condition (f := (W.hom ≫ ρ) ≫ π) (g := π)))
        (pullback.snd (W.hom ≫ ρ) ρ) (by simp [pullback.condition]) ≫
      ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)).left := rfl

theorem etaleTrKappa_fst :
    (etaleTrKappa ρ π W).left ≫ pullback.fst (W.hom ≫ ρ ≫ π) (ρ ≫ π) =
      pullback.fst (W.hom ≫ ρ) ρ := by
  rw [etaleTrKappa_left]
  refine (Category.assoc _ _ _).trans
    ((congrArg (fun k => _ ≫ k) (etaleTrBeta_fst' ρ π W)).trans ?_)
  erw [pullback.lift_fst_assoc]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => pullback.fst (W.hom ≫ ρ) ρ ≫ k) ?_).trans (Category.comp_id _)
  refine (Category.assoc _ _ _).trans ?_
  erw [pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
  rfl

theorem etaleTrKappa_snd :
    (etaleTrKappa ρ π W).left ≫ pullback.snd (W.hom ≫ ρ ≫ π) (ρ ≫ π) =
      pullback.snd (W.hom ≫ ρ) ρ := by
  rw [etaleTrKappa_left]
  refine (Category.assoc _ _ _).trans
    ((congrArg (fun k => _ ≫ k) (etaleTrBeta_snd' ρ π W)).trans ?_)
  erw [pullback.lift_snd]

theorem etaleTrKappa_graph :
    etaleR1Graph ρ W ≫ etaleTrKappa ρ π W = etaleR1Graph (ρ ≫ π) W := by
  apply MorphismProperty.Over.Hom.ext
  change pullback.lift (f := W.hom ≫ ρ) (g := ρ) (𝟙 W.left) W.hom (Category.id_comp _) ≫
      (etaleTrKappa ρ π W).left =
    pullback.lift (f := W.hom ≫ ρ ≫ π) (g := ρ ≫ π) (𝟙 W.left) W.hom (Category.id_comp _)
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleTrKappa_fst ρ π W)).trans ?_)
    erw [pullback.lift_fst, pullback.lift_fst]
  · refine (Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (etaleTrKappa_snd ρ π W)).trans ?_)
    erw [pullback.lift_snd, pullback.lift_snd]

theorem etaleTrKappa_injective [IsSeparated π] : Function.Injective (etaleTrKappa ρ π W).left := by
  intro a b hab
  let j := pullback.map (W.hom ≫ ρ) ρ ((W.hom ≫ ρ) ≫ π) (ρ ≫ π) (𝟙 _) (𝟙 _) π
    (Category.id_comp _).symm (Category.id_comp _).symm
  have etaleTrJClosed : IsClosedImmersion j :=
    IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (pullback_map_diagonal_isPullback (W.hom ≫ ρ) ρ π) inferInstance
  let e := pullback.map (W.hom ≫ ρ ≫ π) (ρ ≫ π) ((W.hom ≫ ρ) ≫ π) (ρ ≫ π) (𝟙 _) (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  have hj : (etaleTrKappa ρ π W).left ≫ e = j := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      erw [pullback.lift_fst, pullback.lift_fst, Category.comp_id, Category.comp_id]
      exact etaleTrKappa_fst ρ π W
    · refine (Category.assoc _ _ _).trans ?_
      erw [pullback.lift_snd, pullback.lift_snd, Category.comp_id, Category.comp_id]
      exact etaleTrKappa_snd ρ π W
  apply j.isClosedEmbedding.injective
  have h1 : ∀ t, j t = e ((etaleTrKappa ρ π W).left t) := fun t => by
    rw [← hj]
    exact Scheme.Hom.comp_apply _ _ t
  exact (h1 a).trans ((congrArg e hab).trans (h1 b).symm)

theorem etaleTrBeta_map_fst {Y : U'.Etale}
    (g : Y ⟶ (etaleBaseChange π).obj ((etalePostcompose (ρ ≫ π)).obj W)) :
    ((etaleBaseChange ρ).map g ≫
        (etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)).left ≫
      pullback.fst (W.hom ≫ ρ ≫ π) (ρ ≫ π) =
    pullback.fst Y.hom ρ ≫ g.left ≫ pullback.fst (W.hom ≫ ρ ≫ π) π := by
  change (pullback.lift (f := pullback.snd (W.hom ≫ ρ ≫ π) π) (g := ρ)
      (pullback.fst Y.hom ρ ≫ g.left) (pullback.snd Y.hom ρ) _ ≫
    ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)).left) ≫ _ = _
  refine (Category.assoc _ _ _).trans
    ((congrArg (fun k => _ ≫ k) (etaleTrBeta_fst' ρ π W)).trans ?_)
  erw [pullback.lift_fst_assoc]
  exact Category.assoc _ _ _

theorem etaleTrBeta_map_snd {Y : U'.Etale}
    (g : Y ⟶ (etaleBaseChange π).obj ((etalePostcompose (ρ ≫ π)).obj W)) :
    ((etaleBaseChange ρ).map g ≫
        (etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)).left ≫
      pullback.snd (W.hom ≫ ρ ≫ π) (ρ ≫ π) =
    pullback.snd Y.hom ρ := by
  change (pullback.lift (f := pullback.snd (W.hom ≫ ρ ≫ π) π) (g := ρ)
      (pullback.fst Y.hom ρ ≫ g.left) (pullback.snd Y.hom ρ) _ ≫
    ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)).left) ≫ _ = _
  refine (Category.assoc _ _ _).trans
    ((congrArg (fun k => _ ≫ k) (etaleTrBeta_snd' ρ π W)).trans ?_)
  erw [pullback.lift_snd]

/-- The complement of the graph of `π`, pulled back along `ρ`, mapped to `W ×_U U''`. -/
def etaleTrLambda [IsSeparated π] :
    (etaleBaseChange ρ).obj (etaleR1Compl π ((etalePostcompose ρ).obj W)) ⟶
      etaleR1Fiber (ρ ≫ π) W :=
  (etaleBaseChange ρ).map (etaleR1ComplIncl π ((etalePostcompose ρ).obj W) ≫
      (etaleBaseChange π).map (etaleTrCompInv ρ π W)) ≫
    (etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)

theorem etaleTrLambda_notMem [IsSeparated π]
    (c : ((etaleBaseChange ρ).obj (etaleR1Compl π ((etalePostcompose ρ).obj W))).left) :
    (etaleTrLambda ρ π W).left c ∉ Set.range (etaleR1Graph (ρ ≫ π) W).left := by
  rintro ⟨w, hw⟩
  let Z := (etalePostcompose ρ).obj W
  let ν := pullback.map (W.hom ≫ ρ ≫ π) (ρ ≫ π) ((W.hom ≫ ρ) ≫ π) π (𝟙 _) ρ (𝟙 _)
    (by simp) (by simp)
  have hν1 : (etaleR1Graph (ρ ≫ π) W).left ≫ ν = (etaleR1Graph π Z).left := by
    change pullback.lift (f := W.hom ≫ ρ ≫ π) (g := ρ ≫ π) (𝟙 W.left) W.hom
        (Category.id_comp _) ≫ ν =
      pullback.lift (f := (W.hom ≫ ρ) ≫ π) (g := π) (𝟙 W.left) (W.hom ≫ ρ) (Category.id_comp _)
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
      exact Category.id_comp _
    · refine (Category.assoc _ _ _).trans ?_
      erw [pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
  have hν2 : (etaleTrLambda ρ π W).left ≫ ν =
      pullback.fst (etaleR1Compl π Z).hom ρ ≫ (etaleR1ComplIncl π Z).left := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      erw [pullback.lift_fst, ← Category.assoc, etaleTrBeta_map_fst ρ π W]
      refine (congrArg (fun k => pullback.fst (etaleR1Compl π Z).hom ρ ≫ k) ?_).trans
        (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) ?_)
      erw [pullback.lift_fst]
      exact Category.comp_id _
    · refine (Category.assoc _ _ _).trans ?_
      erw [pullback.lift_snd, ← Category.assoc, etaleTrBeta_map_snd ρ π W]
      exact pullback.condition.symm.trans ((congrArg (fun k => _ ≫ k)
        (MorphismProperty.Over.w (etaleR1ComplIncl π Z))).symm.trans (Category.assoc _ _ _).symm)
  refine (etaleR1GraphPair π Z).disjoint w (pullback.fst (etaleR1Compl π Z).hom ρ c) ?_
  exact ((congrArg (fun k => k w) hν1).symm.trans (Scheme.Hom.comp_apply _ _ w)).trans
    ((congrArg ν hw).trans ((Scheme.Hom.comp_apply _ _ c).symm.trans
      ((congrArg (fun k => k c) hν2).trans (Scheme.Hom.comp_apply _ _ c))))

variable (F : EtaleAb U) (x : F.obj.obj (op ((etalePostcompose (ρ ≫ π)).obj W)))

/-- The extension by zero of `x` along the graph of `ρ ≫ π`, restricted along `u` and
transported to `π_♯ ρ_♯ Y`. -/
def etaleTrTheta [IsSeparated ρ] [IsSeparated π] {Y : U''.Etale}
    (k : Y ⟶ etaleR1Fiber (ρ ≫ π) W) :
    F.obj.obj (op ((etalePostcompose π).obj ((etalePostcompose ρ).obj Y))) :=
  F.obj.map (etaleTrCompInv ρ π Y).op (F.obj.map ((etalePostcompose (ρ ≫ π)).map k).op
    (etaleTrExtF (ρ ≫ π) F W x))

theorem etaleTrTheta_comp [IsSeparated ρ] [IsSeparated π] {Y Y' : U''.Etale} (v : Y' ⟶ Y)
    (k : Y ⟶ etaleR1Fiber (ρ ≫ π) W) :
    F.obj.map ((etalePostcompose π).map ((etalePostcompose ρ).map v)).op
        (etaleTrTheta ρ π W F x k) = etaleTrTheta ρ π W F x (v ≫ k) := by
  unfold etaleTrTheta
  rw [etaleTr_map_map, ← etaleTrCompInv_natural, ← etaleTr_map_map, etaleTr_map_map F
    ((etalePostcompose (ρ ≫ π)).map v), ← Functor.map_comp]

theorem etaleTrTheta_graph [IsSeparated ρ] [IsSeparated π] :
    etaleTrTheta ρ π W F x (etaleR1Graph (ρ ≫ π) W) =
      F.obj.map (etaleTrCompInv ρ π W).op x := by
  unfold etaleTrTheta
  rw [etaleTrExtF_restrict]

theorem etaleTrTheta_compl [IsSeparated ρ] [IsSeparated π] {Y : U''.Etale}
    (m : Y ⟶ etaleR1Compl (ρ ≫ π) W) :
    etaleTrTheta ρ π W F x (m ≫ etaleR1ComplIncl (ρ ≫ π) W) = 0 := by
  unfold etaleTrTheta
  rw [Functor.map_comp, ← etaleTr_map_map, etaleTrExtF_restrict_compl, map_zero, map_zero]

theorem etaleTrTheta_iso [IsSeparated ρ] [IsSeparated π] {Y : U''.Etale}
    (k : Y ⟶ (etaleBaseChange ρ).obj ((etaleBaseChange π).obj
      ((etalePostcompose (ρ ≫ π)).obj W))) :
    F.obj.map ((etalePostcompose π).map ((etalePostcompose ρ).map k)).op
      ((etaleTrCompDirectImageIso ρ π F).hom.hom.app (op ((etalePostcompose (ρ ≫ π)).obj W))
        (etaleTrExtF (ρ ≫ π) F W x)) =
    etaleTrTheta ρ π W F x (k ≫ (etaleBaseChangeComp ρ π).inv.app
      ((etalePostcompose (ρ ≫ π)).obj W)) := by
  refine (congrArg (F.obj.map ((etalePostcompose π).map ((etalePostcompose ρ).map k)).op)
    (etaleTrCompDirectImageIso_hom_apply ρ π F _ _)).trans ?_
  rw [etaleTr_map_map, etaleTr_map_map]
  unfold etaleTrTheta
  rw [etaleTr_map_map, etaleTrCompInv_natural, Functor.map_comp, Functor.map_comp,
    Category.assoc]

theorem etaleTrComp_E1 [IsSeparated ρ] [IsSeparated π] :
    etaleTrTheta ρ π W F x (etaleTrKappa ρ π W) =
      etaleTrExtF ρ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) W
        (F.obj.map (etaleTrCompInv ρ π W).op x) := by
  refine etaleTrExtF_unique ρ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) W
    (x := F.obj.map (etaleTrCompInv ρ π W).op x)
    (t := etaleTrTheta ρ π W F x (etaleTrKappa ρ π W)) ?_ ?_
  · change F.obj.map ((etalePostcompose π).map ((etalePostcompose ρ).map (etaleR1Graph ρ W))).op
      (etaleTrTheta ρ π W F x (etaleTrKappa ρ π W)) = _
    rw [etaleTrTheta_comp, etaleTrKappa_graph, etaleTrTheta_graph]
  · change F.obj.map ((etalePostcompose π).map
      ((etalePostcompose ρ).map (etaleR1ComplIncl ρ W))).op
      (etaleTrTheta ρ π W F x (etaleTrKappa ρ π W)) = 0
    rw [etaleTrTheta_comp]
    obtain ⟨m, hm⟩ := etaleTr_factor_compl (ρ ≫ π) W
      (etaleR1ComplIncl ρ W ≫ etaleTrKappa ρ π W) (by
        rintro c ⟨w, hw⟩
        have hg := congrArg (fun k => k.left w) (etaleTrKappa_graph ρ π W)
        refine (etaleR1GraphPair ρ W).disjoint w c (etaleTrKappa_injective ρ π W ?_)
        exact (Scheme.Hom.comp_apply _ _ w).symm.trans (hg.trans
          (hw.trans (Scheme.Hom.comp_apply _ _ c))))
    rw [hm, etaleTrTheta_compl]

theorem etaleTrComp_E2 [IsSeparated ρ] [IsSeparated π] :
    etaleTrTheta ρ π W F x (etaleTrLambda ρ π W) = 0 := by
  obtain ⟨m, hm⟩ := etaleTr_factor_compl (ρ ≫ π) W (etaleTrLambda ρ π W)
    (etaleTrLambda_notMem ρ π W)
  rw [hm, etaleTrTheta_compl]

theorem etaleTrComp_epsRho [IsSeparated ρ] [IsSeparated π]
    (hρ : IsIso (etaleR1ShriekToStar ρ)) :
    ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app
        (op ((etaleBaseChange π).obj ((etalePostcompose π).obj ((etalePostcompose ρ).obj W))))
      (((etaleDirectImage ρ AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
            ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).obj.map
        ((etaleBaseChange π).map (etaleTrCompInv ρ π W)).op
        ((etaleTrCompDirectImageIso ρ π F).hom.hom.app (op ((etalePostcompose (ρ ≫ π)).obj W))
          (etaleTrExtF (ρ ≫ π) F W x))) =
    etaleTrExtF π F ((etalePostcompose ρ).obj W) (F.obj.map (etaleTrCompInv ρ π W).op x) := by
  let G := (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F
  let P := (etaleDirectImage ρ AddCommGrpCat.{u}).obj
    ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj G)
  let Z := (etalePostcompose ρ).obj W
  let t := (etaleTrCompDirectImageIso ρ π F).hom.hom.app (op ((etalePostcompose (ρ ≫ π)).obj W))
    (etaleTrExtF (ρ ≫ π) F W x)
  let ε := (etaleR1Trace ρ hρ).app G
  refine etaleTrExtF_unique π F Z ?_ ?_
  · have hn := congrArg
      (fun k => k (P.obj.map ((etaleBaseChange π).map (etaleTrCompInv ρ π W)).op t))
      (ε.hom.naturality (etaleR1Graph π Z).op)
    have h1 : P.obj.map (etaleR1Graph π Z).op
        (P.obj.map ((etaleBaseChange π).map (etaleTrCompInv ρ π W)).op t) =
        etaleTrExtF ρ G W (F.obj.map (etaleTrCompInv ρ π W).op x) :=
      (etaleTr_map_map P _ _ t).trans ((etaleTrTheta_iso ρ π W F x _).trans
        (etaleTrComp_E1 ρ π W F x))
    exact hn.symm.trans ((congrArg (ε.hom.app (op Z)) h1).trans
      (etaleTrTrace_ext ρ hρ G W _))
  · have hn := congrArg
      (fun k => k (P.obj.map ((etaleBaseChange π).map (etaleTrCompInv ρ π W)).op t))
      (ε.hom.naturality (etaleR1ComplIncl π Z).op)
    have h2 : P.obj.map (etaleR1ComplIncl π Z).op
        (P.obj.map ((etaleBaseChange π).map (etaleTrCompInv ρ π W)).op t) = 0 :=
      (etaleTr_map_map P _ _ t).trans ((etaleTrTheta_iso ρ π W F x _).trans
        (etaleTrComp_E2 ρ π W F x))
    exact hn.symm.trans ((congrArg (ε.hom.app (op (etaleR1Compl π Z))) h2).trans (map_zero _))

theorem etaleTrComp_key [IsSeparated ρ] [IsSeparated π] (hρ : IsIso (etaleR1ShriekToStar ρ))
    (hπ : IsIso (etaleR1ShriekToStar π)) :
    ((etaleR1Trace π hπ).app F).hom.app (op ((etalePostcompose (ρ ≫ π)).obj W))
      (((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app
        (op ((etaleBaseChange π).obj ((etalePostcompose (ρ ≫ π)).obj W)))
        ((etaleTrCompDirectImageIso ρ π F).hom.hom.app (op ((etalePostcompose (ρ ≫ π)).obj W))
          (etaleTrExtF (ρ ≫ π) F W x))) = x := by
  let G := (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F
  let P := (etaleDirectImage ρ AddCommGrpCat.{u}).obj
    ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj G)
  let Z := (etalePostcompose ρ).obj W
  let B := (etalePostcompose (ρ ≫ π)).obj W
  let t : P.obj.obj (op ((etaleBaseChange π).obj B)) :=
    (etaleTrCompDirectImageIso ρ π F).hom.hom.app (op B) (etaleTrExtF (ρ ≫ π) F W x)
  let f := etaleTrCompHom ρ π W
  let finv := etaleTrCompInv ρ π W
  let ερ := (etaleR1Trace ρ hρ).app G
  let επ := (etaleR1Trace π hπ).app F
  have hfi : f ≫ finv = 𝟙 B := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  have hA : P.obj.map ((etaleBaseChange π).map f).op
      (P.obj.map ((etaleBaseChange π).map finv).op t) = t := by
    rw [etaleTr_map_map, ← Functor.map_comp, hfi]
    exact (congrArg (fun m => P.obj.map (Quiver.Hom.op m) t) ((etaleBaseChange π).map_id B)).trans
      (by rw [op_id, P.obj.map_id]; rfl)
  have hF : F.obj.map f.op (F.obj.map finv.op x) = x := by
    rw [etaleTr_map_map, hfi, op_id, F.obj.map_id]
    rfl
  have hB := congrArg (fun k => k (P.obj.map ((etaleBaseChange π).map finv).op t))
    (ερ.hom.naturality ((etaleBaseChange π).map f).op)
  have hD := congrArg (fun k => k (etaleTrExtF π F Z (F.obj.map finv.op x)))
    (επ.hom.naturality f.op)
  calc επ.hom.app (op B) (ερ.hom.app (op ((etaleBaseChange π).obj B)) t)
      = επ.hom.app (op B) (ερ.hom.app (op ((etaleBaseChange π).obj B))
          (P.obj.map ((etaleBaseChange π).map f).op
            (P.obj.map ((etaleBaseChange π).map finv).op t))) := by rw [hA]
    _ = επ.hom.app (op B) (G.obj.map ((etaleBaseChange π).map f).op
          (ερ.hom.app (op ((etaleBaseChange π).obj ((etalePostcompose π).obj Z)))
            (P.obj.map ((etaleBaseChange π).map finv).op t))) := congrArg _ hB
    _ = επ.hom.app (op B) (G.obj.map ((etaleBaseChange π).map f).op
          (etaleTrExtF π F Z (F.obj.map finv.op x))) :=
        congrArg (fun k => επ.hom.app (op B) (G.obj.map ((etaleBaseChange π).map f).op k))
          (etaleTrComp_epsRho ρ π W F x hρ)
    _ = F.obj.map f.op (επ.hom.app (op ((etalePostcompose π).obj Z))
          (etaleTrExtF π F Z (F.obj.map finv.op x))) := hD
    _ = F.obj.map f.op (F.obj.map finv.op x) :=
        congrArg (F.obj.map f.op) (etaleTrTrace_ext π hπ F Z _)
    _ = x := hF

omit W x in
/-- **Transitivity of the trace** (T3): for separated étale `ρ : U'' ⟶ U'` and `π : U' ⟶ U`
with invertible comparison maps, the trace of `ρ ≫ π` is the trace of `ρ` followed by the
trace of `π`, under `(ρ ≫ π)_* (ρ ≫ π)^{-1} ≅ π_* ρ_* ρ^{-1} π^{-1}`. -/
theorem etaleTrTrace_comp [IsSeparated ρ] [IsSeparated π] (hρ : IsIso (etaleR1ShriekToStar ρ))
    (hπ : IsIso (etaleR1ShriekToStar π)) (hρπ : IsIso (etaleR1ShriekToStar (ρ ≫ π))) :
    (etaleR1Trace (ρ ≫ π) hρπ).app F =
      (etaleTrCompDirectImageIso ρ π F).hom ≫
        (etaleDirectImage π AddCommGrpCat.{u}).map
          ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
        (etaleR1Trace π hπ).app F := by
  apply ((etaleR1DirectImageAdjunction (ρ ≫ π) hρπ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hc : (etaleR1Trace (ρ ≫ π) hρπ).app F =
      (etaleR1DirectImageAdjunction (ρ ≫ π) hρπ).counit.app F := rfl
  rw [hc, (etaleR1DirectImageAdjunction (ρ ≫ π) hρπ).right_triangle_components F,
    etaleR1DirectImageAdjunction_unit]
  symm
  ext W x
  exact etaleTrComp_key ρ π W.unop F x hρ hπ

end Comp

end ZInQ.Manuscript.RC.KatoSupport

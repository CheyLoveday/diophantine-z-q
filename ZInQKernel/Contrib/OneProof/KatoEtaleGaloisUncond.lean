import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisTrace
import ZInQKernel.Contrib.OneProof.KatoEtaleCycTower

/-! # Unconditional trace results for finite étale Galois covers

For a finite étale Galois cover `π : U' ⟶ U` with group `Γ` (`EtaleGaloisCover π Γ`), the
comparison maps `π_! ⟶ π_*` and `(pr₁)_! ⟶ (pr₁)_*` for the first projection
`pr₁ : U' ×_U U' ⟶ U'` are isomorphisms, since both maps split over `U'` along the graphs of
the action. This removes the hypotheses of the Galois trace results.

Main results.

* `etaleGU_isIso_of_lifts`: a finite family of lifts over an étale surjection whose graphs
  cover and are disjoint makes `π_! ⟶ π_*` invertible.
* `etaleGU_shriekToStar_isIso` (U1), `etaleGU_fst_separated`, `etaleGU_fst_shriekToStar_isIso`
  (U2).
* `etaleGU_trace`, `etaleGU_trace_augmentation`, `etaleGU_trace_invariant`,
  `etaleGU_cor_invariant` (U3).
* `etaleGU_comp_isIso_affine`, `etaleGU_comp_shriekToStar_isIso`, `etaleGU_trace_comp` (U4):
  invertibility of the comparison is stable under composition. The composite of the adjunctions
  `ρ_* ⊣ ρ^{-1}` and `π_* ⊣ π^{-1}` has unit extension by zero along the graph of `ρ ≫ π`
  (`etaleGU_comp_unit_eq`), so the comparison for `ρ ≫ π` is the comparison of two left
  adjoints of `(ρ ≫ π)^{-1}` (`etaleGU_isIso_of_adjunction`).
* `etaleGU_shriekToStar_isIso_of_isIso`, `etaleGU_shriekToStar_isIso_of_iso`: transport along
  isomorphisms.
* `etaleGU_cyc_surjective`, `etaleGU_cyc_separated` and their `(2M)` versions (U5) for the
  cyclotomic `2`-tower over `ℚ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Splitting

variable {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]

/-- A finite family of lifts over an étale surjection whose graphs cover the fibre product and
are pairwise disjoint makes the comparison `π_! ⟶ π_*` invertible. -/
theorem etaleGU_isIso_of_lifts {V : U.Etale} (hV : Function.Surjective V.hom) {ι : Type}
    [Finite ι] (s : ι → etaleLifts π V)
    (hcov : ∀ b : (pullback V.hom π : Scheme.{u}), ∃ i a, etaleR1GraphLeft π (s i) a = b)
    (hdisj : ∀ i j a b, etaleR1GraphLeft π (s i) a = etaleR1GraphLeft π (s j) b → i = j) :
    IsIso (etaleR1ShriekToStar π) := by
  let e := Finite.equivFin ι
  refine etaleR1ShriekToStar_isIso_of_splitting π hV
    (n := Nat.card ι) { lift := fun m => s (e.symm m), cover := ?_, disjoint := ?_ }
  · intro b
    obtain ⟨i, a, ha⟩ := hcov b
    refine ⟨e i, a, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ha
  · intro m l hml a h
    obtain ⟨a', ha'⟩ := etaleR1_graph_mem_of_eqMap π (s (e.symm m)) (s (e.symm l)) a h
    exact hml (e.symm.injective (hdisj _ _ _ _ ha').symm)

end Splitting

section Galois

variable {U' U : Scheme.{u}} {π : U' ⟶ U} [Etale π] {Γ : Type} [Group Γ] [Finite Γ]

variable (π) in
/-- `U'` viewed as an étale `U`-scheme via `π`. -/
def etaleGUSelf : U.Etale :=
  MorphismProperty.Over.mk ⊤ π ‹Etale π›

/-- The lifts `act γ : U' ⟶ U'` of `π` along `π`. -/
def etaleGULift (C : EtaleGaloisCover π Γ) (γ : Γ) : etaleLifts π (etaleGUSelf π) :=
  ⟨C.act γ, C.act_comp γ⟩

/-- **U1.** For a Galois cover the comparison `π_! ⟶ π_*` is an isomorphism. -/
theorem etaleGU_shriekToStar_isIso [IsSeparated π] [Surjective π]
    (C : EtaleGaloisCover π Γ) :
    IsIso (etaleR1ShriekToStar π) :=
  etaleGU_isIso_of_lifts π (V := etaleGUSelf π) π.surjective (etaleGULift C)
    (fun b => etaleGalSection_cover C b) (fun i j a b h => etaleGalSection_disjoint C i j a b h)

/-- The first projection of `U' ×_U U'` is separated. -/
scoped instance etaleGU_fst_separated [IsSeparated π] : IsSeparated (pullback.fst π π) :=
  inferInstance

/-- The graph sections as lifts of the identity along the first projection. -/
def etaleGUFstLift (C : EtaleGaloisCover π Γ) (γ : Γ) :
    etaleLifts (pullback.fst π π) (etaleGUSelf (𝟙 U')) :=
  ⟨etaleGalSection C γ, etaleGalSection_fst C γ⟩

omit [Etale π] in
theorem etaleGU_graph_snd {V : U'.Etale} (s : etaleLifts (pullback.fst π π) V) :
    etaleR1GraphLeft (pullback.fst π π) s ≫ pullback.snd V.hom (pullback.fst π π) = s.1 :=
  pullback.lift_snd _ _ _

/-- **U2.** For a Galois cover the comparison for the first projection is an isomorphism. -/
theorem etaleGU_fst_shriekToStar_isIso [IsSeparated π] (C : EtaleGaloisCover π Γ) :
    IsIso (etaleR1ShriekToStar (pullback.fst π π)) := by
  let V := etaleGUSelf (𝟙 U')
  have hV : Function.Surjective V.hom := (𝟙 U' : U' ⟶ U').surjective
  have hVi : IsIso V.hom := by
    change IsIso (𝟙 U')
    infer_instance
  let g := inv (pullback.snd V.hom (pullback.fst π π))
  have hg : pullback.snd V.hom (pullback.fst π π) ≫ g = 𝟙 _ := IsIso.hom_inv_id _
  refine etaleGU_isIso_of_lifts (pullback.fst π π) hV (etaleGUFstLift C) ?_ ?_
  · intro b
    obtain ⟨γ, y, hy⟩ := etaleGalSection_cover C (pullback.snd V.hom (pullback.fst π π) b)
    refine ⟨γ, y, etaleTr_inj_of_comp_id _ g hg ?_⟩
    exact (Scheme.Hom.comp_apply _ _ y).symm.trans
      ((congrArg (fun k : U' ⟶ pullback π π => k y) (etaleGU_graph_snd (etaleGUFstLift C γ))).trans
        hy)
  · intro i j a b h
    have h' := congrArg (pullback.snd V.hom (pullback.fst π π)) h
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, etaleGU_graph_snd,
      etaleGU_graph_snd] at h'
    exact etaleGalSection_disjoint C i j a b h'

end Galois

section Unconditional

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance etaleGUHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable {U' U : Scheme.{u}} {π : U' ⟶ U} [Etale π] [IsSeparated π] [Surjective π] {Γ : Type}
  [Group Γ] [Finite Γ]

/-- **U3.** The trace `π_* π^{-1} ⟶ 𝟭` of a Galois cover. -/
def etaleGU_trace (C : EtaleGaloisCover π Γ) :
    etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙ etaleDirectImage π AddCommGrpCat.{u} ⟶
      𝟭 (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :=
  etaleR1Trace π (etaleGU_shriekToStar_isIso C)

/-- **U3.** The trace of a Galois cover is the augmentation, unconditionally. -/
theorem etaleGU_trace_augmentation (C : EtaleGaloisCover π Γ) (F : EtaleAb U) :
    (etaleGalDecompApp C F).hom ≫
        biproduct.desc (fun _ : Γ => 𝟙 ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) =
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map ((etaleGU_trace C).app F) :=
  etaleGalTrace_augmentation C (etaleGU_shriekToStar_isIso C) (etaleGU_fst_shriekToStar_isIso C) F

/-- **U3.** The trace of a Galois cover is `Γ`-invariant, unconditionally. -/
theorem etaleGU_trace_invariant (C : EtaleGaloisCover π Γ) (γ : Γ) (F : EtaleAb U) :
    etaleGalSheafAct C γ F ≫ (etaleGU_trace C).app F = (etaleGU_trace C).app F :=
  etaleGalTrace_invariant C (etaleGU_shriekToStar_isIso C) (etaleGU_fst_shriekToStar_isIso C) γ F

/-- **U3.** Corestriction of a Galois cover factors through `Γ`-coinvariants, unconditionally. -/
theorem etaleGU_cor_invariant (C : EtaleGaloisCover π Γ) (γ : Γ) (F : EtaleAb U) :
    (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U (etaleGalSheafAct C γ F))) ≫
      (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U ((etaleGU_trace C).app F))) =
      (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U ((etaleGU_trace C).app F))) :=
  etaleGalCor_invariant C (etaleGU_shriekToStar_isIso C) (etaleGU_fst_shriekToStar_isIso C) γ F

end Unconditional

section Congr

/-- The comparison `π_! ⟶ π_*` being invertible depends only on the morphism. -/
theorem etaleGU_shriekToStar_isIso_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} [Etale f]
    [IsSeparated f] [Etale g] [IsSeparated g] (e : f = g) (h : IsIso (etaleR1ShriekToStar f)) :
    IsIso (etaleR1ShriekToStar g) := by
  subst e
  exact h

end Congr

section AffineComp

/-- `Spec` of an étale algebra is étale (local instance). -/
local instance etaleGUSpecMapEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [IsDomain R] [Algebra R A]
  [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.Etale R A] [Algebra.Etale A B]
  [Module.Finite R A] [Module.Finite A B]

omit [IsDomain R] [Algebra.Etale R A] [Algebra.Etale A B] [Module.Finite R A] [Module.Finite A B] in
theorem etaleGU_spec_comp :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- **U4 (affine).** For finite étale `R ⟶ A ⟶ B` over a domain `R`, the comparison for the
composite `Spec B ⟶ Spec A ⟶ Spec R` is an isomorphism. -/
theorem etaleGU_comp_isIso_affine :
    IsIso (etaleR1ShriekToStar (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)))) := by
  have : Algebra.Etale R B := Algebra.Etale.comp R A B
  have : Module.Finite R B := Module.Finite.trans A B
  obtain ⟨n, hn⟩ := etaleR1_rankAtStalk_const (R := R) (S := B)
  exact etaleGU_shriekToStar_isIso_congr (etaleGU_spec_comp (R := R) (A := A) (B := B)).symm
    (etaleR1ShriekToStar_isIso_of_finite hn)

end AffineComp

section GeneralComp

attribute [local instance] etaleR1HasPullbacksAlong etaleR1IsStableUnderBaseChangeAlong
  etaleR1IsStableUnderComposition

/-- An adjunction `π_* ⊣ π^{-1}` whose unit is extension by zero along graphs makes the
comparison `π_! ⟶ π_*` invertible: it is then the comparison of the two left adjoints. -/
theorem etaleGU_isIso_of_adjunction {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [IsSeparated π]
    (adj : etaleDirectImage π AddCommGrpCat.{u} ⊣ etaleOrdinaryRestriction π AddCommGrpCat.{u})
    (hu : ∀ G, adj.unit.app G = etaleR1UnitApp π G) : IsIso (etaleR1ShriekToStar π) := by
  have key : etaleR1ShriekToStar π =
      ((etaleExtensionByZeroAdjunction π).leftAdjointUniq adj).hom := by
    refine NatTrans.ext (funext fun G => ?_)
    apply ((etaleExtensionByZeroAdjunction π).homEquiv _ _).injective
    rw [etaleR1ShriekToStar_homEquiv, Adjunction.homEquiv_unit,
      Adjunction.unit_leftAdjointUniq_hom_app, hu]
  rw [key]
  infer_instance

/-- Two étale maps with jointly surjective images detect equality of sections. -/
theorem etaleGU_ext_of_two {X : Scheme.{u}} (G : EtaleAb X) {A C B : X.Etale} (i : A ⟶ B)
    (j : C ⟶ B) (hc : ∀ b, b ∈ Set.range i.left ∨ b ∈ Set.range j.left)
    {s t : G.obj.obj (op B)} (hi : G.obj.map i.op s = G.obj.map i.op t)
    (hj : G.obj.map j.op s = G.obj.map j.op t) : s = t := by
  let Z : Bool → X.Etale := fun b => Bool.rec C A b
  let f : ∀ b, Z b ⟶ B := fun b => Bool.rec (motive := fun b => Z b ⟶ B) j i b
  have hf : ⋃ b, Set.range (f b).left = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    rcases hc p with hp | hp
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
  refine etaleTr_ext_of_cover G f hf fun b => ?_
  cases b
  · exact hj
  · exact hi

variable {U'' U' U : Scheme.{u}} (ρ : U'' ⟶ U') (π : U' ⟶ U) [Etale ρ] [Etale π]

/-- The composite adjunction `(ρ ≫ π)_* ⊣ (ρ ≫ π)^{-1}`. -/
def etaleGUCompAdj [IsSeparated ρ] [IsSeparated π] (hρ : IsIso (etaleR1ShriekToStar ρ))
    (hπ : IsIso (etaleR1ShriekToStar π)) :
    etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u} ⊣
      etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u} :=
  (((etaleR1DirectImageAdjunction ρ hρ).comp (etaleR1DirectImageAdjunction π hπ)).ofNatIsoLeft
    (etaleDirectImageComp ρ π AddCommGrpCat.{u})).ofNatIsoRight (etaleGalRestrictionComp ρ π)

variable (W : U''.Etale)

/-- `W ×_U U'' ⟶ (W ×_U U') ×_{U'} U''`. -/
def etaleGUK :
    etaleR1Fiber (ρ ≫ π) W ⟶ (etaleBaseChange ρ).obj
      (etaleR1Fiber π ((etalePostcompose ρ).obj W)) :=
  (etaleBaseChange (ρ ≫ π)).map ((etaleGalPostcomposeComp ρ π).hom.app W) ≫
    (etaleBaseChangeComp ρ π).hom.app ((etalePostcompose π).obj ((etalePostcompose ρ).obj W))

/-- `(W ×_U U') ×_{U'} U'' ⟶ W ×_U U''`. -/
def etaleGUL :
    (etaleBaseChange ρ).obj (etaleR1Fiber π ((etalePostcompose ρ).obj W)) ⟶
      etaleR1Fiber (ρ ≫ π) W :=
  (etaleBaseChange ρ).map ((etaleBaseChange π).map (etaleTrCompInv ρ π W)) ≫
    (etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj W)

theorem etaleGU_ac :
    (etaleGalPostcomposeComp ρ π).hom.app W ≫ etaleTrCompInv ρ π W = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 W.left ≫ 𝟙 W.left = 𝟙 W.left
  exact Category.id_comp _

theorem etaleGU_ca :
    etaleTrCompInv ρ π W ≫ (etaleGalPostcomposeComp ρ π).hom.app W = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 W.left ≫ 𝟙 W.left = 𝟙 W.left
  exact Category.id_comp _

theorem etaleGUK_L : etaleGUK ρ π W ≫ etaleGUL ρ π W = 𝟙 _ := by
  have hn := (etaleBaseChangeComp ρ π).hom.naturality (etaleTrCompInv ρ π W)
  simp only [Functor.comp_map] at hn
  unfold etaleGUK etaleGUL
  rw [Category.assoc, ← Category.assoc ((etaleBaseChangeComp ρ π).hom.app _), ← hn,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id, ← Functor.map_comp, etaleGU_ac,
    CategoryTheory.Functor.map_id]

theorem etaleGU_map_L_K {M : U''.Etale}
    (m : M ⟶ (etaleBaseChange ρ).obj (etaleR1Fiber π ((etalePostcompose ρ).obj W))) :
    (m ≫ etaleGUL ρ π W) ≫ etaleGUK ρ π W = m := by
  have hn := (etaleBaseChangeComp ρ π).inv.naturality ((etaleGalPostcomposeComp ρ π).hom.app W)
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  unfold etaleGUK etaleGUL
  rw [Category.assoc, Category.assoc, ← Category.assoc ((etaleBaseChangeComp ρ π).inv.app _),
    ← hn, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rw [← Functor.map_comp, ← Functor.map_comp, etaleGU_ca, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

theorem etaleGU_kappa_eq [IsSeparated π] :
    etaleTrKappa ρ π W =
      (etaleBaseChange ρ).map (etaleR1Graph π ((etalePostcompose ρ).obj W)) ≫ etaleGUL ρ π W := by
  unfold etaleTrKappa etaleGUL
  rw [Functor.map_comp, Category.assoc]

theorem etaleGU_lambda_eq [IsSeparated π] :
    etaleTrLambda ρ π W =
      (etaleBaseChange ρ).map (etaleR1ComplIncl π ((etalePostcompose ρ).obj W)) ≫
        etaleGUL ρ π W := by
  unfold etaleTrLambda etaleGUL
  rw [Functor.map_comp, Category.assoc]

/-- The images of `etaleTrKappa` and `etaleTrLambda` cover `W ×_U U''`. -/
theorem etaleGU_cover [IsSeparated π] (b : (etaleR1Fiber (ρ ≫ π) W).left) :
    b ∈ Set.range (etaleTrKappa ρ π W).left ∨ b ∈ Set.range (etaleTrLambda ρ π W).left := by
  let Z := (etalePostcompose ρ).obj W
  let b' := (etaleGUK ρ π W).left b
  have hb : (etaleGUL ρ π W).left b' = b := by
    have h := congrArg (fun k => k.left b) (etaleGUK_L ρ π W)
    exact (Scheme.Hom.comp_apply _ _ b).symm.trans h
  rcases (etaleR1GraphPair π Z).cover (pullback.fst (etaleR1Fiber π Z).hom ρ b') with
    ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback
      (etaleBaseChange_isPullback_fst ρ (etaleR1Graph π Z)) b' y hy.symm
    refine Or.inl ⟨q, ?_⟩
    rw [etaleGU_kappa_eq]
    exact (Scheme.Hom.comp_apply _ _ q).trans ((congrArg (etaleGUL ρ π W).left hq).trans hb)
  · obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback
      (etaleBaseChange_isPullback_fst ρ (etaleR1ComplIncl π Z)) b' y hy.symm
    refine Or.inr ⟨q, ?_⟩
    rw [etaleGU_lambda_eq]
    exact (Scheme.Hom.comp_apply _ _ q).trans ((congrArg (etaleGUL ρ π W).left hq).trans hb)

theorem etaleGU_kappa_K [IsSeparated π] :
    etaleTrKappa ρ π W ≫ etaleGUK ρ π W =
      (etaleBaseChange ρ).map (etaleR1Graph π ((etalePostcompose ρ).obj W)) := by
  rw [etaleGU_kappa_eq]
  exact etaleGU_map_L_K ρ π W _

theorem etaleGU_lambda_K [IsSeparated π] :
    etaleTrLambda ρ π W ≫ etaleGUK ρ π W =
      (etaleBaseChange ρ).map (etaleR1ComplIncl π ((etalePostcompose ρ).obj W)) := by
  rw [etaleGU_lambda_eq]
  exact etaleGU_map_L_K ρ π W _

variable [IsSeparated ρ] [IsSeparated π] (hρ : IsIso (etaleR1ShriekToStar ρ))
  (hπ : IsIso (etaleR1ShriekToStar π)) (G : EtaleAb U'') (x : G.obj.obj (op W))

theorem etaleGUCompAdj_unit_apply :
    ((etaleGUCompAdj ρ π hρ hπ).unit.app G).hom.app (op W) x =
      G.obj.map ((etaleBaseChange (ρ ≫ π)).map ((etaleGalPostcomposeComp ρ π).hom.app W)).op
        (G.obj.map ((etaleBaseChangeComp ρ π).hom.app
          ((etalePostcompose π).obj ((etalePostcompose ρ).obj W))).op
          ((etaleR1GraphPair π ((etalePostcompose ρ).obj W)).ext
            ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G) ((etaleR1GraphPair ρ W).ext G x))) := by
  have h1 : (etaleGUCompAdj ρ π hρ hπ).unit.app G =
      ((etaleR1DirectImageAdjunction ρ hρ).comp (etaleR1DirectImageAdjunction π hπ)).unit.app G ≫
        (etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙
          etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map
            ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G) ≫
        (etaleGalRestrictionComp ρ π).hom.app
          ((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).obj G) :=
    rfl
  rw [h1, Adjunction.comp_unit_app, etaleR1DirectImageAdjunction_unit,
    etaleR1DirectImageAdjunction_unit]
  rfl

/-- The unit of the composite adjunction is extension by zero along the graph of `ρ ≫ π`. -/
theorem etaleGU_comp_unit_eq :
    ((etaleGUCompAdj ρ π hρ hπ).unit.app G).hom.app (op W) x =
      (etaleR1GraphPair (ρ ≫ π) W).ext G x := by
  let Z := (etalePostcompose ρ).obj W
  let e1 := (etaleR1GraphPair ρ W).ext G x
  let e2 := (etaleR1GraphPair π Z).ext ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G) e1
  let s := (etaleR1GraphPair (ρ ≫ π) W).ext G x
  have ht : ((etaleGUCompAdj ρ π hρ hπ).unit.app G).hom.app (op W) x =
      G.obj.map (etaleGUK ρ π W).op e2 :=
    (etaleGUCompAdj_unit_apply ρ π W hρ hπ G x).trans (etaleTr_map_map G _ _ e2)
  rw [ht]
  refine etaleGU_ext_of_two G (etaleTrKappa ρ π W) (etaleTrLambda ρ π W) (etaleGU_cover ρ π W)
    ?_ ?_
  · refine (etaleTr_map_map G (etaleTrKappa ρ π W) (etaleGUK ρ π W) e2).trans ?_
    rw [etaleGU_kappa_K]
    refine ((etaleR1GraphPair π Z).ext_restrict
      ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G) e1).trans ?_
    symm
    refine (etaleR1GraphPair ρ W).eq_ext G ?_ ?_
    · refine (etaleTr_map_map G _ _ s).trans ?_
      rw [etaleTrKappa_graph]
      exact (etaleR1GraphPair (ρ ≫ π) W).ext_restrict G x
    · refine (etaleTr_map_map G _ _ s).trans ?_
      obtain ⟨m, hm⟩ := etaleTr_factor_compl (ρ ≫ π) W
        (etaleR1ComplIncl ρ W ≫ etaleTrKappa ρ π W) (by
          rintro c ⟨w, hw⟩
          have hg := congrArg (fun k => k.left w) (etaleTrKappa_graph ρ π W)
          refine (etaleR1GraphPair ρ W).disjoint w c (etaleTrKappa_injective ρ π W ?_)
          exact (Scheme.Hom.comp_apply _ _ w).symm.trans (hg.trans
            (hw.trans (Scheme.Hom.comp_apply _ _ c))))
      rw [hm, ← etaleTr_map_map, (etaleR1GraphPair (ρ ≫ π) W).ext_restrict_compl G x, map_zero]
  · refine (etaleTr_map_map G (etaleTrLambda ρ π W) (etaleGUK ρ π W) e2).trans ?_
    rw [etaleGU_lambda_K]
    refine ((etaleR1GraphPair π Z).ext_restrict_compl
      ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G) e1).trans ?_
    obtain ⟨m, hm⟩ := etaleTr_factor_compl (ρ ≫ π) W (etaleTrLambda ρ π W)
      (etaleTrLambda_notMem ρ π W)
    rw [hm, ← etaleTr_map_map, (etaleR1GraphPair (ρ ≫ π) W).ext_restrict_compl G x, map_zero]
    rfl

omit W x in
include hρ hπ in
/-- **U4.** For separated étale `ρ`, `π` with invertible comparison maps, the comparison for
`ρ ≫ π` is invertible. -/
theorem etaleGU_comp_shriekToStar_isIso :
    IsIso (etaleR1ShriekToStar (ρ ≫ π)) := by
  refine etaleGU_isIso_of_adjunction (ρ ≫ π) (etaleGUCompAdj ρ π hρ hπ) fun G => ?_
  ext W x
  exact etaleGU_comp_unit_eq ρ π W.unop hρ hπ G x

omit W x in
/-- **U4.** Transitivity of the trace, unconditionally: the comparison for `ρ ≫ π` is supplied
by `etaleGU_comp_shriekToStar_isIso`. -/
theorem etaleGU_trace_comp (F : EtaleAb U) :
    (etaleR1Trace (ρ ≫ π) (etaleGU_comp_shriekToStar_isIso ρ π hρ hπ)).app F =
      (etaleTrCompDirectImageIso ρ π F).hom ≫
        (etaleDirectImage π AddCommGrpCat.{u}).map
          ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
        (etaleR1Trace π hπ).app F :=
  etaleTrTrace_comp ρ π F hρ hπ _

end GeneralComp

section IsoTransport

/-- For an isomorphism the comparison `π_! ⟶ π_*` is an isomorphism. -/
theorem etaleGU_shriekToStar_isIso_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso (etaleR1ShriekToStar f) := by
  let V := etaleGUSelf (𝟙 Y)
  have hV : Function.Surjective V.hom := (𝟙 Y : Y ⟶ Y).surjective
  have hi : inv f ≫ f = 𝟙 Y := IsIso.inv_hom_id f
  let s : Unit → etaleLifts f V := fun _ => ⟨(inv f : Y ⟶ X), hi⟩
  refine etaleGU_isIso_of_lifts f hV s ?_ (fun i j _ _ _ => rfl)
  intro b
  refine ⟨(), pullback.fst V.hom f b,
    etaleTr_inj_of_comp_id (pullback.fst V.hom f) (inv (pullback.fst V.hom f))
      (IsIso.hom_inv_id _) ?_⟩
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
  have h : etaleR1GraphLeft f (s ()) ≫ pullback.fst V.hom f = 𝟙 _ := pullback.lift_fst _ _ _
  rw [h]
  rfl

/-- **Transport along an isomorphism**: for `e : X ≅ X'` and separated étale `p : X' ⟶ T`, the
comparison for `p` is invertible iff the comparison for `e.hom ≫ p` is. -/
theorem etaleGU_shriekToStar_isIso_of_iso {X X' T : Scheme.{u}} (e : X ≅ X') (p : X' ⟶ T)
    [Etale p] [IsSeparated p] :
    IsIso (etaleR1ShriekToStar p) ↔ IsIso (etaleR1ShriekToStar (e.hom ≫ p)) := by
  constructor
  · intro h
    exact etaleGU_comp_shriekToStar_isIso e.hom p (etaleGU_shriekToStar_isIso_of_isIso e.hom) h
  · intro h
    exact etaleGU_shriekToStar_isIso_congr (e.inv_hom_id_assoc p)
      (etaleGU_comp_shriekToStar_isIso e.inv (e.hom ≫ p)
        (etaleGU_shriekToStar_isIso_of_isIso e.inv) h)

end IsoTransport

section Cyclotomic

open NumberField

/-- `Spec` of an integral injective ring map is surjective. -/
theorem etaleGU_spec_surjective_of_integral {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  exact ⟨Algebra.IsIntegral.comap_surjective A B⟩

theorem etaleGU_cyc_int_injective (n : ℕ) :
    Function.Injective (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) :=
  FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 (Kn n))

theorem etaleGU_cyc_loc_injective (n : ℕ) (s : 𝓞 ℚ) (t : 𝓞 (Kn n))
    (hst : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = t) :
    letI := katoCycAlgebraOf n s t hst
    Function.Injective (algebraMap (Localization.Away s) (Localization.Away t)) := by
  let := katoCycAlgebraOf n s t hst
  have hM : (Submonoid.powers s).map (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) = Submonoid.powers t := by
    rw [Submonoid.map_powers, hst]
  have : IsLocalization ((Submonoid.powers s).map (algebraMap (𝓞 ℚ) (𝓞 (Kn n))))
      (Localization.Away t) := by
    rw [hM]
    infer_instance
  exact IsLocalization.map_injective_of_injective (Submonoid.powers s) (Localization.Away s)
    (Localization.Away t) (etaleGU_cyc_int_injective n)

/-- **U5.** `Spec 𝓞 (Kn n)[1/2] ⟶ Spec 𝓞 ℚ[1/2]` is surjective. -/
instance etaleGU_cyc_surjective (n : ℕ) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ))
      (Localization.Away (2 : 𝓞 (Kn n)))))) :=
  etaleGU_spec_surjective_of_integral (etaleGU_cyc_loc_injective n 2 2 (map_ofNat _ 2))

/-- **U5.** `Spec 𝓞 (Kn n)[1/(2M)] ⟶ Spec 𝓞 ℚ[1/(2M)]` is surjective. -/
instance etaleGU_cyc_surjective_full (n M : ℕ) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap
      (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))))) :=
  etaleGU_spec_surjective_of_integral (etaleGU_cyc_loc_injective n _ _ (katoCyc_twoM_eq n M))

/-- **U5.** `Spec 𝓞 (Kn n)[1/2] ⟶ Spec 𝓞 ℚ[1/2]` is separated. -/
instance etaleGU_cyc_separated (n : ℕ) :
    IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ))
      (Localization.Away (2 : 𝓞 (Kn n)))))) :=
  inferInstance

/-- **U5.** `Spec 𝓞 (Kn n)[1/(2M)] ⟶ Spec 𝓞 ℚ[1/(2M)]` is separated. -/
instance etaleGU_cyc_separated_full (n M : ℕ) :
    IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap
      (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))))) :=
  inferInstance

end Cyclotomic

end ZInQ.Manuscript.RC.KatoSupport

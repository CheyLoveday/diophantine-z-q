module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechColimitStage

/-! Čech acyclicity of pro-étale inverse images of injective sheaves (Stacks 03Q6, the higher
Čech groups): for `p : Y ⟶ X` with `Y` presented as a cofiltered limit of affine étale
`X`-schemes and `J` injective on `X_et`, the Čech complexes of `p^*J` on finite affine étale
families over affine étale `W → Y` are exact in positive degrees.

Proof: present `W = lim W_k`, descend the family to a stage `j` (`U a ≅ W ×_{W_j} U_{a,j}`), so the
Čech complex is that of `V ↦ (p^*J)(W ×_{W_j} V)` on the family `U_{·,j}` over `W_j`; on affine
`V` this presheaf is the filtered colimit of the presheaves `V ↦ J(W_k ×_{W_j} V)`, which are
injective (direct images of restrictions of `J`), so their Čech complexes are exact. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

/-- The structure map of an étale `W`-scheme, as a map of étale `Y`-schemes. -/
def cechColim_gU {Y : Scheme.{u}} (W : Y.Etale) (V : W.left.Etale) :
    (etalePostcompose W.hom).obj V ⟶ W :=
  MorphismProperty.Over.homMk V.hom rfl

theorem etaleCechAcyclic_inverseImage_of_injective_of {X Y : Scheme.{u}} {p : Y ⟶ X}
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (J : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective J]
    (hinj : ∀ (Z : Scheme.{u}) {ι : Type u} (U : ι → Z.Etale) (P : Z.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
      [Injective P] (n : ℕ), 1 ≤ n → ((cechComplexFunctor U).obj P).ExactAt n)
    (hsheaf : ∀ (Z : Scheme.{u}) (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) [Injective F],
      Injective F.obj)
    (hisoOfIso : ∀ {C : Type (u+1)} [Category.{u} C] [HasFiniteProducts C] {ι : Type u}
      {U U' : ι → C} (_ : ∀ a, U a ≅ U' a) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}),
      Nonempty ((cechComplexFunctor U).obj P ≅ (cechComplexFunctor U').obj P))
    (hcomp : ∀ {C D : Type (u+1)} [Category.{u} C] [HasFiniteProducts C] [Category.{u} D]
      [HasFiniteProducts D] (Φ : C ⥤ D) [PreservesFiniteProducts Φ] {ι : Type u} (U : ι → C)
      (P : Dᵒᵖ ⥤ AddCommGrpCat.{u}),
      Nonempty ((cechComplexFunctor U).obj (Φ.op ⋙ P) ≅
        (cechComplexFunctor (fun a => Φ.obj (U a))).obj P))
    (hcolim : ∀ {C : Type (u+1)} [Category.{u} C] [HasFiniteProducts C] {ι : Type u} [Finite ι]
      (U : ι → C) {K : Type u} [SmallCategory K] [IsFiltered K]
      (Q : K ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{u})) (c : Cocone Q) (_ : IsColimit c) (n : ℕ),
      (∀ k, ((cechComplexFunctor U).obj (Q.obj k)).ExactAt n) →
        ((cechComplexFunctor U).obj c.pt).ExactAt n)
    (hisoMap : ∀ {C : Type (u+1)} [Category.{u} C] [HasFiniteProducts C] {ι : Type u}
      (U : ι → C) {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ P'),
      (∀ (n : ℕ) (k : Fin (n + 1) → ι), IsIso (φ.app (op (∏ᶜ (fun a => U (k a)))))) →
        IsIso ((cechComplexFunctor U).map φ))
    (haff : ∀ {Z : Scheme.{u}} [IsAffine Z] {σ : Type} [Finite σ]
      (V : σ → Z.Etale), (∀ a, IsAffine (V a).left) → IsAffine (∏ᶜ V).left) :
    EtaleCechAcyclic ((etaleInverseImage p).obj J) := by
  classical
  intro W hW ι _ U hU n hn
  obtain ⟨i₀, ⟨PW⟩⟩ := PY.exists_of_isAffine W
  -- descend each member of the family to a stage
  choose j₀ hj₀ using fun a =>
    have : IsAffine ((etalePostcompose W.hom).obj (U a)).left := hU a
    PW.exists_descent (cechColim_gU W (U a))
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j₀)
  have t : ∀ a, j ⟶ j₀ a := fun a => (hj (Finset.mem_image_of_mem _ (Finset.mem_univ a))).some
  choose PU hPU hsq _ using fun a => hj₀ a j (t a)
  let k₀ : Over j := Over.mk (𝟙 j)
  let Uj : ι → (cechColim_Wj PW j).Etale := fun a =>
    MorphismProperty.Over.mk ⊤ ((affineEtaleToScheme X).map ((hPU a).τ.app k₀))
      (inferInstanceAs (Etale ((affineEtaleToScheme X).map ((hPU a).τ.app k₀))))
  have hUj : ∀ a, IsAffine (Uj a).left := fun a =>
    etaleContinuity_isAffine_affineEtaleToScheme_obj _
  let e : ∀ a, U a ≅ (cechColim_b PW j).obj (Uj a) := fun a =>
    MorphismProperty.Over.isoMk (hsq a k₀).isoPullback (hsq a k₀).isoPullback_hom_snd
  let G := (etaleOrdinaryRestriction W.hom AddCommGrpCat.{u}).obj ((etaleInverseImage p).obj J)
  have h1 := hisoOfIso (U' := fun a => (cechColim_b PW j).obj (Uj a)) e G.obj
  have : PreservesFiniteLimits (cechColim_b PW j) :=
    MorphismProperty.Over.instPreservesFiniteLimitsTopPullback (P := @Etale) _
  have h2 := hcomp (cechColim_b PW j) Uj G.obj
  -- the stage presheaves are injective, so their Čech complexes are exact
  let Q := cechColim_Q PW j J
  have hQ : ∀ k, ((cechComplexFunctor Uj).obj (Q.obj k)).ExactAt n := fun k => by
    have : Injective (Q.obj k) := @hsheaf _
      ((etaleDirectImage (cechColim_f PW j k.unop) AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction (cechColim_g PW j k.unop) AddCommGrpCat.{u}).obj J))
      (etaleDirectImage_injective _ _
        (etaleOrdinaryRestriction_injective _ J inferInstance))
    exact hinj _ Uj (Q.obj k) n hn
  have h3 := hcolim Uj Q (colimit.cocone Q) (colimit.isColimit Q) n hQ
  -- comparison with the target presheaf, an isomorphism on the affine Čech terms
  let θ := colimit.desc Q (cechColim_coconeQ PW j J)
  have : IsAffine W.left := hW
  have : IsIso ((cechComplexFunctor Uj).map θ) := hisoMap Uj θ (fun m k => by
    have : IsAffine (∏ᶜ fun a => Uj (k a)).left := haff (fun a => Uj (k a)) (fun a => hUj (k a))
    exact cechColim_isIso_app PW j PY J _)
  exact ((h3.of_iso (asIso ((cechComplexFunctor Uj).map θ))).of_iso h2.some).of_iso h1.some.symm

end ZInQ.Manuscript.RC.KatoSupport

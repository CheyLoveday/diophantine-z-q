module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechDefs

/-! Transfer of Čech acyclicity to the quotient of a short exact sequence (Stacks 03F7, the
transfer step). Let `0 → F₁ → F₂ → F₃ → 0` be a short exact sequence of abelian étale sheaves
on `Y` such that `F₂ → F₃` is surjective on sections over every étale `W → Y` with affine
total space. On a finite family of affine étale `W`-schemes over an affine `W`, the Čech
complexes then form a termwise short exact sequence of cochain complexes: each term is a
finite product of sections over finite fibre products, which have affine total space.
The homology long exact sequence then shows that if `F₁` is Čech acyclic and the Čech
complexes of `F₂` are exact in positive degrees, so are those of `F₃`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- A finite product of short exact sequences of abelian groups is short exact. -/
theorem cechTransfer_pi_shortExact {J : Type u} [Finite J]
    (T : J → ShortComplex AddCommGrpCat.{u}) (hT : ∀ j, (T j).ShortExact) :
    (ShortComplex.mk (Limits.Pi.map (fun j => (T j).f)) (Limits.Pi.map (fun j => (T j).g))
      (Pi.hom_ext _ _ (fun j => by simp))).ShortExact := by
  have : ∀ j, Mono (T j).f := fun j => (hT j).mono_f
  have : ∀ j, Epi (T j).g := fun j => (hT j).epi_g
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  have hj : ∀ j, ∃ y, (T j).f y = Pi.π (fun j => (T j).X₂) j x := by
    intro j
    refine (ShortComplex.ab_exact_iff _).mp (hT j).exact _ ?_
    have h := congrArg (Pi.π (fun j => (T j).X₃) j) hx
    rw [← ConcreteCategory.comp_apply, Pi.map_π, ConcreteCategory.comp_apply] at h
    simpa using h
  choose y hy using hj
  refine ⟨(Concrete.productEquiv _).symm y, ?_⟩
  apply (Concrete.productEquiv _).injective
  funext j
  dsimp
  rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply,
    ← ConcreteCategory.comp_apply, Pi.map_π, ConcreteCategory.comp_apply,
    Concrete.productEquiv_symm_apply_π, hy]

/-- Sections over an étale `Y`-scheme with affine total space turn the short exact sequence
into a short exact sequence of abelian groups: sections are left exact, and surjectivity
holds by hypothesis. -/
theorem cechTransfer_eval_shortExact {Y : Scheme.{u}}
    {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (hsurj : ∀ W : Y.Etale, IsAffine W.left → Function.Surjective (S.g.hom.app (op W)))
    (V : Y.Etale) (hV : IsAffine V.left) :
    (S.map (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj (op V))).ShortExact := by
  have := hS.mono_f
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
  · exact Functor.map_mono (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj (op V)) S.f
  · exact (AddCommGrpCat.epi_iff_surjective _).mpr (hsurj V hV)

theorem etaleCechAcyclic_X₃_of_surjective {Y : Scheme.{u}}
    {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h₁ : EtaleCechAcyclic S.X₁)
    (hsurj : ∀ W : Y.Etale, IsAffine W.left → Function.Surjective (S.g.hom.app (op W)))
    (h₂ : ∀ (W : Y.Etale) {ι : Type u} (U : ι → W.left.Etale) (n : ℕ), 1 ≤ n →
      (etaleCech W U S.X₂).ExactAt n)
    (haff : ∀ {Z : Scheme.{u}} [IsAffine Z] {σ : Type} [Finite σ]
      (V : σ → Z.Etale), (∀ a, IsAffine (V a).left) → IsAffine (∏ᶜ V).left) :
    EtaleCechAcyclic S.X₃ := by
  intro W hW ι _ U hU n hn
  have := hW
  let R := etaleOrdinaryRestriction W.hom AddCommGrpCat.{u}
  let T : ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
    ShortComplex.mk ((cechComplexFunctor U).map (R.map S.f).hom)
      ((cechComplexFunctor U).map (R.map S.g).hom) (by
        refine HomologicalComplex.hom_ext _ _ (fun m => ?_)
        change Limits.Pi.map (fun (i : ToType (SimplexCategory.mk m) → ι) =>
            S.f.hom.app (op ((etalePostcompose W.hom).obj (∏ᶜ (fun a => U (i a)))))) ≫
          Limits.Pi.map (fun (i : ToType (SimplexCategory.mk m) → ι) =>
            S.g.hom.app (op ((etalePostcompose W.hom).obj (∏ᶜ (fun a => U (i a)))))) = 0
        refine Pi.hom_ext _ _ (fun i => ?_)
        have h : S.f.hom.app (op ((etalePostcompose W.hom).obj (∏ᶜ (fun a => U (i a))))) ≫
            S.g.hom.app (op ((etalePostcompose W.hom).obj (∏ᶜ (fun a => U (i a))))) = 0 := by
          change (S.f ≫ S.g).hom.app _ = 0
          rw [S.zero]
          rfl
        simp [h])
  have hT : T.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun m => ?_)
    exact cechTransfer_pi_shortExact
      (fun (i : ToType (SimplexCategory.mk m) → ι) => S.map
        (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙ (evaluation _ AddCommGrpCat.{u}).obj
          (op ((etalePostcompose W.hom).obj (∏ᶜ (fun a => U (i a)))))))
      (fun i => cechTransfer_eval_shortExact hS hsurj _
        (haff (Z := W.left) (fun a => U (i a)) (fun a => hU _)))
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (hT.homology_exact₃ n (n + 1) (by simp)).isZero_of_both_isZero ?_ ?_
  · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (h₂ W U n hn)
  · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
      (h₁ W hW ι U hU (n + 1) (by omega))

end ZInQ.Manuscript.RC.KatoSupport

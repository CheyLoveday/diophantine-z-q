import ZInQKernel.Contrib.OneProof.K16CoeffSheaf

/-! # Exactness of `η_*` on modules unramified on `U` (statement)

Let `U = Spec ℤ[1/(2M)]`, `η : Spec ℚ → U` the generic point, `Qb = AlgebraicClosure ℚ` and
`η_* = coeffFunctor Qb id` (inflation along the identity followed by the Galois-sheaf functor).

* `EtaUnramOutside M N`: the discrete `Gal(Qb/ℚ)`-module `N` is unramified at every closed point of
  `U`. For every prime `p ∤ 2M`, every prime `P` of the integral closure of `ℤ` in `Qb` over `p`
  and every `σ` in the inertia group at `P` (`σ x ≡ x mod P` for all integral `x`), `σ` acts
  trivially on `N`.
* `EtaPushEpiOfUnram M`: for every morphism `f : N ⟶ N'` of such modules that is surjective on
  underlying groups, `η_* f` is an epimorphism of étale sheaves on `U`.

The second is a statement (a `Prop`), not proved here.
-/

open CategoryTheory
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

/-- **Unramified at every closed point of `U = Spec ℤ[1/(2M)]`.** -/
def EtaUnramOutside (M : ℕ) (N : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * M →
    ∀ P : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), P.IsPrime →
      P.comap (algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) = Ideal.span {(p : ℤ)} →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ),
        (∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
          (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ∈ P) →
        (ObjectProperty.FullSubcategory.obj N).ρ σ = 1

/-- **`η_*` takes surjections of modules unramified on `U` to epimorphisms.** -/
def EtaPushEpiOfUnram (M : ℕ) [NeZero M] : Prop :=
  ∀ {N N' : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)} (f : N ⟶ N'),
    Function.Surjective f.hom.hom.hom → EtaUnramOutside M N → EtaUnramOutside M N' →
      Epi ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _)
        continuous_id).map f)

end ZInQ.Contrib.K16CoeffSheaf

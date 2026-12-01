import ZInQKernel.Contrib.OneProof.K16InertiaH1
import ZInQKernel.Contrib.OneProof.TwoAdicInertiaSquareRoots
import ZInQKernel.Contrib.OneProof.TwoAdicInertiaFrobenius

/-!
# K16 lane L4b on the field side

For a field `K` with separable closure `Ω` and `InertiaValuationData K Ω O ϖ` (the inertia
setting of the cd₂(inertia) lane: `Gal(Ω/K)` acts trivially on the residue field of the
Galois-stable valuation ring `O`, `2` is a unit, `ϖ` a uniformizer), the Galois group
`Gal(Ω/K)` (the inertia group) satisfies `HasTwoAdicFrobenius`, and for every 2-primary
module with trivial action `H¹(Gal(Ω/K), M) ≃+ M` by evaluation at a generator `F` of the
maximal pro-2 quotient (`F` negates `√ϖ`).

`hasTwoAdicFrobeniusL4` restates, with the same three-line proof, the theorem
`ZInQ.Contrib.TwoAdicInertia.hasTwoAdicFrobenius` of the cd₂(inertia) lane (file
`TwoAdicInertiaCohomology`): that file also imports the discrete-cohomology engine, which is
not among this lane's inputs, so the wrapper is restated here from the three lemmas it uses
(`exists_kummerFrobenius`, `kummerN_normal`, `kummerN_odd_index`), which are imported from
byte-identical copies.
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.TwoAdicInertia

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {O : ValuationSubring Ω} {ϖ : K}

/-- Restated from the cd₂(inertia) lane (`TwoAdicInertia.hasTwoAdicFrobenius`, same proof):
the Galois group of `Ω/K` satisfies the two-adic Frobenius hypothesis, with `N` the Kummer
subgroup fixing all `2`-power roots of `ϖ` and `F` negating `√ϖ`. -/
theorem hasTwoAdicFrobeniusL4 (h : InertiaValuationData K Ω O ϖ) :
    ∃ (N : Subgroup (Ω ≃ₐ[K] Ω)) (F : Ω ≃ₐ[K] Ω), HasTwoAdicFrobenius N F := by
  have hsc : IsSepClosed Ω := IsSepClosure.sep_closed K
  obtain ⟨F, hF⟩ := exists_kummerFrobenius h
  exact ⟨kummerN K Ω ϖ h.two_ne_zero, F,
    ⟨kummerN_normal h, fun U hU => kummerN_odd_index h U hU, hF⟩⟩

/-- **L4b for the inertia group of a field.** Under `InertiaValuationData`, there is a
topological generator `F` of the maximal pro-2 quotient of `Gal(Ω/K)` such that for every
2-primary `Gal(Ω/K)`-module `M` with trivial action (unramified coefficients),
`H¹(Gal(Ω/K), M) ≃+ M`, `[f] ↦ f(F)`. -/
theorem exists_h1TrivEquiv_galois (h : InertiaValuationData K Ω O ϖ) :
    ∃ (N : Subgroup (Ω ≃ₐ[K] Ω)) (F : Ω ≃ₐ[K] Ω), HasTwoAdicFrobenius N F ∧
      ∀ (M : Type w) [AddCommGroup M] [DistribMulAction (Ω ≃ₐ[K] Ω) M],
        (∀ (g : Ω ≃ₐ[K] Ω) (m : M), g • m = m) → IsTwoPrimary M →
          ∃ e : contH1 (Ω ≃ₐ[K] Ω) M ≃+ M,
            ∀ f : contCocycles1 (Ω ≃ₐ[K] Ω) M, e (QuotientAddGroup.mk f) = (f : _ → M) F := by
  obtain ⟨N, F, hq⟩ := hasTwoAdicFrobeniusL4 h
  refine ⟨N, F, hq, fun M _ _ htriv hM => ⟨h1TrivEquiv hq htriv hM, fun f => ?_⟩⟩
  exact h1TrivEquiv_mk hq htriv hM f

end ZInQ.Contrib.K16LocalCone

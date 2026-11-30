import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Lift
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9CardKill

/-! # KC4b, generic: compatible lifts of `2·v` to the positive complexes along a tower

For a tower `X k` of topological `ℤ`-representations of `G`, a subgroup `H` of order `2`, transition
maps on `H¹(C⁺(X k))` and on `H¹(G, X k)` making lane (c)'s `posToCohomology` natural (the square `hsq`),
and finite `H¹(C⁺(X k))`, every compatible family `v k ∈ H¹(G, X k)` has a compatible family of lifts
`p k ∈ H¹(C⁺(X k))` with `posToCohomology (p k) = 2 • v k` (`exists_compatible_posLifts_two`).

**Sign convention.** Lifts are along `posToCohomology` (`= H(fiberProj)` followed by
`cochainsZHomologyIso`); see `AppEE9Lift`.

**Use.** With `X k = ofDiscreteModule ℤ (G_S) (towM D k)`, `H = H_ℝ`, the transitions induced by `towMu`
(lane (c)'s naturality square), and `v` the KC4a transport of the dyadic-twisted family Kato class, `p` is
a compatible family whose image in `H¹(twoTermComplex Mo.DA)` (lane (c)'s `TowerModel.kerLimEquiv` and the
level quasi-isomorphisms) is `b₀`; then `bΛ := F_E^Λ • b₀`. The `Γ`-direction of (K1) is carried by the
tower: the class enters through Kato's double limit and Shapiro (`katoKOE`, the `ℤ/2^m[G_n]` factor on the
diagonal) in the KC4a transport, not through a `Γ`-coordinate of `katoFamClass`.
-/

noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : ℕ → TopRep.{0} ℤ G)
  (H : Subgroup G) [Fintype H]

/-- **Compatible lifts of `2·v` to the positive complexes.** -/
theorem exists_compatible_posLifts_two (hH : Fintype.card H = 2)
    (tP : ∀ k, (posComplex (X (k + 1)) H).homology ((1 : ℕ) : ℤ) →+ (posComplex (X k) H).homology ((1 : ℕ) : ℤ))
    (tC : ∀ k, (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1 (X (k + 1))) →+
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1 (X k)))
    (hsq : ∀ k a, (posToCohomology (X k) H 1).hom (tP k a) = tC k ((posToCohomology (X (k + 1)) H 1).hom a))
    (hfin : ∀ k, Finite ((posComplex (X k) H).homology ((1 : ℕ) : ℤ)))
    (v : ∀ k, (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1 (X k)))
    (hv : ∀ k, tC k (v (k + 1)) = v k) :
    ∃ p : ∀ k, (posComplex (X k) H).homology ((1 : ℕ) : ℤ),
      (∀ k, tP k (p (k + 1)) = p k) ∧ ∀ k, (posToCohomology (X k) H 1).hom (p k) = (2 : ℤ) • v k := by
  have := hfin
  refine exists_compatible_lifts (fun k => (posToCohomology (X k) H 1).hom.toAddMonoidHom) tP tC hsq
    (fun k => (2 : ℤ) • v k) (fun k => by rw [map_zsmul, hv]) (fun k => ?_)
  obtain ⟨p, hp⟩ := exists_posLift_two (X k) H 1
    (fun z => two_smul_resCohomology_eq_zero (X k) H hH 0 z) (v k)
  exact ⟨p, hp.trans (int_smul_eq_zsmul _ 2 (v k))⟩

end ZInQ.Manuscript.RC.Even.AppE

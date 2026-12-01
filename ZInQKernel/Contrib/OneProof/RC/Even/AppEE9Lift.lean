import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex

/-! # Lifting to the positive complex (KC4b, generic)

For a topological representation `X` of `G` and a subgroup `H` such that `H^q(H, X)` is killed by `2`,
every class `y ∈ H^q(G, X)` has `2y` in the image of `H^q(C⁺) → H^q(G, X)` (`exists_posLift_two`), by the
exact sequence `H^q(C⁺) → H^q(G, X) → H^q(H, X)` (lane (c)'s `exact_posToCohomology_resCohomology`), and
compatible lifts exist in a tower of finite levels (`exists_compatible_lifts`).

**Sign convention.** Lifts are taken along lane (c)'s `posToCohomology` (= `H(fiberProj)` followed by
`cochainsZHomologyIso`), where `fiberProj` is the `(-1)`-shift of Mathlib's cone-triangle map
`(-fst).rightShift`, i.e. minus the naive coordinate projection of the fibre. All squares of this
development (`levQ_coneB`, `posCoindIso_hom_fiberToSource`) are sign-free relative to these maps; never
substitute a coordinatewise projection.
-/

noncomputable section

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

section Lift

variable {R : Type*} [CommRing R] [TopologicalSpace R] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep R G) (H : Subgroup G)

/-- **`2y` lifts to the positive complex** when `H^q(H, X)` is killed by `2`. -/
theorem exists_posLift_two (q : ℕ)
    (h2 : ∀ z : (forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology q (TopRep.res (subgroupInclusion H : H →* G) X)), (2 : R) • z = 0)
    (y : (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology q X)) :
    ∃ p : (posComplex X H).homology q, posToCohomology X H q p = (2 : R) • y := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1 (exact_posToCohomology_resCohomology X H q)
  apply hex
  change resCohomology X H q ((2 : R) • y) = 0
  rw [map_smul]
  exact h2 _

end Lift

section Compatible

/-- **Compatible lifts**: for an inverse system of finite abelian groups `A k` mapping compatibly to `B k`,
a compatible family `y` each of whose terms has a preimage has a compatible family of preimages
(König's lemma, `nonempty_sections_of_finite_inverse_system`). -/
theorem exists_compatible_lifts {A B : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    [∀ k, Finite (A k)] (f : ∀ k, A k →+ B k) (tA : ∀ k, A (k + 1) →+ A k)
    (tB : ∀ k, B (k + 1) →+ B k) (hc : ∀ k a, f k (tA k a) = tB k (f (k + 1) a))
    (y : ∀ k, B k) (hy : ∀ k, tB k (y (k + 1)) = y k) (hs : ∀ k, ∃ a, f k a = y k) :
    ∃ a : ∀ k, A k, (∀ k, tA k (a (k + 1)) = a k) ∧ ∀ k, f k (a k) = y k := by
  let S : ℕ → Type := fun k => {a : A k // f k a = y k}
  let t : ∀ k, S (k + 1) → S k := fun k a => ⟨tA k a.1, by rw [hc, a.2, hy]⟩
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (X := S) fun k => TypeCat.ofHom (t k)
  have hfin : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => Subtype.finite
  have hne : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => by
    obtain ⟨a, ha⟩ := hs j.unop
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨s, hsec⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun k => (s (Opposite.op k)).1, fun k => ?_, fun k => (s (Opposite.op k)).2⟩
  have h := hsec (homOfLE (Nat.le_succ k)).op
  have h' : t k (s (Opposite.op (k + 1))) = s (Opposite.op k) := by
    rw [← h]
    simp only [F, Functor.ofOpSequence_map_homOfLE_succ]
    rfl
  exact congrArg Subtype.val h'

end Compatible

end ZInQ.Manuscript.RC.Even.AppE

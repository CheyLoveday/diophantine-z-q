import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

/-!
# Appendix E: the positive complex with discrete coefficients, and its top-degree vanishing

* `posC S R M`: the fiber of the continuous cochains of `G_S` with coefficients in a discrete
  `R[G_S]`-module `M` to those of the real decomposition group `H_ℝ = HrealS S` (`ℚ` has one real
  place), as a complex of `R`-modules.
* `NSW8610ii S`: **PRINTED** (NSW e-edition 2.3, authors' corrected text; printed-page check
  pending), Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.6.10)(ii),
  p. 489: for a finite `G_S`-module `A` of order in `ℕ(S)` and `i ≥ 3`, restriction
  `H^i(G_S, A) → ⊕_{v ∈ S_ℝ} H^i(k_v, A)` is an isomorphism. Here `k = ℚ` and `2 ∈ S`.
  Readings: (a) `GS S` is `G_{S ∪ {∞}}`; (b) `HrealS S` is the image of `G(ℂ/ℝ)`, which is
  injective since `k_S` is totally imaginary once `S` contains a finite prime (NSW p. 490), and
  `S_ℝ = {∞}` gives one summand; (c) NSW's cohomology and restriction are those of homogeneous
  continuous cochains (NSW I §2), i.e. `continuousCohomology` and `ContinuousCohomology.map` along
  the inclusion; (d) TRANSCRIPTION: the coefficient ring `R` only adds structure, the underlying
  cochains, groups and maps being NSW's.
* `isZero_homology_posC_of_four_le` (PROVED from the leaf): `H^q(C⁺) = 0` for `q ≥ 4`;
  `isZero_homology_posC_three` (PROVED): `H³(C⁺) = 0` once restriction is onto in degree two;
  `isZero_homology_posC_zero` (PROVED): `H⁰(C⁺) = 0`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT

/-- **The positive complex with discrete coefficients**: the fiber of the continuous cochains of
`G_S` with coefficients in `M` to those of the real decomposition group. -/
abbrev posC (S : Finset ℕ) (R : Type) [CommRing R] [TopologicalSpace R] (M : Type)
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M] :
    CochainComplex (ModuleCat R) ℤ :=
  posComplex (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S)

/-- **NSW (8.6.10)(ii)** (PRINTED, NSW e-edition 2.3, authors' corrected text; printed-page check
pending; 2nd ed., p. 489): "For `i ⩾ 3`, the restriction map
`H^i(G_S, A) —∼→ ⊕_{𝔭∈S_ℝ} H^i(k_𝔭, A)` is an isomorphism", for a finite `G_S`-module `A` of order
`#A ∈ ℕ(S)`. Here `k = ℚ` and `2 ∈ S`, so a finite module killed by a power of two has order in
`ℕ(S)`; the sum is over the one real place, whose decomposition group is `HrealS S`; `H^i` is
continuous cohomology with discrete coefficients (smooth action: `ContinuousSMul (GS S) M`). The
coefficient ring `R` only adds structure (TRANSCRIPTION). -/
def NSW8610ii (S : Finset ℕ) : Prop :=
  2 ∈ S → ∀ (R : Type) [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (M : Type)
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
    [ContinuousSMul (GS S) M] [Finite M],
    (∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0) → ∀ i : ℕ, 3 ≤ i →
      Function.Bijective (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) i).hom

section Vanishing

variable {S : Finset ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
  [ContinuousSMul (GS S) M] [Finite M]

/-- **`H^q(C⁺) = 0` for `q ≥ 4`** (PROVED from NSW (8.6.10)(ii)). -/
theorem isZero_homology_posC_of_four_le (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0) {q : ℕ} (hq : 4 ≤ q) :
    IsZero ((posC S R M).homology (q : ℤ)) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hb := fun i (hi : 3 ≤ i) => hN hS R M hM i hi
  have : Epi (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) p) :=
    (ModuleCat.epi_iff_surjective _).mpr (hb p (by omega)).2
  have : Mono (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) (p + 1)) :=
    (ModuleCat.mono_iff_injective _).mpr (hb (p + 1) (by omega)).1
  exact isZero_homology_posComplex_succ _ _ p

/-- **`H³(C⁺) = 0`** (PROVED from NSW (8.6.10)(ii)) when restriction is onto in degree two. -/
theorem isZero_homology_posC_three (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (h2 : Function.Surjective
      (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) 2).hom) :
    IsZero ((posC S R M).homology (3 : ℤ)) := by
  have : Epi (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) 2) :=
    (ModuleCat.epi_iff_surjective _).mpr h2
  have : Mono (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) (2 + 1)) :=
    (ModuleCat.mono_iff_injective _).mpr (hN hS R M hM 3 le_rfl).1
  exact isZero_homology_posComplex_succ _ _ 2

omit [DiscreteTopology R] [ContinuousSMul (GS S) M] [Finite M] in
/-- **`H⁰(C⁺) = 0`** (PROVED): restriction is injective on invariants. -/
theorem isZero_homology_posC_zero : IsZero ((posC S R M).homology (0 : ℤ)) := by
  have h := TauCeti.ContinuousCohomology.mono_res_zero (HrealS S) (TauCeti.ofDiscreteModule R (GS S) M)
  have : Mono (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) 0) := by
    have h2 : Mono ((forget₂ (TopModuleCat R) (ModuleCat R)).map
        (TauCeti.ContinuousCohomology.res (HrealS S) (TauCeti.ofDiscreteModule R (GS S) M) 0)) :=
      inferInstance
    exact h2
  exact isZero_homology_posComplex_zero _ _

/-- **The residual vanishing outside degrees one and two** (PROVED from NSW (8.6.10)(ii)): for a
finite module killed by a power of two whose degree-two restriction is onto (at the residue field
this is the real projection of E7.2 at level zero), `H^q(C⁺) = 0` for `q ∉ {1, 2}`. -/
theorem isZero_homology_posC_of_ne (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (h2 : Function.Surjective
      (resCohomology (TauCeti.ofDiscreteModule R (GS S) M) (HrealS S) 2).hom)
    (q : ℤ) (h1 : q ≠ 1) (h2' : q ≠ 2) : IsZero ((posC S R M).homology q) := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · exact isZero_homology_posComplex_of_neg _ _ hq
  · exact isZero_homology_posC_zero
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = (n : ℤ) := ⟨q.toNat, by omega⟩
    have hn3 : 3 ≤ n := by omega
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · obtain rfl : n = 3 := by omega
      exact isZero_homology_posC_three hN hS hM h2
    · exact isZero_homology_posC_of_four_le hN hS hM h4

end Vanishing

end ZInQ.Manuscript.RC.Even.AppE

end

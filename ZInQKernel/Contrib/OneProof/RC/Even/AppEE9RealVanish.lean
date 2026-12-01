import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex

/-! # Continuous cohomology of a finite group of invertible order vanishes in positive degrees

Let `G` be a finite topological group and `X : TopRep k G` with `#G` a unit in `k`. Then
`H^n_cts(G, X) = 0` for `n ≥ 1` (`isZero_continuousCohomology_of_finite`).

Proof. Mathlib's homogeneous cochains are the invariants of the iterated coinductions
`Y₀ = X`, `Y_{m+1} = C(G, Y_m)` with `d₀ = const`, `(d_{m+1} f)(x) = f − d_m (f x)`. The averaging
map `s f = #G⁻¹ ∑_h f h : Y_{m+1} → Y_m` satisfies `d_m ∘ s + s ∘ d_{m+1} = id` (`avg_spec`) and maps
invariants to invariants (`avg_mem_invariants`), so every cocycle of positive degree is a coboundary.

Consequences for the positive complex `posComplex X H` of a finite subgroup `H ≤ G` of invertible
order (the real place of `G_S`, with `2` invertible):
* `isIso_posToCohomology_of_finite`: `H^q(pos) ≅ H^q(G, X)` for `q ≥ 2`;
* `epi_posToCohomology_one_of_finite`: `H¹(pos) ↠ H¹(G, X)`, with kernel the image of
  `H⁰(H, X)` (`exact_cohomologyToPos_posToCohomology` at `q = 0`, from the skeleton).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ContRepresentation

namespace ZInQ.Manuscript.RC.Even.AppE

section Avg

variable {k : Type*} [CommRing k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Fintype G]

/-- The averaging map `Y_{m+1} = C(G, Y_m) → Y_m`, `f ↦ c • ∑_h f h`. -/
def resAvg (c : k) (X : TopRep k G) (m : ℕ) :
    TopRep.resolutionX X (m + 1) → TopRep.resolutionX X m :=
  fun f => c • ∑ h : G, (f : C(G, TopRep.resolutionX X m)) h

omit [Fintype G] in
theorem realVanish_d_succ_apply (X : TopRep k G) (m : ℕ) (f : TopRep.resolutionX X (m + 1)) (x : G) :
    ((TopRep.d X (m + 1)).hom f : C(G, TopRep.resolutionX X (m + 1))) x =
      f - (TopRep.d X m).hom ((f : C(G, TopRep.resolutionX X m)) x) := by
  rw [TopRep.hom_d_succ]
  rfl

/-- **The contraction identity** `d_m (s f) + s (d_{m+1} f) = f`, for `c · #G = 1`. -/
theorem avg_spec (c : k) (hc : c * (Fintype.card G : k) = 1) (X : TopRep k G) (m : ℕ)
    (f : TopRep.resolutionX X (m + 1)) :
    (TopRep.d X m).hom (resAvg c X m f) + resAvg c X (m + 1) ((TopRep.d X (m + 1)).hom f) = f := by
  unfold resAvg
  rw [Finset.sum_congr rfl (fun x _ => realVanish_d_succ_apply X m f x), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, map_smul, map_sum, smul_sub, add_sub_cancel,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, hc, one_smul]

/-- The averaging map preserves invariants. -/
theorem avg_mem_invariants (c : k) (X : TopRep k G) (m : ℕ) (f : TopRep.resolutionX X (m + 1))
    (hf : f ∈ (TopRep.resolutionX X (m + 1)).ρ.invariants) :
    resAvg c X m f ∈ (TopRep.resolutionX X m).ρ.invariants := by
  intro g
  have hf' : ∀ x, (TopRep.resolutionX X m).ρ g ((f : C(G, TopRep.resolutionX X m)) (g⁻¹ * x)) =
      (f : C(G, TopRep.resolutionX X m)) x := fun x => by
    have := congrArg (fun F : C(G, TopRep.resolutionX X m) => F x) (hf g)
    exact this
  rw [resAvg, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  have := hf' (g * h)
  rw [inv_mul_cancel_left] at this
  exact this

end Avg

section Vanish

variable {k : Type} [CommRing k] [TopologicalSpace k] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The underlying element of a homogeneous cochain of degree `j` (an invariant of `Y_{j+1}`). -/
def cochVal (X : TopRep k G) {j : ℕ} (z : (cochainsN X).X j) : TopRep.resolutionX X (j + 1) :=
  (show (TopRep.resolutionX X (j + 1)).ρ.invariants from z).1

/-- The homogeneous cochain given by an invariant of `Y_{j+1}`. -/
def cochMk (X : TopRep k G) {j : ℕ} (y : TopRep.resolutionX X (j + 1))
    (hy : y ∈ (TopRep.resolutionX X (j + 1)).ρ.invariants) : (cochainsN X).X j :=
  (show (TopRep.resolutionX X (j + 1)).ρ.invariants from ⟨y, hy⟩)

theorem cochVal_d (X : TopRep k G) (j : ℕ) (z : (cochainsN X).X j) :
    cochVal X (((cochainsN X).d j (j + 1)).hom z) = (TopRep.d X (j + 1)).hom (cochVal X z) :=
  TopRep.homogeneousCochains.d_apply X j z

theorem cochVal_mem (X : TopRep k G) {j : ℕ} (z : (cochainsN X).X j) :
    cochVal X z ∈ (TopRep.resolutionX X (j + 1)).ρ.invariants :=
  (show (TopRep.resolutionX X (j + 1)).ρ.invariants from z).2

/-- **Exactness of the homogeneous cochains in positive degrees** for a finite group of invertible
order. -/
theorem cochainsN_exactAt_of_finite [Fintype G] (hG : IsUnit (Fintype.card G : k))
    (X : TopRep k G) (j : ℕ) : (cochainsN X).ExactAt (j + 1) := by
  obtain ⟨u, hu⟩ := hG
  have hc : ((u⁻¹ : kˣ) : k) * (Fintype.card G : k) = 1 := by rw [← hu, Units.inv_mul]
  rw [HomologicalComplex.exactAt_iff' (cochainsN X) j (j + 1) (j + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z hz
  have hz' : (TopRep.d X (j + 2)).hom (cochVal X z) = 0 := by
    rw [← cochVal_d]
    have h0 : ((cochainsN X).d (j + 1) (j + 2)).hom z = 0 := hz
    rw [h0]
    rfl
  refine ⟨cochMk X (resAvg ((u⁻¹ : kˣ) : k) X (j + 1) (cochVal X z))
    (avg_mem_invariants _ X (j + 1) _ (cochVal_mem X z)), ?_⟩
  apply Subtype.ext
  change cochVal X (((cochainsN X).d j (j + 1)).hom _) = cochVal X z
  rw [cochVal_d]
  have h := avg_spec ((u⁻¹ : kˣ) : k) hc X (j + 1) (cochVal X z)
  rw [hz'] at h
  have h0 : resAvg ((u⁻¹ : kˣ) : k) X (j + 1 + 1) 0 = 0 := by simp [resAvg]
  rw [h0, add_zero] at h
  exact h

/-- **`H^n_cts(G, X) = 0` for `n ≥ 1`**, `G` finite of invertible order (on underlying modules). -/
theorem isZero_continuousCohomology_of_finite [Fintype G] (hG : IsUnit (Fintype.card G : k))
    (X : TopRep k G) (j : ℕ) :
    IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology (j + 1) X)) :=
  ((cochainsN_exactAt_of_finite hG X j).isZero_homology).of_iso (cochainsNHomologyIso X (j + 1)).symm

end Vanish

section Pos

variable {k : Type} [CommRing k] [TopologicalSpace k] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G) (H : Subgroup G) [Fintype H]
  (hH : IsUnit (Fintype.card H : k))

include hH in
/-- `H^{j+1}(H, X) = 0` for a finite subgroup of invertible order. -/
theorem isZero_resCohomology_target (j : ℕ) :
    IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj
      (continuousCohomology (j + 1) (TopRep.res (subgroupInclusion H : H →* G) X))) :=
  isZero_continuousCohomology_of_finite hH _ j

include hH in
/-- **`H^{j+2}(pos) ≅ H^{j+2}(G, X)`** for a finite subgroup `H` of invertible order. -/
theorem isIso_posToCohomology_of_finite (j : ℕ) : IsIso (posToCohomology X H (j + 2)) := by
  have hm : Mono (posToCohomology X H (j + 1 + 1)) :=
    (exact_cohomologyToPos_posToCohomology X H (j + 1)).mono_g
      ((isZero_resCohomology_target X H hH j).eq_of_src _ _)
  have he : Epi (posToCohomology X H (j + 2)) :=
    (exact_posToCohomology_resCohomology X H (j + 2)).epi_f
      ((isZero_resCohomology_target X H hH (j + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

include hH in
/-- **`H¹(pos) ↠ H¹(G, X)`** for a finite subgroup `H` of invertible order; its kernel is the image
of `H⁰(H, X)` (`exact_cohomologyToPos_posToCohomology X H 0`). -/
theorem epi_posToCohomology_one_of_finite : Epi (posToCohomology X H 1) :=
  (exact_posToCohomology_resCohomology X H 1).epi_f
    ((isZero_resCohomology_target X H hH 0).eq_of_tgt _ _)

end Pos

end ZInQ.Manuscript.RC.Even.AppE

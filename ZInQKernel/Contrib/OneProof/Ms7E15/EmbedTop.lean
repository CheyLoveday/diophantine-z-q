import ZInQKernel.Contrib.TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# The completed inclusion of adic completions is a closed embedding

For a height-one prime `w` of `B` lying over the height-one prime `v` of `R`, the continuous ring
homomorphism `adicCompletionExtension K L v w : K_v →+* L_w` is a closed embedding. The valuation
of `L_w` pulled back along it is a power of the valuation of `K_v`, so neighbourhoods of zero
correspond; as an additive group homomorphism it is therefore uniformly inducing, and its range
is complete, hence closed.
-/

namespace ZInQ.Contrib.OneProof.Ms7E15

open IsDedekindDomain Filter Topology

section Generic

variable {S : Type*} [Ring S] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued S Γ₀]

/-- An open ball around zero of nonzero radius `Valued.v a` is a neighbourhood of zero. -/
theorem ball_mem_nhds_zero_of_ne_zero (a : S) (ha : Valued.v a ≠ 0) :
    {x : S | Valued.v x < Valued.v a} ∈ 𝓝 (0 : S) := by
  have hset : {x : S | Valued.v x < Valued.v a} =
      {x : S | Valued.v.restrict x < Valued.v.restrict a} := by
    ext x
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff]
  rw [hset]
  refine (Valued.isOpen_ball S (Valued.v.restrict a)).mem_nhds ?_
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff, map_zero]
  exact zero_lt_iff.mpr ha

/-- Every neighbourhood of zero contains an open ball of some nonzero radius. -/
theorem exists_ball_subset_of_mem_nhds_zero {s : Set S} (hs : s ∈ 𝓝 (0 : S)) :
    ∃ g : Γ₀, g ≠ 0 ∧ {x : S | Valued.v x < g} ⊆ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  have hmono := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
    (f := ((Valued.v : Valuation S Γ₀) : S →*₀ Γ₀))
  refine ⟨MonoidWithZeroHom.ValueGroup₀.embedding (γ : (Valued.v : Valuation S Γ₀).ValueGroup₀),
    ?_, ?_⟩
  · have h0 : (0 : (Valued.v : Valuation S Γ₀).ValueGroup₀) <
        (γ : (Valued.v : Valuation S Γ₀).ValueGroup₀) := zero_lt_iff.mpr γ.ne_zero
    have h1 := hmono h0
    rw [map_zero] at h1
    exact ne_of_gt h1
  · intro x hx
    apply hγ
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [← Valuation.embedding_restrict] at hx
    exact hmono.lt_iff_lt.mp hx

end Generic

section Extension

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
    (L : Type*) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Algebra B L]
    [IsFractionRing B L] [IsScalarTower R B L] (v : HeightOneSpectrum R)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

/-- Pulling back the neighbourhoods of zero of `L_w` along the completed inclusion gives exactly
the neighbourhoods of zero of `K_v`. -/
theorem comap_nhds_zero_adicCompletionExtension :
    comap (HeightOneSpectrum.adicCompletionExtension K L v w) (𝓝 0) = 𝓝 0 := by
  set e := HeightOneSpectrum.adicCompletionExtension K L v w with he
  apply le_antisymm
  · intro s hs
    obtain ⟨g, hg0, hsub⟩ := exists_ball_subset_of_mem_nhds_zero hs
    obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v g
    rw [Filter.mem_comap]
    refine ⟨{y | Valued.v y < Valued.v (e a)}, ball_mem_nhds_zero_of_ne_zero (e a) ?_, ?_⟩
    · rw [he, HeightOneSpectrum.valued_adicCompletionExtension, ha]
      exact pow_ne_zero _ hg0
    · intro x hx
      apply hsub
      rw [Set.mem_preimage, Set.mem_ofPred_eq, he,
        HeightOneSpectrum.valued_adicCompletionExtension,
        HeightOneSpectrum.valued_adicCompletionExtension, ha] at hx
      rw [Set.mem_ofPred_eq]
      by_contra hle
      exact absurd hx (not_lt.mpr (pow_le_pow_left' (not_lt.mp hle) _))
  · have h := (HeightOneSpectrum.continuous_adicCompletionExtension K L v w).tendsto 0
    rw [map_zero] at h
    exact tendsto_iff_comap.mp h

/-- The completed inclusion is uniformly inducing. -/
theorem isUniformInducing_adicCompletionExtension :
    IsUniformInducing (HeightOneSpectrum.adicCompletionExtension K L v w) := by
  constructor
  rw [uniformity_eq_comap_nhds_zero (w.adicCompletion L),
    uniformity_eq_comap_nhds_zero (v.adicCompletion K), Filter.comap_comap,
    ← comap_nhds_zero_adicCompletionExtension K L v w, Filter.comap_comap]
  congr 1
  funext p
  exact (map_sub _ _ _).symm

/-- The completed inclusion is inducing. -/
theorem isInducing_adicCompletionExtension :
    IsInducing (HeightOneSpectrum.adicCompletionExtension K L v w) :=
  (isUniformInducing_adicCompletionExtension K L v w).isInducing

/-- The range of the completed inclusion is closed. -/
theorem isClosed_range_adicCompletionExtension :
    IsClosed (Set.range (HeightOneSpectrum.adicCompletionExtension K L v w)) :=
  (isUniformInducing_adicCompletionExtension K L v w).isComplete_range.isClosed

/-- The completed inclusion `K_v →+* L_w` is a closed embedding. -/
theorem isClosedEmbedding_adicCompletionExtension :
    Topology.IsClosedEmbedding (HeightOneSpectrum.adicCompletionExtension K L v w) :=
  ⟨⟨isInducing_adicCompletionExtension K L v w,
    (HeightOneSpectrum.adicCompletionExtension K L v w).injective⟩,
    isClosed_range_adicCompletionExtension K L v w⟩

end Extension

end ZInQ.Contrib.OneProof.Ms7E15

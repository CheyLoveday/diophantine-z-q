import ZInQKernel.Contrib.OneProof.RC.Even.AppEResCount

/-!
# E7 at `n = 0`: restriction from `G_S` to `⟨c⟩` (complex conjugation itself) is onto

At `n = 0` the real place of `K_0 = ℚ` is complex conjugation `c = conjE7 S`. The restriction maps
`H^i(G_S, 𝔽₂) → H^i(⟨c⟩, 𝔽₂)` (`i = 1, 2`) are onto. No cited input is needed. The character
`χ(σ) = [σ(ζ₄) ≠ ζ₄]` of `ℚ(i)/ℚ` (`chiZ1`) is a continuous homomorphism `G_S → 𝔽₂` with
`χ(c) = 1` (`chiE7_conj`). So the restriction of `[χ]` to `⟨c⟩`, and that of its cup square `[χ ∪ χ]`,
are the nonzero elements of `H^i(⟨c⟩, 𝔽₂) ≅ 𝔽₂`.

The statements are on Mathlib's `continuousCohomology`, for the restriction
`ContinuousCohomology.map φ (𝟙 _)` along `φ = subgroupSubtype ⟨c⟩` of
`F2E7 (GS S) = TauCeti.ofDiscreteModule (ZMod 2) (GS S) (ZMod 2)` (`E7_1_zero`, `E7_2_zero`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT TauCeti.ContCohomology CategoryTheory IntermediateField

attribute [local instance] trivZ2 continuousSMul_trivZ2 smulCommClass_trivZ2 GS_t2Space
  discreteTopology_F2E7

set_option synthInstance.maxHeartbeats 400000

theorem F2E7_eq (H : Type) [Group H] : F2E7 H = TauCeti.ofDiscreteModule (ZMod 2) H (ZMod 2) := rfl

section Character

variable {S : Finset ℕ} (h2 : 2 ∈ S)

theorem zetaE7_two_sq : zetaE7 h2 2 ^ 2 = -1 := by
  rw [zetaE7_succ_sq h2 1]
  exact (zetaE7_isPrimitiveRoot h2 1).eq_neg_one_of_two_right

theorem gal_zetaE7_two (σ : GS S) : σ (zetaE7 h2 2) = zetaE7 h2 2 ∨ σ (zetaE7 h2 2) = -zetaE7 h2 2 := by
  have h : (σ (zetaE7 h2 2) - zetaE7 h2 2) * (σ (zetaE7 h2 2) + zetaE7 h2 2) = 0 := by
    have hs : σ (zetaE7 h2 2) ^ 2 = -1 := by rw [← map_pow, zetaE7_two_sq, map_neg, map_one]
    linear_combination hs - zetaE7_two_sq h2
  rcases mul_eq_zero.1 h with h' | h'
  · exact Or.inl (sub_eq_zero.1 h')
  · exact Or.inr (eq_neg_of_add_eq_zero_left h')

theorem neg_zetaE7_two_ne : -zetaE7 h2 2 ≠ zetaE7 h2 2 := by
  intro h
  have h2z : (2 : KS S) * zetaE7 h2 2 = 0 := by linear_combination -h
  exact zetaE7_ne_zero h2 2 ((mul_eq_zero.1 h2z).resolve_left two_ne_zero)

/-- **The character of `ℚ(i)/ℚ`**: `χ(σ) = [σ(ζ₄) ≠ ζ₄]`. -/
def chiE7 (σ : GS S) : ZMod 2 := by
  classical
  exact if σ (zetaE7 h2 2) = zetaE7 h2 2 then 0 else 1

theorem chiE7_of_fix {σ : GS S} (hσ : σ (zetaE7 h2 2) = zetaE7 h2 2) : chiE7 h2 σ = 0 := by
  unfold chiE7
  exact ite_eq_left hσ

theorem chiE7_of_neg {σ : GS S} (hσ : σ (zetaE7 h2 2) = -zetaE7 h2 2) : chiE7 h2 σ = 1 := by
  unfold chiE7
  exact ite_eq_right (by rw [hσ]; exact neg_zetaE7_two_ne h2)

theorem chiE7_mul (σ τ : GS S) : chiE7 h2 (σ * τ) = chiE7 h2 τ + chiE7 h2 σ := by
  have hmul : (σ * τ) (zetaE7 h2 2) = σ (τ (zetaE7 h2 2)) := rfl
  rcases gal_zetaE7_two h2 τ with hτ | hτ <;> rcases gal_zetaE7_two h2 σ with hσ | hσ
  · rw [chiE7_of_fix h2 (by rw [hmul, hτ, hσ]), chiE7_of_fix h2 hτ, chiE7_of_fix h2 hσ, add_zero]
  · rw [chiE7_of_neg h2 (by rw [hmul, hτ, hσ]), chiE7_of_fix h2 hτ, chiE7_of_neg h2 hσ, zero_add]
  · rw [chiE7_of_neg h2 (by rw [hmul, hτ, map_neg, hσ]), chiE7_of_neg h2 hτ,
      chiE7_of_fix h2 hσ, add_zero]
  · rw [chiE7_of_fix h2 (by rw [hmul, hτ, map_neg, hσ, neg_neg]), chiE7_of_neg h2 hτ,
      chiE7_of_neg h2 hσ, zmod_two_add_self]

theorem isOpen_stabilizer_zetaE7 :
    IsOpen (MulAction.stabilizer (GS S) (zetaE7 h2 2) : Set (GS S)) := by
  have hfd : FiniteDimensional ℚ ℚ⟮zetaE7 h2 2⟯ := adjoin.finiteDimensional (isIntegral_KS_elt _)
  refine Subgroup.isOpen_mono (H₁ := ℚ⟮zetaE7 h2 2⟯.fixingSubgroup) ?_ (fixingSubgroup_isOpen _)
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff]
  exact (mem_fixingSubgroup_iff _ σ).1 hσ _ (mem_adjoin_simple_self ℚ _)

theorem continuous_chiE7 : Continuous (chiE7 h2) := by
  rw [continuous_discrete_rng]
  have hU := isOpen_stabilizer_zetaE7 h2
  have hpre0 : chiE7 h2 ⁻¹' {0} = (MulAction.stabilizer (GS S) (zetaE7 h2 2) : Set (GS S)) := by
    ext σ
    rw [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    rcases gal_zetaE7_two h2 σ with hσ | hσ
    · exact ⟨fun _ => hσ, fun _ => chiE7_of_fix h2 hσ⟩
    · rw [chiE7_of_neg h2 hσ]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd (hσ.symm.trans h) (neg_zetaE7_two_ne h2)⟩
  intro b
  rcases zmod_two_cases b with rfl | rfl
  · rw [hpre0]
    exact hU
  · have hpre1 : chiE7 h2 ⁻¹' {1} = (chiE7 h2 ⁻¹' {0})ᶜ := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      rcases zmod_two_cases (chiE7 h2 σ) with h | h <;> rw [h] <;> decide
    rw [hpre1, hpre0]
    exact (Subgroup.isClosed_of_isOpen _ hU).isOpen_compl

/-- `χ` as a continuous `1`-cocycle. -/
def chiZ1 : Z1 (GS S) (ZMod 2) :=
  ⟨chiE7 h2, mem_Z1_iff.2 ⟨continuous_chiE7 h2, fun σ τ => chiE7_mul h2 σ τ⟩⟩

theorem chiE7_conj : chiE7 h2 (conjE7 S) = 1 := by
  refine chiE7_of_neg h2 ?_
  rw [conjE7_zetaE7]
  have hsq := zetaE7_two_sq h2
  exact inv_eq_of_mul_eq_one_right (by linear_combination -hsq)

end Character

section Restriction

variable {S : Finset ℕ}

theorem conjE7_sq : conjE7 S ^ 2 = 1 := by rw [sq, conjE7_mul_self]

theorem conjE7_ne_one (h2 : 2 ∈ S) : conjE7 S ≠ 1 := locMapR_conj_ne_one S h2

theorem compactSpace_GS : CompactSpace (GS S) := inferInstance

theorem locallyCompactSpace_GS : LocallyCompactSpace (GS S) := inferInstance

attribute [local instance] locallyCompactSpace_GS

/-- `φ`: the inclusion of `⟨c⟩` into `G_S`. -/
abbrev phiC (S : Finset ℕ) : Subgroup.zpowers (conjE7 S) →ₜ* GS S :=
  TauCeti.ContinuousMonoidHom.subgroupSubtype (Subgroup.zpowers (conjE7 S))

/-- The restriction of `F2E7 (GS S)` to `⟨c⟩`. -/
abbrev resF2 (S : Finset ℕ) : TopRep (ZMod 2) (Subgroup.zpowers (conjE7 S)) :=
  TopRep.res ((phiC S : Subgroup.zpowers (conjE7 S) →ₜ* GS S) :
    Subgroup.zpowers (conjE7 S) →* GS S) (F2E7 (GS S))

theorem discreteTopology_resF2 (S : Finset ℕ) : DiscreteTopology (resF2 S) :=
  inferInstanceAs (DiscreteTopology (ZMod 2))

attribute [local instance high] TopRep.distribMulAction

theorem continuousSMul_resF2 (S : Finset ℕ) :
    ContinuousSMul (Subgroup.zpowers (conjE7 S)) (resF2 S) := ⟨continuous_snd⟩

attribute [local instance] discreteTopology_resF2 continuousSMul_resF2 continuousSMul_F2E7

theorem locallyCompactSpace_zpowers_conj :
    LocallyCompactSpace (Subgroup.zpowers (conjE7 S)) := by
  have := discreteTopology_zpowers (conjE7_sq (S := S))
  infer_instance

/-- The explicit `H¹` of `⟨c⟩` for the two (equal) trivial actions. -/
def cfR1 (S : Finset ℕ) : H1 (Subgroup.zpowers (conjE7 S)) (ZMod 2) ≃+
    H1 (Subgroup.zpowers (conjE7 S)) (resF2 S) :=
  @explicitCoeff1Equiv (Subgroup.zpowers (conjE7 S)) _ _ (ZMod 2) _ _ _ _ _ (resF2 S) _ _ _
    (TopRep.distribMulAction (resF2 S)) (continuousSMul_resF2 S) (AddEquiv.refl (ZMod 2))
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ => rfl

/-- The explicit `H²` of `⟨c⟩` for the two (equal) trivial actions. -/
def cfR2 (S : Finset ℕ) : H2 (Subgroup.zpowers (conjE7 S)) (ZMod 2) ≃+
    H2 (Subgroup.zpowers (conjE7 S)) (resF2 S) :=
  @explicitCoeff2Equiv (Subgroup.zpowers (conjE7 S)) _ _ (ZMod 2) _ _ _ _ _ _ (resF2 S) _ _ _
    (TopRep.distribMulAction (resF2 S)) (continuousSMul_resF2 S) (AddEquiv.refl (ZMod 2))
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ => rfl

set_option maxHeartbeats 800000 in
theorem map_h1Bridge_GS (x : H1 (GS S) (ZMod 2)) :
    ContinuousCohomology.map (phiC S) (𝟙 (resF2 S)) 1 (h1Bridge (GS S) x) =
      TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete (resF2 S)
        (cfR1 S (explicitRes1 (GS S) (ZMod 2) (Subgroup.zpowers (conjE7 S)) x)) := by
  rw [h1Bridge_apply, TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_map (F2E7 (GS S))
    (resF2 S) (phiC S) (𝟙 (resF2 S)) (AddMonoidHom.id (ZMod 2)) (fun _ => rfl) (fun _ _ => rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H c => rfl

set_option maxHeartbeats 800000 in
theorem map_h2Bridge_GS [LocallyCompactSpace (Subgroup.zpowers (conjE7 S))]
    (x : H2 (GS S) (ZMod 2)) :
    ContinuousCohomology.map (phiC S) (𝟙 (resF2 S)) 2 (h2Bridge (GS S) x) =
      TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete (resF2 S)
        (cfR2 S (explicitRes2 (GS S) (ZMod 2) (Subgroup.zpowers (conjE7 S)) x)) := by
  rw [h2Bridge_apply, TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map (F2E7 (GS S))
    (resF2 S) (phiC S) (𝟙 (resF2 S)) (AddMonoidHom.id (ZMod 2)) (fun _ => rfl) (fun _ _ => rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H c => rfl

/-- **`H¹(G_S, 𝔽₂) → H¹(⟨c⟩, 𝔽₂)` is onto**, for complex conjugation `c = conjE7 S` itself. -/
theorem E7_1_zero (h2 : 2 ∈ S) :
    Function.Surjective (ContinuousCohomology.map (phiC S) (𝟙 (resF2 S)) 1) := by
  intro z
  set w := (cfR1 S).symm
    ((TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete (resF2 S)).symm z) with hw
  have hz : z = TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete (resF2 S) (cfR1 S w) := by
    rw [hw, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rcases zmod_two_cases (h1C (conjE7_sq (S := S)) (conjE7_ne_one h2) w) with h0 | h1
  · have hw0 : w = 0 := (h1C (conjE7_sq (S := S)) (conjE7_ne_one h2)).injective
      (by rw [h0, map_zero])
    exact ⟨0, by rw [map_zero, hz, hw0, map_zero, map_zero]⟩
  · have hw1 : w = explicitRes1 (GS S) (ZMod 2) (Subgroup.zpowers (conjE7 S))
        ((chiZ1 h2 : Z1 (GS S) (ZMod 2)) : H1 (GS S) (ZMod 2)) :=
      (h1C (conjE7_sq (S := S)) (conjE7_ne_one h2)).injective (by
        rw [h1, h1C_res]
        exact (chiE7_conj h2).symm)
    exact ⟨h1Bridge (GS S) ((chiZ1 h2 : Z1 (GS S) (ZMod 2)) : H1 (GS S) (ZMod 2)), by
      rw [map_h1Bridge_GS, ← hw1, hz]⟩

/-- **`H²(G_S, 𝔽₂) → H²(⟨c⟩, 𝔽₂)` is onto**, for complex conjugation `c = conjE7 S` itself, by
the cup square of `χ`. -/
theorem E7_2_zero (h2 : 2 ∈ S) :
    Function.Surjective (ContinuousCohomology.map (phiC S) (𝟙 (resF2 S)) 2) := by
  have := locallyCompactSpace_zpowers_conj (S := S)
  intro z
  set w := (cfR2 S).symm
    ((TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete (resF2 S)).symm z) with hw
  have hz : z = TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete (resF2 S) (cfR2 S w) := by
    rw [hw, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rcases zmod_two_cases (h2C (conjE7_sq (S := S)) (conjE7_ne_one h2) w) with h0 | h1
  · have hw0 : w = 0 := (h2C (conjE7_sq (S := S)) (conjE7_ne_one h2)).injective
      (by rw [h0, map_zero])
    exact ⟨0, by rw [map_zero, hz, hw0, map_zero, map_zero]⟩
  · have hw1 : w = explicitRes2 (GS S) (ZMod 2) (Subgroup.zpowers (conjE7 S))
        (sqZ2 (chiZ1 h2) : H2 (GS S) (ZMod 2)) :=
      (h2C (conjE7_sq (S := S)) (conjE7_ne_one h2)).injective (by
        rw [h1, h2C_apply, h2C_res_sqZ2]
        exact (chiE7_conj h2).symm)
    exact ⟨h2Bridge (GS S) (sqZ2 (chiZ1 h2) : H2 (GS S) (ZMod 2)), by
      rw [map_h2Bridge_GS, ← hw1, hz]⟩

end Restriction

end ZInQ.Manuscript.RC.Even.E7

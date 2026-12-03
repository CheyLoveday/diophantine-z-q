import ZInQKernel.Contrib.EisensteinWt2.Series
import ZInQKernel.Contrib.EisensteinWt2.CharSpan

/-!
# The weight-two Eisenstein basis

The four statements of Diamond–Shurman's Theorem 4.6.2 in weight two, in coefficient form at the
positive indices, for the index data `EisKeyW N χ` and the sequences `keySeq k`:

1. each sequence is the positive `q`-coefficient sequence of a modular form of weight two for
   `Γ₁(N)` with character `χ`;
2. the sequences are linearly independent;
3. a cusp form whose positive coefficients lie in their span has zero positive coefficients;
4. every modular form of weight two for `Γ₁(N)` with character `χ` has positive coefficients equal to
   those of a cusp form with character `χ` plus an element of their span.
-/

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix
open scoped MatrixGroups

namespace ZInQ.Contrib.EisensteinWt2

/-- The positive `q`-coefficients of a function of period one. -/
def posCoeff (f : ℍ → ℂ) : {n : ℕ // n ≠ 0} → ℂ :=
  posSeq (fun n => PowerSeries.coeff n (qExpansion 1 f))

/-- **The weight-two Eisenstein basis.** -/
theorem eisensteinBasis_wt2 (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    (∀ k : EisKeyW N χ, ∃ F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2,
      CharLaw χ F ∧ posCoeff F = posSeq (keySeq k)) ∧
    LinearIndependent ℂ (fun k : EisKeyW N χ => posSeq (keySeq k)) ∧
    (∀ g : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2,
      posCoeff g ∈ eisSpan N χ → posCoeff g = 0) ∧
    (∀ F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2, CharLaw χ F →
      ∃ g : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2, CharLaw χ g ∧
        posCoeff F - posCoeff g ∈ eisSpan N χ) := by
  refine ⟨?_, linearIndependent_posSeq_keySeq, fun g hg => posSeq_coeff_eq_zero g hg,
    fun F hF => exists_cuspForm_sub_mem_eisSpan χ F hF⟩
  intro k
  rcases k with i | t
  · obtain ⟨F, hlaw, hcoeff⟩ := exists_eisensteinChar i.ψ i.φ i.primψ i.primφ i.hu i.hv i.ht
      i.hdiv i.parity i.nontrivial
    refine ⟨F, fun γ hγ z => ?_, ?_⟩
    · rw [hlaw γ hγ z, i.char]
      rfl
    · funext n
      exact hcoeff n.1 n.2
  · obtain ⟨F, hlaw, hcoeff⟩ := exists_eisensteinTriv t.2.1 t.2.2.1
    refine ⟨F, fun γ hγ z => ?_, ?_⟩
    · rw [hlaw γ hγ z, t.2.2.2]
      rfl
    · funext n
      exact hcoeff n.1 n.2

end ZInQ.Contrib.EisensteinWt2

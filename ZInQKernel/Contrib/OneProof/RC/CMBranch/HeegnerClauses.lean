import ZInQKernel.Contrib.OneProof.RC.CMField2.HeegnerLattice

/-! The three top-level clauses of the Heegner-form predicate that main's lattice lemmas read. -/

open ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

/-- Positivity of `A`, divisibility of `A` by the level, and the discriminant: the three top-level
clauses that main's `heegner_middle_coprime` and `heegner_scaled_form` read by the same projections. -/
theorem isHeegnerForm_clauses {N : ℕ} {d A B C : ℤ} (h : IsHeegnerForm N d A B C) :
    0 < A ∧ (N : ℤ) ∣ A ∧ B ^ 2 - 4 * A * C = d :=
  ⟨h.1, h.2.1, by linear_combination h.2.2.1⟩

end ZInQ.Manuscript.RC.CMBranch

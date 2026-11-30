import ZInQKernel.Contrib.OneProof.RC.Even.AppEResLeaves

/-!
# Appendix E, version 2.14.1: NSW (8.3.4) with its hypothesis

`NSW834G S` is the row of record for NSW (8.3.4) from App E version 2.14.1 on. It carries the
hypothesis of the printed proposition, `n ∈ ℕ(S)` at `n = 2`, which for `k = ℚ` is `2 ∈ S`.

It supersedes the version 2.14 binder predicate `NSW834` (`AppEResLeaves`), which states the
conclusion without the hypothesis. That predicate is false for every `S` with `2 ∉ S`: for `S = ∅`,
`K_∅ = ℚ` (no extension of `ℚ` is unramified at every prime), `𝒪_∅ = ℤ`, and the unit `-1` is not a
square; for `S = {3}`, `ℚ(i)` is ramified at `2`, so `i ∉ K_S` and again `-1` is not a square of a
unit. The version 2.14 headline instantiates `NSW834` only at `S = k16S (ellFamilyM ℓ fam)`, which
contains `2` (`AppE.two_mem_ellS`), so `NSW834` at those sets is exactly `NSW834G`
(`nsw834_of_nsw834G`). The version 2.14 file is unchanged.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain

attribute [local instance] numberField_KE7 algZS msAction msTop discreteTopology_MS

/-- **NSW (8.3.4), at `k = ℚ`, `n = 2`, with its hypothesis** (cited; row of record from App E
version 2.14.1).

PRINTED (NSW e-edition 2.3, authors' corrected text), NSW 2nd ed., §8.3 (the item numbered (8.3.4)
in the authors' electronic edition 2.3), p. 453: "(8.3.4) Proposition. If n ∈ ℕ(S), then
μ_n ⊆ k_S and the group of units 𝒪_S^× of 𝒪_S is n-divisible, i.e. the map 𝒪_S^× —n→ 𝒪_S^×,
ε ↦ εⁿ, is surjective." Standing setting of §8.3, p. 452: `S` is a nonempty set of primes of `k`
containing the infinite primes, and "ℕ(S) = {n ∈ ℕ | n ∈ O_{k,S}^×}. If k is a number field, then
these are the natural numbers such that v_𝔭(n) = 0 for all 𝔭 ∉ S." Section inferred from
(8.3.11)/(8.3.20); item number unconfirmed in print.

Here `k = ℚ`, the finite set `S` of rational primes is read as `S ∪ {∞}` (so `S` is nonempty and
contains the infinite prime), `n = 2`, and `2 ∈ ℕ(S)` is the hypothesis `2 ∈ S`; `k_S = K_S` and
`𝒪_S = OS S` (reading 1 of `AppEResLeaves`). Only the surjectivity is stated. -/
def NSW834G (S : Finset ℕ) : Prop :=
  2 ∈ S → ∀ u : (OS S)ˣ, ∃ v : (OS S)ˣ, v ^ 2 = u

/-- The version 2.14 predicate implies the guarded row (the guard only weakens it). -/
theorem nsw834G_of_nsw834 {S : Finset ℕ} (h : NSW834 S) : NSW834G S :=
  fun _ => h

/-- At `2 ∈ S` the guarded row gives the version 2.14 predicate. -/
theorem nsw834_of_nsw834G {S : Finset ℕ} (h2 : 2 ∈ S) (h : NSW834G S) : NSW834 S :=
  h h2

/-- The guarded row and the version 2.14 predicate agree at every `S` containing `2`. -/
theorem nsw834G_iff_nsw834 {S : Finset ℕ} (h2 : 2 ∈ S) : NSW834G S ↔ NSW834 S :=
  ⟨nsw834_of_nsw834G h2, nsw834G_of_nsw834⟩

end ZInQ.Manuscript.RC.Even.E7

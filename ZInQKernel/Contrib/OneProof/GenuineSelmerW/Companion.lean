import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Leaves

/-!
# The companion facts as the conjuncts of the companion fact

Manuscript `diophantine_zq.tex`, tex 2595–2603 (the final companion `k`).

`PostLeavesGW.facts : CompanionFacts W` lists five properties of `k` (`k < 0`, squarefree,
`k ≡ 1 mod 4`, the primes of `k` lie in `S`, `k` is a unit square at the primes of `2N`). Each is a
conjunct of `CompanionFact D` and of the companion leaf in the branch `¬ OddEmptyUnit`:

* **`companionFacts_of_companionFact`** (PROVED): `CompanionFact D → CompanionFacts D`;
* **`companionFacts_of_companionLeaf`** (PROVED): `CompanionLeaf W → ¬ W.OddEmptyUnit →
  CompanionFacts W`;
* `companionFacts_eq` (PROVED): any two proofs agree (`CompanionFacts` is a proposition), so the
  field `facts` carries no choice.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Manuscript.RC.CalibrationLeaf (CompanionFacts)

/-- **The companion facts are conjuncts of the companion fact** (tex 2595–2603). PROVED. -/
theorem companionFacts_of_companionFact {ℓ : ℕ} {D : RCData ℓ} (h : CompanionFact D) :
    CompanionFacts D :=
  ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **The companion facts are conjuncts of the companion leaf in Branch 2** (tex 2595–2603).
PROVED. -/
theorem companionFacts_of_companionLeaf {ℓ : ℕ} {W : WData ℓ} (h : CompanionLeaf W)
    (hodd : ¬ W.OddEmptyUnit) : CompanionFacts W.toRCData :=
  let h' := h hodd
  ⟨h'.1, h'.2.1, h'.2.2.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.2.1⟩

/-- Any two proofs of the companion facts agree. PROVED. -/
theorem companionFacts_eq {ℓ : ℕ} {D : RCData ℓ} (h h' : CompanionFacts D) : h = h' := rfl

end ZInQ.Contrib.OneProof.GenuineSelmerW

import ZInQKernel.Contrib.OneProof.Eq35Leaf.Pinned
import ZInQKernel.Contrib.OneProof.PrimRegular.Unconditional

/-!
**Theorem 5.3: the faithful-pin regularity gives the regularity of the current (3.5) leaf**

PROVED:

* `regularityInputsHPK_of_ILP`: `RegularityInputsILP ℓ h k u ⟹ RegularityInputsHPK u`. The
  faithful pin gives `u ∈ Λ[1/2]` (`RegularityInputsILP.mem_lambdaHalf`, through the model-level
  inputs `RegularityInputsILP.toMdl` and `RegularityInputsMdl.mem_lambdaHalf`), and
  `u ∈ Λ[1/2]` gives `RegularityInputsHPK u` (`regularityInputsHPK_iff`, unconditional).
* `Eq35InputsPinned.toR`: the pinned (3.5) leaf with the faithful-pin regularity alone implies
  the current leaf type `Eq35InputsGenuineABoundedR W` (through `Eq35InputsPinnedWith.mono` and
  `Eq35InputsPinnedWith.toR`).
* `Eq35InputsPinned.toBoth`: the pinned leaf implies the pinned leaf with both regularity
  predicates, so the two forms are equivalent (`Eq35InputsPinnedBoth.toPinned`).

**Scope.** The implication passes through `Λ[1/2]`: the regularity predicate of the current leaf
is, as a type, exactly `u ∈ Λ[1/2]` (`regularityInputsHPK_iff`). So the bridge carries no
switching content beyond `u ∈ Λ[1/2]`; it only removes the type mismatch between the pinned leaf
and the current leaf.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Wiring.Eq35Leaf

open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac)

variable {ℓ : ℕ}

/-- **The faithful pin gives the homology-level regularity**: `RegularityInputsILP ℓ h k u ⟹
RegularityInputsHPK u`, through `u ∈ Λ[1/2]`. Kind: PROVED. -/
theorem regularityInputsHPK_of_ILP {h k : ℤ} {u : FractionRing Lambda}
    (hI : RegularityInputsILP ℓ h k u) : RegularityInputsHPK u :=
  (ZInQ.Manuscript.RC.PrimRegular.regularityInputsHPK_iff u).mpr hI.mem_lambdaHalf

/-- `RegularityInputsILP ℓ h k u ⟹ u ∈ Λ[1/2] ⟺ RegularityInputsHPK u`, stated through the
range. Kind: PROVED. -/
theorem mem_lambdaHalf_of_ILP {h k : ℤ} {u : FractionRing Lambda}
    (hI : RegularityInputsILP ℓ h k u) : u ∈ lambdaHalfToFrac.range :=
  (ZInQ.Manuscript.RC.PrimRegular.regularityInputsHPK_iff u).mp (regularityInputsHPK_of_ILP hI)

variable {W : WData ℓ}

/-- **The pinned leaf gives the pinned leaf with both regularity predicates.** Kind: PROVED. -/
theorem Eq35InputsPinned.toBoth (hin : Eq35InputsPinned W) : Eq35InputsPinnedBoth W :=
  hin.mono fun _ _ _ hI => ⟨hI, regularityInputsHPK_of_ILP hI⟩

/-- **The pinned leaf, with the faithful-pin regularity alone, gives the current leaf type**
`Eq35InputsGenuineABoundedR W`. Kind: PROVED. -/
theorem Eq35InputsPinned.toR (hin : Eq35InputsPinned W) : Eq35InputsGenuineABoundedR W :=
  (hin.mono fun _ _ _ hI => regularityInputsHPK_of_ILP hI).toR

/-- **The pinned leaf and the pinned leaf with both predicates are equivalent.** Kind: PROVED. -/
theorem eq35InputsPinned_iff_both : Eq35InputsPinned W ↔ Eq35InputsPinnedBoth W :=
  ⟨Eq35InputsPinned.toBoth, Eq35InputsPinnedBoth.toPinned⟩

end ZInQ.Manuscript.RC.Wiring.Eq35Leaf

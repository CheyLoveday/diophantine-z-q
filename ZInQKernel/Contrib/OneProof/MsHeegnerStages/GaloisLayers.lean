import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsSepClosed

/-!
# Restricting and extending automorphisms between `K̄`, `Kˢ` and finite normal layers

Galois bookkeeping for the ring class fields, which the class field theory library places inside
the separable closure `Kˢ ⊆ K̄`:

* `exists_restrict`: an automorphism of `K̄/K` restricts to every normal layer `H ⊆ Kˢ`;
* `exists_extend`: every automorphism of a layer `H ⊆ Kˢ` extends to `K̄`;
* `eq_one_of_fix_sup`: an automorphism of the compositum `A ⊔ B` of two layers fixing `A` and `B`
  is the identity.

Every declaration is PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open IntermediateField

variable {K : Type} [Field K]

/-- **Restriction to a normal layer** (PROVED): every `χ ∈ Aut(K̄/K)` restricts to an automorphism
of each normal layer `H ⊆ Kˢ`. -/
theorem exists_restrict (H : IntermediateField K (SeparableClosure K)) [Normal K H]
    (χ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    ∃ σ : H ≃ₐ[K] H, ∀ z : H, (((σ z : SeparableClosure K)) : AlgebraicClosure K) =
      χ ((z : SeparableClosure K) : AlgebraicClosure K) := by
  let χ1 := χ.restrictNormal (SeparableClosure K)
  refine ⟨χ1.restrictNormal H, fun z => ?_⟩
  have h2 := χ1.restrictNormal_commutes H z
  have h1 := χ.restrictNormal_commutes (SeparableClosure K) (z : SeparableClosure K)
  change ((χ1.restrictNormal H z : SeparableClosure K)) = χ1 (z : SeparableClosure K) at h2
  change ((χ1 (z : SeparableClosure K) : SeparableClosure K) : AlgebraicClosure K) = _ at h1
  rw [h2, h1]
  rfl

/-- **Extension from a layer** (PROVED): every automorphism of a layer `H ⊆ Kˢ` extends to an
automorphism of `K̄/K`. -/
theorem exists_extend (H : IntermediateField K (SeparableClosure K)) (σ : H ≃ₐ[K] H) :
    ∃ χ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ z : H,
      χ ((z : SeparableClosure K) : AlgebraicClosure K) =
        (((σ z : SeparableClosure K)) : AlgebraicClosure K) := by
  let χ1 := σ.liftNormal (SeparableClosure K)
  let χ := χ1.liftNormal (AlgebraicClosure K)
  refine ⟨χ, fun z => ?_⟩
  have h1 := σ.liftNormal_commutes (SeparableClosure K) z
  have h2 := χ1.liftNormal_commutes (AlgebraicClosure K) (z : SeparableClosure K)
  change χ1 (z : SeparableClosure K) = ((σ z : H) : SeparableClosure K) at h1
  change χ ((z : SeparableClosure K) : AlgebraicClosure K) =
    ((χ1 (z : SeparableClosure K) : SeparableClosure K) : AlgebraicClosure K) at h2
  rw [h2, h1]

/-- **An automorphism of a compositum fixing both factors is trivial** (PROVED). -/
theorem eq_one_of_fix_sup {L : Type} [Field L] [Algebra K L] [Normal K L]
    (A B : IntermediateField K L) (φ : ↥(A ⊔ B) ≃ₐ[K] ↥(A ⊔ B))
    (hA : ∀ (x : L) (hx : x ∈ A), φ ⟨x, le_sup_left (b := B) hx⟩ = ⟨x, le_sup_left (b := B) hx⟩)
    (hB : ∀ (x : L) (hx : x ∈ B), φ ⟨x, le_sup_right (a := A) hx⟩ = ⟨x, le_sup_right (a := A) hx⟩) :
    φ = 1 := by
  let ψ := φ.liftNormal L
  have hψ : ∀ y : ↥(A ⊔ B), ψ (y : L) = ((φ y : ↥(A ⊔ B)) : L) := fun y =>
    φ.liftNormal_commutes L y
  have hfix : ∀ x, x ∈ A ⊔ B → ψ x = x := by
    have hS : A ⊔ B ≤ fixedField (Subgroup.zpowers ψ) := by
      have key : ∀ x : L, ψ x = x → x ∈ fixedField (Subgroup.zpowers ψ) := by
        intro x hx
        rw [mem_fixedField_iff]
        intro f hf
        have hle : Subgroup.zpowers ψ ≤ MulAction.stabilizer (L ≃ₐ[K] L) x :=
          Subgroup.zpowers_le.mpr (by rw [MulAction.mem_stabilizer_iff]; exact hx)
        have := hle hf
        rw [MulAction.mem_stabilizer_iff] at this
        exact this
      refine sup_le (fun x hx => key x ?_) (fun x hx => key x ?_)
      · have := hψ ⟨x, le_sup_left (b := B) hx⟩
        rw [hA x hx] at this
        exact this
      · have := hψ ⟨x, le_sup_right (a := A) hx⟩
        rw [hB x hx] at this
        exact this
    intro x hx
    have := hS hx
    rw [mem_fixedField_iff] at this
    exact this ψ (Subgroup.mem_zpowers ψ)
  ext y
  have h := hψ y
  rw [hfix y y.2] at h
  exact h.symm

end ZInQ.Contrib.OneProof.MsHeegnerStages

import ZInQKernel.Contrib.OneProof.Ms2Retained.FamModels

/-!
# Retained models in the full-condition shape

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451) and the shape of
the full-condition pre-cancellation models of Lemma `ex:limits-fixed-field-budget`
(tex 5394–5430: new summands at the new places in degrees one and two).

A retained model of residual ranks `r` (lane RC31's model, `nonempty_retainedModel_of_residual`)
has bases indexed by `Fin (r j)`. When the Euler characteristic is zero and `r₀ + 1 + |N| ≤ r₁`,
its bases can be reindexed by the full-condition shape `Fin m₀`, `(Fin m₀ ⊕ Unit ⊕ Fin m₁) ⊕ N`,
`(Fin m₁ ⊕ Unit ⊕ Fin m₂) ⊕ N`, `Fin m₂`:

* `shapeOf r N` (definition): `m₀ = r₀`, `m₁ = r₁ − r₀ − 1 − |N|`, `m₂ = r₃`;
* **`card_ix1`, `card_ix2`** (PROVED): the cardinalities match under the two conditions;
* **`adaptOfRetained`** (definition): the reindexed retained model (`fourFreeReindex`), the same
  complex, retraction and homotopy.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)

variable {A : Type} [CommRing A] {X : GCx A}

/-- The `m₁` of the full-condition shape of a rank tuple. Kind: definition. -/
def shapeM1 (r : Fin 4 → ℕ) (n : ℕ) : ℕ := r 1 - r 0 - 1 - n

/-- The degree-one cardinality matches. Kind: PROVED. -/
theorem card_ix1 (r : Fin 4 → ℕ) (N : Type) [Fintype N] (hN : r 0 + 1 + Fintype.card N ≤ r 1) :
    Fintype.card (Ix1 (r 0) (shapeM1 r (Fintype.card N)) N) = r 1 := by
  rw [Fintype.card_eq_nat_card, Ix1, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, shapeM1]
  omega

/-- The degree-two cardinality matches (Euler characteristic zero). Kind: PROVED. -/
theorem card_ix2 (r : Fin 4 → ℕ) (N : Type) [Fintype N] (hN : r 0 + 1 + Fintype.card N ≤ r 1)
    (he : r 1 + r 3 = r 0 + r 2) :
    Fintype.card (Ix2 (shapeM1 r (Fintype.card N)) (r 3) N) = r 2 := by
  rw [Fintype.card_eq_nat_card, Ix2, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, shapeM1]
  omega

/-- **A retained model of ranks `r` in the full-condition shape** (tex 4391–4451, 5394–5430): the
same model with its bases reindexed. Kind: definition. -/
def adaptOfRetained (r : Fin 4 → ℕ) (N : Type) [Fintype N] [DecidableEq N]
    (hN : r 0 + 1 + Fintype.card N ≤ r 1) (he : r 1 + r 3 = r 0 + r 2)
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) :
    AdaptedModel X (r 0) (shapeM1 r (Fintype.card N)) (r 3) N where
  Y := RM.Y
  R := RM.R
  b := ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex RM.b (Equiv.refl _)
    (Fintype.equivFinOfCardEq (card_ix1 r N hN)).symm
    (Fintype.equivFinOfCardEq (card_ix2 r N hN he)).symm (Equiv.refl _)

/-- The reindexed model has the same complex and retraction. Kind: PROVED. -/
theorem adaptOfRetained_Y (r : Fin 4 → ℕ) (N : Type) [Fintype N] [DecidableEq N]
    (hN : r 0 + 1 + Fintype.card N ≤ r 1) (he : r 1 + r 3 = r 0 + r 2)
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) :
    (adaptOfRetained r N hN he RM).Y = RM.Y ∧ HEq (adaptOfRetained r N hN he RM).R RM.R :=
  ⟨rfl, HEq.rfl⟩

end ZInQ.Contrib.OneProof.Ms2Retained

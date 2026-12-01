import ZInQKernel.Contrib.CloudB3RC53.ClearingComplex.FullConditionCancel

/-!
# Clearing construction: conjugating a pre-cancellation complex by full degreewise bases

Lemma 9.7 of the manuscript (tex 5394–5425) lifts a graded isomorphism of the augmented model to
the group ring and conjugates the family differential by it. Such an isomorphism may mix the old
block complex with the new singular summands. This file conjugates a `FullPreComplex` by
degreewise bases of its full free modules `Fin m0`, `D1 ⊕ N`, `D2 ⊕ N`, `Fin m2`, and splits the
conjugated differentials back into blocks.

Main results:
* `FullBases`: degreewise bases with two-sided inverses, and the identity bases `FullBases.one`;
* `conjFull C W`: the conjugated complex, with full differentials `G₁ d₀ H₀`, `G₂ d₁ H₁`,
  `G₃ d₂ H₂`;
* `conjFull_one_Y`, `conjFull_one_T`, `conjFull_one_B`: identity bases keep these blocks.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Matrix
open ZInQ.Contrib.CloudB3RC53.ClearingComplex

/-- Degreewise bases of the full free modules of a pre-cancellation complex with old indices
`m0, m1, m2` and new singular summands `N`, with two-sided inverses. -/
structure FullBases (R : Type) [CommRing R] (m0 m1 m2 : ℕ) (N : Type) [Fintype N]
    [DecidableEq N] where
  G0 : Matrix (Fin m0) (Fin m0) R
  H0 : Matrix (Fin m0) (Fin m0) R
  G1 : Matrix ((Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) ((Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) R
  H1 : Matrix ((Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) ((Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) R
  G2 : Matrix ((Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N) ((Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N) R
  H2 : Matrix ((Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N) ((Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N) R
  G3 : Matrix (Fin m2) (Fin m2) R
  H3 : Matrix (Fin m2) (Fin m2) R
  e0 : G0 * H0 = 1
  e0' : H0 * G0 = 1
  e1 : G1 * H1 = 1
  e1' : H1 * G1 = 1
  e2 : G2 * H2 = 1
  e2' : H2 * G2 = 1
  e3 : G3 * H3 = 1
  e3' : H3 * G3 = 1

/-- The identity bases. -/
protected def FullBases.one {R : Type} [CommRing R] {m0 m1 m2 : ℕ} {N : Type} [Fintype N]
    [DecidableEq N] : FullBases R m0 m1 m2 N where
  G0 := 1
  H0 := 1
  G1 := 1
  H1 := 1
  G2 := 1
  H2 := 1
  G3 := 1
  H3 := 1
  e0 := Matrix.one_mul 1
  e0' := Matrix.one_mul 1
  e1 := Matrix.one_mul 1
  e1' := Matrix.one_mul 1
  e2 := Matrix.one_mul 1
  e2' := Matrix.one_mul 1
  e3 := Matrix.one_mul 1
  e3' := Matrix.one_mul 1

section FullConj

variable {R : Type} [CommRing R]

/-- **The conjugate of a pre-cancellation complex** by full degreewise bases: its full
differentials are `G₁ d₀ H₀`, `G₂ d₁ H₁` and `G₃ d₂ H₂`, split back into blocks. -/
def conjFull (C : FullPreComplex R) (W : FullBases R C.m0 C.m1 C.m2 C.N) : FullPreComplex R where
  m0 := C.m0
  m1 := C.m1
  m2 := C.m2
  N := C.N
  c0 := (W.G1 * fromRows C.c0 C.Y * W.H0).toRows₁
  Y := (W.G1 * fromRows C.c0 C.Y * W.H0).toRows₂
  P := (W.G2 * fromBlocks C.P C.Q C.T C.B * W.H1).toBlocks₁₁
  Q := (W.G2 * fromBlocks C.P C.Q C.T C.B * W.H1).toBlocks₁₂
  T := (W.G2 * fromBlocks C.P C.Q C.T C.B * W.H1).toBlocks₂₁
  B := (W.G2 * fromBlocks C.P C.Q C.T C.B * W.H1).toBlocks₂₂
  U := (W.G3 * fromCols C.U C.V * W.H2).toCols₁
  V := (W.G3 * fromCols C.U C.V * W.H2).toCols₂
  c1_c0 := by
    rw [fromBlocks_toBlocks, fromRows_toRows]
    calc W.G2 * fromBlocks C.P C.Q C.T C.B * W.H1 * (W.G1 * fromRows C.c0 C.Y * W.H0)
        = W.G2 * (fromBlocks C.P C.Q C.T C.B * ((W.H1 * W.G1) * fromRows C.c0 C.Y)) * W.H0 := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [W.e1', Matrix.one_mul, C.c1_c0, Matrix.mul_zero, Matrix.zero_mul]
  c2_c1 := by
    rw [fromBlocks_toBlocks, fromCols_toCols]
    calc W.G3 * fromCols C.U C.V * W.H2 * (W.G2 * fromBlocks C.P C.Q C.T C.B * W.H1)
        = W.G3 * (fromCols C.U C.V * ((W.H2 * W.G2) * fromBlocks C.P C.Q C.T C.B)) * W.H1 := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [W.e2', Matrix.one_mul, C.c2_c1, Matrix.mul_zero, Matrix.zero_mul]

variable (C : FullPreComplex R)

theorem conjFull_one_Y : (conjFull C FullBases.one).Y = C.Y := by
  show ((1 : Matrix (C.D1 ⊕ C.N) (C.D1 ⊕ C.N) R) * fromRows C.c0 C.Y *
    (1 : Matrix (Fin C.m0) (Fin C.m0) R)).toRows₂ = C.Y
  rw [Matrix.one_mul, Matrix.mul_one, toRows₂_fromRows]

theorem conjFull_one_T : (conjFull C FullBases.one).T = C.T := by
  show ((1 : Matrix (C.D2 ⊕ C.N) (C.D2 ⊕ C.N) R) * fromBlocks C.P C.Q C.T C.B *
    (1 : Matrix (C.D1 ⊕ C.N) (C.D1 ⊕ C.N) R)).toBlocks₂₁ = C.T
  rw [Matrix.one_mul, Matrix.mul_one, toBlocks_fromBlocks₂₁]

theorem conjFull_one_B : (conjFull C FullBases.one).B = C.B := by
  show ((1 : Matrix (C.D2 ⊕ C.N) (C.D2 ⊕ C.N) R) * fromBlocks C.P C.Q C.T C.B *
    (1 : Matrix (C.D1 ⊕ C.N) (C.D1 ⊕ C.N) R)).toBlocks₂₂ = C.B
  rw [Matrix.one_mul, Matrix.mul_one, toBlocks_fromBlocks₂₂]

end FullConj

end ZInQ.Contrib.OneProof.Ms7Mx.E3

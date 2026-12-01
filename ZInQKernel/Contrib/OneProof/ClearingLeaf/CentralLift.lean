import ZInQKernel.Contrib.CloudB3RC53.ClearingComplex.FullConditionIdentification
import ZInQKernel.Contrib.OneProof.ClearingLeaf.SmithBasisChange

/-!
# The central Smith form of the full-condition model by constant basis changes

The cancellation core `FullCore` asks for the central Smith form `central_full`: the constant
coefficients of the augmented old part `(C ⊗_{Λ[G]} Λ)_old` are exactly the Smith block complex
`smithForm m₀ m₁ m₂ s` with nonzero entries. This file shows that this is a normalization, not a
restriction: if the central old complex has free cohomology ranks `(0, 1, 1, 0)` (equivalently its
differentials have ranks `m₀, m₁, m₂`), then constant `ℤ₂` basis changes in each degree, lifted to
`Λ[G]`, turn the model into one whose central old part is in Smith form; the new singular block `B`
is untouched, and `T₀ = Y₀ = 0` is kept.

* `FullPreComplex.conj`: the complex in new bases `G_i` (with left inverses `H_i`), new summands
  untouched: `c⁰ ↦ G₁ c⁰ H₀`, `Y ↦ Y H₀`, `P ↦ G₂ P H₁`, `Q ↦ G₂ Q`, `T ↦ T H₁`, `B ↦ B`,
  `U ↦ G₃ U H₂`, `V ↦ G₃ V`;
* `exists_central_full`: the free-rank hypothesis gives constant invertible basis changes, Smith
  entries `s ≠ 0`, and the central Smith form for the changed complex (`CentralFullAt`, the
  `central_full` field of `FullCore`).

**Classification.** PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.ClearingLeaf

open Matrix
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)

namespace FullPreComplexConj

variable {S : Type} [CommRing S] (C : FullPreComplex S)

/-- **The complex in new bases** (the new singular summands untouched). `H₁ G₁ = 1` and
`H₂ G₂ = 1` are the only conditions needed for `d² = 0`. -/
def conj (G1 : Matrix C.D1 C.D1 S) (G2 : Matrix C.D2 C.D2 S) (G3 : Matrix (Fin C.m2) (Fin C.m2) S)
    (H0 : Matrix (Fin C.m0) (Fin C.m0) S) (H1 : Matrix C.D1 C.D1 S) (H2 : Matrix C.D2 C.D2 S)
    (h1 : H1 * G1 = 1) (h2 : H2 * G2 = 1) : FullPreComplex S where
  m0 := C.m0
  m1 := C.m1
  m2 := C.m2
  N := C.N
  c0 := G1 * C.c0 * H0
  Y := C.Y * H0
  P := G2 * C.P * H1
  Q := G2 * C.Q
  T := C.T * H1
  B := C.B
  U := G3 * C.U * H2
  V := G3 * C.V
  c1_c0 := by
    rw [fromBlocks_mul_fromRows, ← fromRows_zero]
    congr 1
    · calc G2 * C.P * H1 * (G1 * C.c0 * H0) + G2 * C.Q * (C.Y * H0)
          = G2 * (C.P * (H1 * G1) * C.c0 + C.Q * C.Y) * H0 := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mul_one, C.Pc0_QY, Matrix.mul_zero, Matrix.zero_mul]
    · calc C.T * H1 * (G1 * C.c0 * H0) + C.B * (C.Y * H0)
          = (C.T * (H1 * G1) * C.c0 + C.B * C.Y) * H0 := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mul_one, C.Tc0_BY, Matrix.zero_mul]
  c2_c1 := by
    rw [fromCols_mul_fromBlocks, ← fromCols_zero]
    congr 1
    · calc G3 * C.U * H2 * (G2 * C.P * H1) + G3 * C.V * (C.T * H1)
          = G3 * (C.U * (H2 * G2) * C.P + C.V * C.T) * H1 := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h2, Matrix.mul_one, C.UP_VT, Matrix.mul_zero, Matrix.zero_mul]
    · calc G3 * C.U * H2 * (G2 * C.Q) + G3 * C.V * C.B
          = G3 * (C.U * (H2 * G2) * C.Q + C.V * C.B) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = 0 := by rw [h2, Matrix.mul_one, C.UQ_VB, Matrix.mul_zero]

variable {C}

@[simp] theorem conj_B (G1 G2 G3 H0 H1 H2) (h1 h2) :
    (conj C G1 G2 G3 H0 H1 H2 h1 h2).B = C.B := rfl

end FullPreComplexConj

open FullPreComplexConj

variable {b : ℕ}

/-- The constant `ℤ₂`-scalars of `Λ[G]`. -/
abbrev ιc (b : ℕ) : ℤ_[2] →+* MonoidAlgebra Lam (SignGroup b) :=
  algebraMap ℤ_[2] (MonoidAlgebra Lam (SignGroup b))

/-- The central reduction `Λ[G] → Λ → ℤ₂` (augmentation, then constant coefficient). -/
abbrev φc (b : ℕ) : MonoidAlgebra Lam (SignGroup b) →+* ℤ_[2] :=
  (PowerSeries.constantCoeff (R := ℤ_[2])).comp (augR b)

theorem φc_ιc (a : ℤ_[2]) : φc b (ιc b a) = a := by
  change PowerSeries.constantCoeff (augR b (algebraMap ℤ_[2] (MonoidAlgebra Lam (SignGroup b)) a))
    = a
  rw [IsScalarTower.algebraMap_apply ℤ_[2] Lam (MonoidAlgebra Lam (SignGroup b))]
  change PowerSeries.constantCoeff
    ((ZInQ.Manuscript.RC.Determinant.aug (O := Lam) (G := SignGroup b))
      (algebraMap Lam (MonoidAlgebra Lam (SignGroup b)) (algebraMap ℤ_[2] Lam a))) = a
  rw [AlgHom.commutes]
  simp

theorem map_φc_map_ιc {m n : Type*} (g : Matrix m n ℤ_[2]) : (g.map (ιc b)).map (φc b) = g := by
  exact Matrix.ext fun i j => φc_ιc (b := b) (g i j)

/-- **The central Smith form condition** (the field `central_full` of `FullCore`). -/
def CentralFullAt (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0)
    (s : (i : ℕ) → Fin (((C.map (augR b)).old hY0 hT0).mi i) → ℤ_[2]) : Prop :=
  ((C.map (augR b)).old hY0 hT0).d0.map PowerSeries.constantCoeff =
      (smithForm C.m0 C.m1 C.m2 (s 0) (s 1) (s 2)).d0 ∧
    ((C.map (augR b)).old hY0 hT0).d1.map PowerSeries.constantCoeff =
      (smithForm C.m0 C.m1 C.m2 (s 0) (s 1) (s 2)).d1 ∧
    ((C.map (augR b)).old hY0 hT0).d2.map PowerSeries.constantCoeff =
      (smithForm C.m0 C.m1 C.m2 (s 0) (s 1) (s 2)).d2

theorem old_d0_central (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0) :
    ((C.map (augR b)).old hY0 hT0).d0.map PowerSeries.constantCoeff = C.c0.map (φc b) := by
  change (C.c0.map (augR b)).map _ = _
  rw [Matrix.map_map]; rfl

theorem old_d1_central (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0) :
    ((C.map (augR b)).old hY0 hT0).d1.map PowerSeries.constantCoeff = C.P.map (φc b) := by
  change (C.P.map (augR b)).map _ = _
  rw [Matrix.map_map]; rfl

theorem old_d2_central (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0) :
    ((C.map (augR b)).old hY0 hT0).d2.map PowerSeries.constantCoeff = C.U.map (φc b) := by
  change (C.U.map (augR b)).map _ = _
  rw [Matrix.map_map]; rfl

/-- The Smith entries indexed by the source degree. -/
def sOf (D : BlockComplex Lam) (s0 : Fin D.m0 → ℤ_[2]) (s1 : Fin D.m1 → ℤ_[2])
    (s2 : Fin D.m2 → ℤ_[2]) : (i : ℕ) → Fin (D.mi i) → ℤ_[2]
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | _ + 3 => fun j => j.elim0

theorem sOf_ne (D : BlockComplex Lam) {s0 : Fin D.m0 → ℤ_[2]} {s1 : Fin D.m1 → ℤ_[2]}
    {s2 : Fin D.m2 → ℤ_[2]} (h0 : ∀ j, s0 j ≠ 0) (h1 : ∀ j, s1 j ≠ 0) (h2 : ∀ j, s2 j ≠ 0) :
    ∀ i j, sOf D s0 s1 s2 i j ≠ 0
  | 0, j => h0 j
  | 1, j => h1 j
  | 2, j => h2 j
  | _ + 3, j => j.elim0

section Lift

variable (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
  (g1 h1 : Matrix C.D1 C.D1 ℤ_[2]) (g2 h2 : Matrix C.D2 C.D2 ℤ_[2])
  (g3 : Matrix (Fin C.m2) (Fin C.m2) ℤ_[2]) (h0 : Matrix (Fin C.m0) (Fin C.m0) ℤ_[2])
  (e1 : h1 * g1 = 1) (e2 : h2 * g2 = 1)

theorem lift_inv {n : Type} [Fintype n] [DecidableEq n] {g h : Matrix n n ℤ_[2]} (e : h * g = 1) :
    h.map (ιc b) * g.map (ιc b) = 1 := by
  rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The changed complex: constant bases `g_i`, inverses `h_i`, lifted to `Λ[G]`. -/
abbrev conjC : FullPreComplex (MonoidAlgebra Lam (SignGroup b)) :=
  conj C (g1.map (ιc b)) (g2.map (ιc b)) (g3.map (ιc b)) (h0.map (ιc b)) (h1.map (ιc b))
    (h2.map (ιc b)) (lift_inv e1) (lift_inv e2)

variable {C}

theorem conjC_hY0 (hY0 : C.Y.map (augR b) = 0) :
    (conjC C g1 h1 g2 h2 g3 h0 e1 e2).Y.map (augR b) = 0 := by
  change (C.Y * h0.map (ιc b)).map (augR b) = 0
  rw [Matrix.map_mul, hY0, Matrix.zero_mul]

theorem conjC_hT0 (hT0 : C.T.map (augR b) = 0) :
    (conjC C g1 h1 g2 h2 g3 h0 e1 e2).T.map (augR b) = 0 := by
  change (C.T * h1.map (ιc b)).map (augR b) = 0
  rw [Matrix.map_mul, hT0, Matrix.zero_mul]

theorem map_φc_triple {l m n p : Type*} [Fintype m] [Fintype n] (g : Matrix l m ℤ_[2])
    (A : Matrix m n (MonoidAlgebra Lam (SignGroup b))) (h : Matrix n p ℤ_[2]) :
    (g.map (ιc b) * A * h.map (ιc b)).map (φc b) = g * A.map (φc b) * h := by
  rw [Matrix.map_mul, Matrix.map_mul, map_φc_map_ιc, map_φc_map_ιc]

/-- **The changed complex is in central Smith form** (PROVED): if `g₁ D⁰ h₀`, `g₂ D¹ h₁`,
`g₃ D² h₂` are the Smith blocks for the central old differentials `Dⁱ`, the lifted basis change
puts the model in central Smith form. -/
theorem centralFull_conjC (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0)
    (s0 : Fin C.m0 → ℤ_[2]) (s1 : Fin C.m1 → ℤ_[2]) (s2 : Fin C.m2 → ℤ_[2])
    (q0 : g1 * C.c0.map (φc b) * h0 = Matrix.fromRows (Matrix.diagonal s0) 0)
    (q1 : g2 * C.P.map (φc b) * h1 =
      (Matrix.fromBlocks 0 (Matrix.fromCols 0 (Matrix.diagonal s1)) 0 0 :
        Matrix (Fin C.m1 ⊕ Unit ⊕ Fin C.m2) (Fin C.m0 ⊕ Unit ⊕ Fin C.m1) ℤ_[2]))
    (q2 : g3 * C.U.map (φc b) * h2 =
      (Matrix.fromCols 0 (Matrix.fromCols 0 (Matrix.diagonal s2)) :
        Matrix (Fin C.m2) (Fin C.m1 ⊕ Unit ⊕ Fin C.m2) ℤ_[2])) :
    CentralFullAt (conjC C g1 h1 g2 h2 g3 h0 e1 e2) (conjC_hY0 g1 h1 g2 h2 g3 h0 e1 e2 hY0)
      (conjC_hT0 g1 h1 g2 h2 g3 h0 e1 e2 hT0) (sOf _ s0 s1 s2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (old_d0_central _ _ _).trans ((map_φc_triple g1 C.c0 h0).trans q0)
  · exact (old_d1_central _ _ _).trans ((map_φc_triple g2 C.P h1).trans q1)
  · exact (old_d2_central _ _ _).trans ((map_φc_triple g3 C.U h2).trans q2)

end Lift

/-- **The central Smith form by constant basis changes** (PROVED). If the central old complex of
the model has free cohomology ranks `(0, 1, 1, 0)`, i.e. its differentials have ranks
`m₀, m₁, m₂`, there are constant invertible basis changes over `ℤ₂` (`g_i`, with inverses `h_i`)
and nonzero Smith entries such that the lifted change of basis (`conjC`; it keeps `B`, `T₀ = 0`
and `Y₀ = 0`) is in central Smith form. -/
theorem exists_central_full (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0)
    (r0 : (((C.map (augR b)).old hY0 hT0).d0.map PowerSeries.constantCoeff).rank = C.m0)
    (r1 : (((C.map (augR b)).old hY0 hT0).d1.map PowerSeries.constantCoeff).rank = C.m1)
    (r2 : (((C.map (augR b)).old hY0 hT0).d2.map PowerSeries.constantCoeff).rank = C.m2) :
    ∃ (g1 h1 : Matrix C.D1 C.D1 ℤ_[2]) (g2 h2 : Matrix C.D2 C.D2 ℤ_[2])
      (g3 : Matrix (Fin C.m2) (Fin C.m2) ℤ_[2]) (h0 g0 : Matrix (Fin C.m0) (Fin C.m0) ℤ_[2])
      (e1 : h1 * g1 = 1) (e2 : h2 * g2 = 1)
      (s0 : Fin C.m0 → ℤ_[2]) (s1 : Fin C.m1 → ℤ_[2]) (s2 : Fin C.m2 → ℤ_[2]),
      IsUnit g0.det ∧ IsUnit g1.det ∧ IsUnit g2.det ∧ IsUnit g3.det ∧
      h0 * g0 = 1 ∧ g0 * h0 = 1 ∧ g1 * h1 = 1 ∧ g2 * h2 = 1 ∧
      (∀ i j, sOf ((C.map (augR b)).old hY0 hT0) s0 s1 s2 i j ≠ 0) ∧
      CentralFullAt (conjC C g1 h1 g2 h2 g3 h0 e1 e2) (conjC_hY0 g1 h1 g2 h2 g3 h0 e1 e2 hY0)
        (conjC_hT0 g1 h1 g2 h2 g3 h0 e1 e2 hT0) (sOf _ s0 s1 s2) := by
  rw [old_d0_central] at r0
  rw [old_d1_central] at r1
  rw [old_d2_central] at r2
  have hY : C.Y.map (φc b) = 0 := by
    change C.Y.map ((PowerSeries.constantCoeff (R := ℤ_[2])) ∘ (augR b)) = 0
    rw [← Matrix.map_map, hY0, Matrix.map_zero _ (map_zero _)]
  have hT : C.T.map (φc b) = 0 := by
    change C.T.map ((PowerSeries.constantCoeff (R := ℤ_[2])) ∘ (augR b)) = 0
    rw [← Matrix.map_map, hT0, Matrix.map_zero _ (map_zero _)]
  have h10 : C.P.map (φc b) * C.c0.map (φc b) = 0 := by
    rw [← Matrix.map_mul, eq_neg_of_add_eq_zero_left C.Pc0_QY, Matrix.map_neg _ (map_neg _),
      Matrix.map_mul, hY, Matrix.mul_zero, neg_zero]
  have h21 : C.U.map (φc b) * C.P.map (φc b) = 0 := by
    rw [← Matrix.map_mul, eq_neg_of_add_eq_zero_left C.UP_VT, Matrix.map_neg _ (map_neg _),
      Matrix.map_mul, hT, Matrix.mul_zero, neg_zero]
  obtain ⟨g0, g1, g2, g3, s0, s1, s2, u0, u1, u2, u3, hs0, hs1, hs2, q0, q1, q2⟩ :=
    exists_smith_basis_change_inv _ _ _ h10 h21 r0 r1 r2
  have e1 : g1⁻¹ * g1 = 1 := Matrix.nonsing_inv_mul _ u1
  have e2 : g2⁻¹ * g2 = 1 := Matrix.nonsing_inv_mul _ u2
  refine ⟨g1, g1⁻¹, g2, g2⁻¹, g3, g0⁻¹, g0, e1, e2, s0, s1, s2, u0, u1, u2, u3,
    Matrix.nonsing_inv_mul _ u0, Matrix.mul_nonsing_inv _ u0, Matrix.mul_nonsing_inv _ u1,
    Matrix.mul_nonsing_inv _ u2, sOf_ne _ hs0 hs1 hs2, ?_⟩
  exact centralFull_conjC g1 g1⁻¹ g2 g2⁻¹ g3 g0⁻¹ e1 e2 hY0 hT0 s0 s1 s2 q0 q1 q2

end ZInQ.Contrib.OneProof.ClearingLeaf

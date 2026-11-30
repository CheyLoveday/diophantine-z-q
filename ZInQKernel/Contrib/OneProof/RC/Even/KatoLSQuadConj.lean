import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSBridge

/-!
# The quadratic character of Kato's `L_S` reading is conjugation-invariant

The core's `hread` is `KatoLSReading` at `χ = cycQuadDirichlet D s hs q hs2`, the quadratic character of `√q`.
Its values are `0`, `1` and `−1` (`cycQuadDirichlet_values`), so `χ̄ = χ` (`cycQuadDirichlet_conj`). Hence the
choice between `χ` and `χ̄` in Kato's `L_S(f, χ, s)` (Astérisque 295, §6.2, p. 161) gives the same function at the
character where `hread` is stated.
-/

namespace ZInQ.Manuscript.RC.Even.KatoLS

open ZInQ.Manuscript.RC.Even.ExpStar

variable {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q : ℚ}
  (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q)

/-- PROVED: on units, the quadratic character takes the values `1` and `−1`. -/
theorem cycQuadDirichlet_unit_eq (b : (ZMod D)ˣ) :
    cycQuadDirichlet D s hs q hs2 b = 1 ∨ cycQuadDirichlet D s hs q hs2 b = -1 := by
  rw [cycQuadDirichlet_apply]
  by_cases h : (cycSigma D b) s = s
  · left
    simp [cycQuadChar, h]
  · right
    simp [cycQuadChar, h]

/-- PROVED: the values of the quadratic character are `0`, `1` and `−1`. -/
theorem cycQuadDirichlet_values (a : ZMod D) :
    cycQuadDirichlet D s hs q hs2 a = 0 ∨ cycQuadDirichlet D s hs q hs2 a = 1 ∨
      cycQuadDirichlet D s hs q hs2 a = -1 := by
  by_cases ha : IsUnit a
  · obtain ⟨b, rfl⟩ := ha
    exact Or.inr (cycQuadDirichlet_unit_eq hs hs2 b)
  · exact Or.inl (MulChar.map_nonunit _ ha)

/-- PROVED: **`χ̄ = χ`** for the quadratic character (complex conjugation fixes its rational values). -/
theorem cycQuadDirichlet_conj :
    (cycQuadDirichlet D s hs q hs2).ringHomComp (starRingEnd ℂ) = cycQuadDirichlet D s hs q hs2 := by
  refine MulChar.ext fun b => ?_
  rw [MulChar.ringHomComp_apply, cycQuadDirichlet_apply]
  exact map_ratCast (starRingEnd ℂ) _

end ZInQ.Manuscript.RC.Even.KatoLS

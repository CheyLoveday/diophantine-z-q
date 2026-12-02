import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Twists
import ZInQKernel.Contrib.RC53Assist.NewformGlueG0.HeckeBridge

/-!
# Route C: `NewformOfCurves` from the newform of level `24`

* `newformOfCurves_of_es24` (PROVED): `ES24` gives `NewformOfCurves`, the form of
  `NewformOfBCDT` that the hRank skeleton consumes at the curves `E_l`. For admissible `l`,
  `E_l = E₁^{(l)}` is modular (`isModular_qtwist_ecurve` at `(1, l)`), and the Hecke bridge
  `NewformGlueG0.exists_newform_almost_all_prime_coeff` turns the cusp form into a newform of
  trivial character with the prime coefficients of `E_l` outside a finite set.

Kind: PROVED.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

open RouteC

/-- **`NewformOfCurves` from the newform of level `24`** (`ES24`): the quadratic twists of the
newform of `E₁` give, through the Hecke bridge, the newforms of the curves `E_l`. PROVED. -/
theorem newformOfCurves_of_es24 (hES : ES24) : NewformOfCurves := by
  intro l hl hsf h12
  have hodd : Odd l := Nat.odd_iff.mpr (by omega)
  obtain ⟨N, hN, g, hg⟩ := isModular_qtwist_ecurve hES 1 (l : ℤ)
    (by rw [Nat.cast_one, one_mul]; exact Int.squarefree_natCast.mpr hsf)
    (by rw [Nat.cast_one, one_mul]; exact (Int.odd_coe_nat l).mpr hodd)
  have hE : ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve 1) ((l : ℤ) : ℚ) =
      curve (l : ℚ) := by
    rw [curve_eq_qtwist (l : ℚ)]
    simp only [ZInQ.Contrib.CloudB3RC53.Ecurve, Nat.cast_one, Int.cast_natCast]
  rw [hE] at hg
  obtain ⟨M, hM, g', -, hgχ, S, hS⟩ :=
    ZInQ.Contrib.RC53Assist.NewformGlueG0.exists_newform_almost_all_prime_coeff (curve (l : ℚ))
      (curve_isElliptic hl) N hN g hg
  exact ⟨M, hM, g', hgχ, S, hS⟩

end ZInQ.Manuscript.PoleS12.HRankV1

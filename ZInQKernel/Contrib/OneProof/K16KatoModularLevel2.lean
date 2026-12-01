import ZInQKernel.Contrib.OneProof.K16KatoModularLevel

/-! # The level of `E_ℓ`'s newform: the direction `p ∣ N(f) ⇒ p ∣ 6ℓ` for every `ℓ > 0`

PROVED: `ecurve_goodAt_of_not_dvd` (`p ∤ 6ℓ ⇒ E_ℓ` has good reduction at `p`, via the integral model
`⟨0, 2ℓ, 0, −3ℓ², 0⟩` with `Δ = 2⁸·3²·ℓ⁶`) and **`katoLevel_ecurve_dvd`**: under `KatoLevelBCDT W`,
`p ∣ W.N ⇒ p ∣ 6ℓ`. No squarefreeness of `ℓ` is used.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open WeierstrassCurve
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.K16KatoModular

/-- **`p ∤ 6ℓ ⇒ E_ℓ` has good reduction at `p`** (any `ℓ`, any prime `p`). -/
theorem ecurve_goodAt_of_not_dvd (ℓ : ℕ) {p : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ 6 * ℓ) :
    EllGoodAt (Ecurve ℓ) p := by
  refine ⟨katoEcurveZ ℓ, 1, by rw [one_smul, katoEcurveZ_map], ?_⟩
  rw [katoEcurveZ_Δ]
  intro hd
  apply hpd
  have h2304 : (2304 : ℤ) = 6 ^ 2 * 2 ^ 6 := by norm_num
  rw [h2304] at hd
  rcases (Int.Prime.dvd_mul' hp hd) with h | h
  · rcases (Int.Prime.dvd_mul' hp h) with h' | h'
    · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hp h')) _
    · exact dvd_mul_of_dvd_left (dvd_trans (Int.natCast_dvd_natCast.mp
        (Int.Prime.dvd_pow' hp h')) (by norm_num)) _
  · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hp h)) _

/-- **`p ∣ W.N ⇒ p ∣ 6ℓ`** for the newform of `E_ℓ`, from `KatoLevelBCDT` (any `ℓ`). -/
theorem katoLevel_ecurve_dvd (ℓ : ℕ) (W : KatoNewformRep (Ecurve ℓ)) (hW : KatoLevelBCDT W)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ W.N) : p ∣ 6 * ℓ := by
  by_contra hpd
  exact (hW p hp).mp hpN (ecurve_goodAt_of_not_dvd ℓ hp hpd)

end ZInQ.Contrib.K16KatoTwist

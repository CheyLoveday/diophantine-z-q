import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCharLegendre
import ZInQKernel.Contrib.OneProof.K16KatoE1

/-!
# App E control step, character bookkeeping (E2, Kato form): `katoPsiAt ψ q = (h/q)`

For the `ℤˣ`-valued character `ψ = ctrlCharPsi D s hs h hs2` of `AppEControlCharEmb` and an odd prime `q ∤ h`
prime to `D` (automatic when `D ∣ 4|h|`, `ctrlChar_coprime_of_dvd`), the Euler-factor coefficient of Kato's
(E.1) is the Legendre symbol: `katoPsiAt ψ q = (h/q)` in `ℤ₂` (`katoPsiAt_ctrlCharPsi`,
`katoPsiAt_ctrlCharPsi_of_dvd`). All statements are PROVED; no hypothesis is introduced.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport

/-- **An odd prime `q ∤ h` is prime to every `D ∣ 4|h|`** (PROVED). -/
theorem ctrlChar_coprime_of_dvd {D : ℕ} {h : ℤ} (hDdvd : D ∣ 4 * h.natAbs) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hqh : ¬ (q : ℤ) ∣ h) : Nat.Coprime q D := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hqD
  have h1 : q ∣ 4 * h.natAbs := dvd_trans hqD hDdvd
  rcases (Nat.Prime.dvd_mul hq).mp h1 with h4 | hh
  · have h22 : q ∣ 2 * 2 := h4
    rcases (Nat.Prime.dvd_mul hq).mp h22 with h2 | h2 <;>
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  · exact hqh (Int.natCast_dvd.mpr hh)

/-- **An odd prime `q ∤ h` is prime to `|h|`** (PROVED). -/
theorem ctrlChar_coprime_natAbs {h : ℤ} {q : ℕ} (hq : q.Prime) (hqh : ¬ (q : ℤ) ∣ h) :
    Nat.Coprime q h.natAbs :=
  (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => hqh (Int.natCast_dvd.mpr hd)

/-- `katoUnitMod D q = q mod D` for `q` prime to `D` (PROVED). -/
theorem ctrlChar_katoUnitMod_eq {D q : ℕ} (hqD : Nat.Coprime q D) :
    katoUnitMod D q = ZMod.unitOfCoprime q hqD := by
  unfold katoUnitMod
  split_ifs
  rfl

/-- **`katoPsiAt ψ q = (h/q)`** for `ψ = ctrlCharPsi D s hs h hs2`, `q` an odd prime prime to `D`, `q ∤ h`
(PROVED). -/
theorem katoPsiAt_ctrlCharPsi {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {h : ℤ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hqD : Nat.Coprime q D) (hqh : ¬ (q : ℤ) ∣ h) :
    katoPsiAt (ctrlCharPsi D s hs (h : ℚ) hs2) q = ((legendreSym q h : ℤ) : ℤ_[2]) := by
  rw [katoPsiAt, ctrlChar_katoUnitMod_eq hqD,
    ctrlCharPsi_unitOfCoprime_eq_legendreSym hs hs2 hq2 hqD hqh]

/-- **`katoPsiAt ψ q = (h/q)` when `D ∣ 4|h|`** (PROVED): every odd prime `q ∤ h` qualifies. -/
theorem katoPsiAt_ctrlCharPsi_of_dvd {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0)
    {h : ℤ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) (hDdvd : D ∣ 4 * h.natAbs)
    {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hqh : ¬ (q : ℤ) ∣ h) :
    katoPsiAt (ctrlCharPsi D s hs (h : ℚ) hs2) q = ((legendreSym q h : ℤ) : ℤ_[2]) :=
  katoPsiAt_ctrlCharPsi hs hs2 hq2 (ctrlChar_coprime_of_dvd hDdvd hq.out hq2 hqh) hqh

end ZInQ.Manuscript.RC.Even.ExpStar

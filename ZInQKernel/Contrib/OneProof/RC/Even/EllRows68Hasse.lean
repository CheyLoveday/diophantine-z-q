import ZInQKernel.Contrib.OneProof.K16Kato134Weight
import ZInQKernel.Contrib.CloudB3RC53.WeilIsogeny.HasseProof

/-!
# App E, rows 6–8 bridge: row 8 (`hM94all`) from the proved Hasse bound

`milneEC2Thm94_all : ∀ W q, MilneEC2Thm94 W q` discharges the App E v2.14.1 binder `hM94all`
(Milne, *Elliptic Curves*, 2nd ed., IV, Theorem 9.4, p. 150, in the form `|a_q| ≤ 2√q` for the
reduction modulo `q ∤ Δ(W)` of an integral model `W`).

Proof: main's `CloudB3RC53.WeilIsogeny.hasseBoundProved_proof` (Silverman V.1.1, PROVED) at
`F = ZMod q` and the reduction `W mod q`, which is elliptic because `q ∤ Δ(W)`; then
`a_q = q + 1 − N_q = −(N_q − q − 1)`.
-/

namespace ZInQ.Manuscript.RC.Even.Rows68

open ZInQ.Manuscript.RC.Even

/-- The reduction modulo a prime `q ∤ Δ(W)` of an integral Weierstrass model is elliptic. -/
theorem isElliptic_map_zmod (W : WeierstrassCurve ℤ) (q : ℕ) [Fact q.Prime]
    (hΔ : ¬ (q : ℤ) ∣ W.Δ) : (W.map (Int.castRingHom (ZMod q))).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, eq_intCast]
  exact isUnit_iff_ne_zero.mpr fun h => hΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

/-- **Row 8 of App E v2.14.1, PROVED**: Milne IV.9.4 (`|a_q| ≤ 2√q`) for every integral model and
every prime `q ∤ Δ`, from the proved Hasse bound over `𝔽_q`. -/
theorem milneEC2Thm94_all (W : WeierstrassCurve ℤ) (q : ℕ) :
    ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 W q := by
  intro hq hΔ
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hE : (W.map (Int.castRingHom (ZMod q))).IsElliptic := isElliptic_map_zmod W q hΔ
  have h := ZInQ.Contrib.CloudB3RC53.WeilIsogeny.hasseBoundProved_proof (ZMod q)
    (W.map (Int.castRingHom (ZMod q)))
  rw [ZMod.card] at h
  have e : ((ellTraceOfFrob W q : ℤ) : ℝ) =
      -((Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℝ) - q - 1) := by
    simp only [ellTraceOfFrob, ellReductionCount]
    push_cast
    ring
  rw [e, abs_neg]
  exact h

end ZInQ.Manuscript.RC.Even.Rows68

import ZInQKernel.Contrib.OneProof.Ms3Calibration.Core
import ZInQKernel.Contrib.OneProof.Eq35Leaf.CalibrationRI

/-!
# Finiteness of the two-primary Tate–Shafarevich groups at the calibration pairs

For a curve `E_ℓ` of the family and nonzero integers `h`, `k`, the two-primary parts of the
Tate–Shafarevich groups of the twists `E_ℓ^{(h)}` and `E_ℓ^{(hk)}` are finite as soon as their
analytic ranks are at most one: this is the finiteness supplied by the printed inputs through
`finite_shaTwo_of_prints`. These are exactly the finiteness hypotheses of the isogeny-invariance
identity of Milne, *Arithmetic Duality Theorems*, Thm. I.7.3, at the pair
`Res_{ℚ(√k)/ℚ} E^{(h)}` and `E^{(h)} × E^{(hk)}`.

Two call sites are covered: a pair with analytic ranks one and zero given directly, and a ring
instance, whose simple zero gives rank one for `E^{(h)}` and whose rough-companion condition
contains the central nonvanishing (rank zero) of `E^{(hk)}`.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.ShaFin

open ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53

/-- Finiteness of both two-primary Tate–Shafarevich groups from analytic ranks one and zero. -/
theorem finite_shaTwo_pair_of_ranks (Pr : Prints) {ℓ : ℕ} (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0)
    (hk : k ≠ 0) (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    Finite (AddCommGroup.primaryComponent (ZInQ.Manuscript.SelmerTwoPower.sha (Etw ℓ h)) 2) ∧
      Finite (AddCommGroup.primaryComponent
        (ZInQ.Manuscript.SelmerTwoPower.sha (Etw ℓ (h * k))) 2) :=
  ⟨ZInQ.Contrib.OneProof.Ms3Calibration.finite_shaTwo_of_prints Pr hℓ hh (r := 1) le_rfl h1,
    ZInQ.Contrib.OneProof.Ms3Calibration.finite_shaTwo_of_prints Pr hℓ (mul_ne_zero hh hk)
      (r := 0) zero_le_one h0⟩

/-- The same at a ring instance: the simple zero gives rank one, the rough companion gives
`k < 0` and the central nonvanishing (rank zero) of the second twist. -/
theorem finite_shaTwo_pair_of_ringInstance (Pr : Prints) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {W : Wiring.WData ℓ} (r : Wiring.Eq35Leaf.RingInstance W) (hne : r.h ≠ 0) :
    Finite (AddCommGroup.primaryComponent (ZInQ.Manuscript.SelmerTwoPower.sha (Etw ℓ r.h)) 2) ∧
      Finite (AddCommGroup.primaryComponent
        (ZInQ.Manuscript.SelmerTwoPower.sha (Etw ℓ (r.h * r.k))) 2) :=
  finite_shaTwo_pair_of_ranks Pr hℓ hne r.rough.1.ne r.simpleZero r.rough.2.2.2.2.2.2

end ZInQ.Contrib.OneProof.Ms7Mx.R17.ShaFin

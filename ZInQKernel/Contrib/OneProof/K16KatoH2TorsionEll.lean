import ZInQKernel.Contrib.OneProof.K16KatoH2Torsion

/-! # `KatoH2Torsion` for `T₂E_ℓ(χ)`

`E_ℓ = Ecurve ℓ : y² = x(x − ℓ)(x + 3ℓ)`, `χ = quadChar s` with `s² = h ≠ 0`. Then
`E_ℓ^{(h)} = qtwist (Ecurve ℓ) h = ellWa (ℓ h)` (`katoTw_qtwist_ecurve`), an elliptic curve for
`ℓ h ≠ 0`, and:

* **`katoH2Torsion_ecurve`** (PROVED from the leaf `KatoModularWith (qtwist (Ecurve ℓ) h)
  (Kato124One M)`): `KatoH2Torsion (katoNATH M (ellTate (Ecurve ℓ) Ω) (katoRTTwistRep (Ecurve ℓ)
  (quadChar s hs hs0)) hc)` for every continuity proof `hc`;
* `katoTw_continuous_ecurve` (PROVED): such an `hc` exists (`katoContinuous_ellTateTwistRep`).

For the K16 constituent take `s := familySqrt Qbar fam x`, `h := fam.h x`: then
`familyChar Qbar fam x = quadChar s (familySqrt_sq …) (familySqrt_ne_zero …)` holds by `rfl`
(bundle 3, `EllPlaces`), with `Qbar = AlgebraicClosure ℚ`.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.CloudB3RC53

/-- `E_ℓ^{(h)} = W_{ℓh}`. -/
theorem katoTw_qtwist_ecurve (ℓ : ℕ) (h : ℚ) : qtwist (Ecurve ℓ) h = ellWa ((ℓ : ℚ) * h) := by
  ext <;> simp [qtwist, Ecurve, ZInQ.Manuscript.curve, ellWa, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

theorem katoTw_qtwist_ecurve_isElliptic {ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℚ} (hh : h ≠ 0) :
    (qtwist (Ecurve ℓ) h).IsElliptic := by
  rw [katoTw_qtwist_ecurve]
  exact ellWa_isElliptic (mul_ne_zero (by exact_mod_cast hℓ.ne') hh)

/-- Kato's continuity for `T₂E(χ)`. -/
theorem katoTw_continuous_quad (E : WeierstrassCurve ℚ) {h : ℚ} (s : katoGTOmega)
    (hs : s ^ 2 = (h : katoGTOmega)) (hs0 : s ≠ 0) :
    KatoContinuous (ellTate E katoGTOmega) (katoRTTwistRep E (quadChar s hs hs0)) :=
  katoContinuous_ellTateTwistRep E katoGTOmega (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)

variable (M : ℕ) [NeZero M]

/-- **`KatoH2Torsion` for `T₂E_ℓ(χ)`, `χ = quadChar s`, `s² = h ≠ 0`**, from Kato's Theorem
12.4 (1) for the newform of `E_ℓ^{(h)}` (the leaf `KatoModularWith`). -/
theorem katoH2Torsion_ecurve {ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℚ} (hh : h ≠ 0) (s : katoGTOmega)
    (hs : s ^ 2 = (h : katoGTOmega)) (hs0 : s ≠ 0)
    (hmod : KatoModularWith (qtwist (Ecurve ℓ) h) (Kato124One M))
    (hc : KatoContinuous (ellTate (Ecurve ℓ) katoGTOmega)
      (katoRTTwistRep (Ecurve ℓ) (quadChar s hs hs0))) :
    KatoH2Torsion (katoNATH M (ellTate (Ecurve ℓ) katoGTOmega)
      (katoRTTwistRep (Ecurve ℓ) (quadChar s hs hs0)) hc) := by
  have := katoTw_qtwist_ecurve_isElliptic hℓ hh
  exact katoH2Torsion_quadTwist M (Ecurve ℓ) rfl rfl s hs hs0 hmod hc

end ZInQ.Contrib.K16KatoTwist

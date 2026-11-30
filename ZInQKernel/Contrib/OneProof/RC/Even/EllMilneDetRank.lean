import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneDetPoints
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed

/-!
# `T₂E_p` is free of rank `2`

Mathlib's `LinearMap.det` is `1` on a module without a finite basis, so the meaning of
`MilneEC2Deg46Frob` (`det(T₂φ | T₂E_p) = p`) rests on `T₂E_p` being free of finite rank. This file
proves it, for `p` odd with `v_p(Δ) = 0`:

* `natCard_ellRedTateLevel`: `#E_p[2^n] = (2^n)²`, by `card_torsion_of_isAlgClosed` (`2 ≠ 0` in
  `𝔽̄_p`, `E_p` elliptic by `ellRedCurve_isElliptic`);
* `ellRedTate_free`, `ellRedTate_finite`, **`finrank_ellRedTate`** (`= 2`), **`ellRedTate_linearEquiv`**
  (`T₂E_p ≃ ℤ₂²`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve

attribute [local instance] ellRedFbarDecEq

variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic] (p : ℕ) [Fact p.Prime]

theorem ellRedTwo_ne_zero (hp2 : p ≠ 2) (n : ℕ) : (((2 ^ n : ℕ) : ℕ) : ellRedFbar p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ellRedFbar p) ≠ 0 := by
    intro h0
    rw [← map_natCast (algebraMap (ZMod p) (ellRedFbar p)), map_eq_zero_iff _ (algebraMap (ZMod p)
      (ellRedFbar p)).injective, ZMod.natCast_eq_zero_iff] at h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h0)
  rw [Nat.cast_pow] at h
  exact h2 (pow_eq_zero_iff'.mp h).1

/-- **`#E_p[2^n] = (2^n)²`.** -/
theorem natCard_ellRedTateLevel (hp2 : p ≠ 2) (hΔ : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) (n : ℕ) :
    Nat.card (TauCeti.TateModuleLevel 2 (ellRedPoints W p) n) = (2 ^ n) ^ 2 := by
  have := ellRedCurve_isElliptic W p hΔ
  have h := WeierstrassCurve.card_torsion_of_isAlgClosed (F := ZMod p) (K := ellRedFbar p)
    (ellRedCurve W p) (n := 2 ^ n) (ellRedTwo_ne_zero p hp2 n)
  exact h

theorem ellRedTate_free (hp2 : p ≠ 2) (hΔ : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) :
    Module.Free ℤ_[2] (ellRedTate W p) :=
  TauCeti.TateModule.free_of_natCard (natCard_ellRedTateLevel W p hp2 hΔ)

theorem ellRedTate_finite (hp2 : p ≠ 2) (hΔ : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) :
    Module.Finite ℤ_[2] (ellRedTate W p) :=
  TauCeti.TateModule.finite_of_natCard (natCard_ellRedTateLevel W p hp2 hΔ)

/-- **`T₂E_p` has rank `2`.** -/
theorem finrank_ellRedTate (hp2 : p ≠ 2) (hΔ : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) :
    Module.finrank ℤ_[2] (ellRedTate W p) = 2 :=
  TauCeti.TateModule.finrank_eq_of_natCard (natCard_ellRedTateLevel W p hp2 hΔ)

/-- **`T₂E_p ≃ ℤ₂²`.** -/
theorem ellRedTate_linearEquiv (hp2 : p ≠ 2) (hΔ : padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) :
    Nonempty (ellRedTate W p ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2])) :=
  TauCeti.TateModule.nonempty_linearEquiv_of_natCard (natCard_ellRedTateLevel W p hp2 hΔ)

end ZInQ.Manuscript.RC.Even

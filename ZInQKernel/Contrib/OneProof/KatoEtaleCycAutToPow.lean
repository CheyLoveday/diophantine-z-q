import Mathlib.NumberTheory.Cyclotomic.Gal

/-! # The exponent of a cyclotomic automorphism does not depend on the primitive root

For a domain `L` over `K`, primitive `k`-th roots of unity `μ ν ∈ L` and `σ ∈ Aut_K(L)`, the
exponents by which `σ` acts on `μ` and on `ν` agree:
`katoAutToPow_indep : hμ.autToPow K σ = hν.autToPow K σ`.

Proof: `ν = μ ^ i`, so `σ ν = (σ μ) ^ i = (μ ^ i) ^ a = ν ^ a` for `a` the exponent of `μ`; with
`σ ν = ν ^ b` and `a, b < k` this gives `a = b`. -/

namespace ZInQ.Manuscript.RC.KatoSupport

/-- **`autToPow` is independent of the primitive root.** -/
theorem katoAutToPow_indep {K L : Type*} [CommRing K] [CommRing L] [IsDomain L] [Algebra K L]
    {k : ℕ} [NeZero k] {μ ν : L} (hμ : IsPrimitiveRoot μ k) (hν : IsPrimitiveRoot ν k)
    (σ : L ≃ₐ[K] L) : hμ.autToPow K σ = hν.autToPow K σ := by
  obtain ⟨i, -, hi⟩ := hμ.eq_pow_of_pow_eq_one hν.pow_eq_one
  have ha := hμ.autToPow_spec K σ
  have hb := hν.autToPow_spec K σ
  apply Units.ext
  apply ZMod.val_injective
  refine hν.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  generalize ((hμ.autToPow K σ : (ZMod k)ˣ) : ZMod k).val = a at ha ⊢
  generalize ((hν.autToPow K σ : (ZMod k)ˣ) : ZMod k).val = b at hb ⊢
  rw [hb, ← hi, map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]

end ZInQ.Manuscript.RC.KatoSupport

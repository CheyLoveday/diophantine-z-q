import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductor
import ZInQKernel.Contrib.OneProof.RC.Even.EllPlaces

/-!
# Theorem 5.3, Lane RC11-even: the conductor of a constituent character

For a constituent `x` of a binary family, `χ_x = familyChar Qbar fam x` (the quadratic character
of `h_x = fam.h x`, odd and squarefree) factors as `ψ ∘ κ_{|h_x|} · ψ₂ ∘ κ_8` with `ψ₂ = 1` or
`χ₄` (`familyChar_factors`, PROVED from `quadChar_factors_odd`). This is the conductor
factorization used to identify `χ_x` with a character of `(ℤ/|h_x|)ˣ` times the dyadic part
(tex (K8), (K10)).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

variable {N : ℕ} (Qbar : Type*) [Field Qbar] [CharZero Qbar] [IsAlgClosed Qbar]

/-- **The conductor factorization of `χ_x`** (PROVED). -/
theorem familyChar_factors (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (κo : Gal(Qbar/ℚ) →* (ZMod (fam.h x).natAbs)ˣ)
    (hκo : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ (fam.h x).natAbs = 1 →
      σ ζ = ζ ^ ((κo σ : ZMod (fam.h x).natAbs)).val)
    (κe : Gal(Qbar/ℚ) →* (ZMod 8)ˣ)
    (hκe : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 → σ ζ = ζ ^ ((κe σ : ZMod 8)).val) :
    ∃ (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) (ψ₂ : (ZMod 8)ˣ →* ℤˣ), (ψ₂ = 1 ∨ ψ₂ = chi4Unit) ∧
      ∀ σ : Gal(Qbar/ℚ), familyChar Qbar fam x σ = ψ (κo σ) * ψ₂ (κe σ) := by
  obtain ⟨ψ, ψ₂, hψ₂, hH⟩ :=
    quadChar_factors_odd (fam.h x) (fam.sqfree x) (fam.odd x) κo hκo κe hκe
  exact ⟨ψ, ψ₂, hψ₂, fun σ =>
    hH (familySqrt Qbar fam x) (familySqrt_sq Qbar fam x) (familySqrt_ne_zero Qbar fam x) σ⟩

end ZInQ.Manuscript.RC.Even

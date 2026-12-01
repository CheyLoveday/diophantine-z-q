import ZInQKernel.Contrib.OneProof.K16KatoDyadic

/-!
# Factorization data of a twisting character

`KatoChiFac χ`: an odd level `D`, a character `ψ` of `(ℤ/D)ˣ` and a dyadic character `ψ₂` of
`(ℤ/8)ˣ` with `χ = (ψ ∘ κ_D) · katoDyChar ψ₂`. This is the selection datum of the native
specialization (`fac : ∀ χ hχ, Option (KatoChiFac χ)`); the consumer supplies it.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

/-- **Factorization data of `χ`**: `χ σ = ψ (κ_D σ) · ψ₂ (κ_8 σ)` with `D` odd. -/
structure KatoChiFac (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) where
  /-- the odd level -/
  D : ℕ+
  /-- `D` is odd -/
  hodd : Odd (D : ℕ)
  /-- the odd part -/
  ψ : (ZMod D)ˣ →* ℤˣ
  /-- the dyadic part, on `(ℤ/8)ˣ` -/
  ψ₂ : FullGroup 1 →* ℤˣ
  /-- the factorization -/
  hfac : ∀ σ, χ σ = ψ (katoCycD D σ) * katoDyChar ψ₂ σ

end ZInQ.Manuscript.RC.KatoSupport

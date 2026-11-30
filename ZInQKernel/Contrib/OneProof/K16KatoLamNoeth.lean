import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNatural

/-! # `Λ` is Noetherian; finite presentation of Kato's `𝐇¹`

PROVED:
* `katoGroupRing_isNoetherianRing`: `ℤ₂[Δ]` is Noetherian (a finite `ℤ₂`-algebra);
* `katoLam_isNoetherianRing`: `Λ = KatoLam = ℤ₂[Δ][[T]]` is Noetherian (power series over a Noetherian
  ring);
* `katoNAH_finitePresentation`: from Kato's (12.2.1) (`Kato1221`: `𝐇¹`, `𝐇²` finitely generated), the
  module `katoNAH M E χ hχ 1` is finitely presented over `Λ` (`k15_at_prime`'s input);
* `katoLam_finitePresentation_of_finite`: any finitely generated `Λ`-module is finitely presented.

Local instances: none (instances are introduced inside proofs with `have`).
-/

noncomputable section

namespace ZInQ.Contrib.K16Kato134

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even

theorem katoGroupRing_isNoetherianRing : IsNoetherianRing KatoGroupRing :=
  IsNoetherianRing.of_finite ℤ_[2] KatoGroupRing

theorem katoLam_isNoetherianRing : IsNoetherianRing KatoLam := by
  have := katoGroupRing_isNoetherianRing
  exact inferInstanceAs (IsNoetherianRing (PowerSeries KatoGroupRing))

/-- Finite generation over `Λ` implies finite presentation (`Λ` Noetherian). -/
theorem katoLam_finitePresentation_of_finite (H : Type) [AddCommGroup H] [Module KatoLam H]
    (hH : Module.Finite KatoLam H) : Module.FinitePresentation KatoLam H := by
  have := katoLam_isNoetherianRing
  exact Module.finitePresentation_of_finite KatoLam H

/-- **`katoNAH 1` is finitely presented over `Λ`**, from Kato's (12.2.1). -/
theorem katoNAH_finitePresentation {M : ℕ} [NeZero M] (E : WeierstrassCurve ℚ)
    (χ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ)))
    (h21 : Kato1221 (katoNAH M E χ hχ)) : Module.FinitePresentation KatoLam (katoNAH M E χ hχ 1) :=
  katoLam_finitePresentation_of_finite _ h21.fg_one

end ZInQ.Contrib.K16Kato134

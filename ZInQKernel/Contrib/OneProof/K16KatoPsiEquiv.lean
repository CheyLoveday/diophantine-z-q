import ZInQKernel.Contrib.OneProof.K16KatoPsiH

/-! # The ψ-twist of Kato's global objects is a semilinear equivalence

Continuation of `K16KatoPsiH` (same conventions). For `ρ₁ = ψ · ρ₀` (`ψ² = 1`) the reverse twist
`𝐇^q(T, ρ₁) → 𝐇^q(T, ρ₀)` (for `ρ₀ = ψ · ρ₁`, `katoPsi_hρ_symm`) is a two-sided inverse of
`katoPsiTwH`. PROVED:

* `katoPsiThetaD_rev`: levelwise `Θ_rev ∘ Θ = id` on the diagonal limits;
* `katoPsiTwH_rev_comp`, `katoPsiTwH_comp_rev`: both composites are the identity;
* `katoPsiTwH_bijective`; **`katoPsiTwEquiv`**, `𝐇^q(T, ρ₀) ≃ₛₗ[katoPsiTau ψ̄] 𝐇^q(T, ρ₁)`
  (`LinearEquiv.ofBijective`), with `katoPsiTwEquiv_apply`.

Local instances: `RingHomInvPair.of_ringEquiv`, `RingHomInvPair.of_ringEquiv_symm` (so that the
semilinear equivalence typechecks), `katoPsiSheaf_additive2`, `katoPsiHqY_additive2` (additivity of `galoisSheaf` and of
`H^q(Y, j_*(-))`, as in `K16KatoPsiH`).
-/

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory Opposite
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `galoisSheaf` is additive (local instance). -/
local instance katoPsiSheaf_additive2 : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoPsiHqY_additive2 : (katoK16HqY ℚ M q).Additive := katoK16HqY_additive ℚ M q

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-- Levelwise `Θ_rev ∘ Θ = id` on the diagonal limits. -/
theorem katoPsiThetaD_rev (y : katoTwDiag M q T ρ₀ hc₀) :
    katoPsiThetaD M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀
      (katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ y) = y := by
  apply Subtype.ext
  funext k
  have e : katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k) ≫
      katoPsiPhi ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ k k
        (katoPsi_diag_hn k) = 𝟙 _ := by
    ext f
    revert f
    intro (f : katoTowG k → katoNATLevel T ρ₀ k)
    funext x
    change katoPsiCG ψb k x • katoTwCast T k ρ₁ ρ₀ (katoPsiCG ψb k x • katoTwCast T k ρ₀ ρ₁ (f x)) =
      f x
    rw [map_zsmul, katoTwCast_cast, smul_smul, katoPsiCG_mul_self, one_smul]
  have e2 : katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k) ≫
      katoPsiTheta M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ k k
        (katoPsi_diag_hn k) = 𝟙 _ := by
    rw [katoPsiTheta, katoPsiTheta, ← Functor.map_comp, ← Functor.map_comp, e,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun g => g.hom (y.1 k)) e2

/-- `Ψ_rev ∘ Ψ = id`. -/
theorem katoPsiTwH_rev_comp (x : katoNATH M T ρ₀ hc₀ q) :
    katoPsiTwH M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀
      (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x) = x := by
  change katoTwEInv M q T ρ₀ hc₀ (katoPsiThetaD M q ψb ψ hψ T ρ₁ ρ₀ _ hc₁ hc₀
    (katoTwE M q T ρ₁ hc₁ (katoTwEInv M q T ρ₁ hc₁
      (katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (katoTwE M q T ρ₀ hc₀ x))))) = x
  rw [katoTwE_inv, katoPsiThetaD_rev, katoTwEInv_E]

/-- `Ψ ∘ Ψ_rev = id`. -/
theorem katoPsiTwH_comp_rev (y : katoNATH M T ρ₁ hc₁ q) :
    katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁
      (katoPsiTwH M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ y) = y :=
  katoPsiTwH_rev_comp M q ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ y

theorem katoPsiTwH_bijective :
    Function.Bijective (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁) :=
  ⟨katoPsiTwH_injective M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁, fun y =>
    ⟨_, katoPsiTwH_comp_rev M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ y⟩⟩

/-- **The ψ-twist as a `katoPsiTau`-semilinear equivalence** `𝐇^q(T, ρ₀) ≃ 𝐇^q(T, ψ ρ₀)`. -/
def katoPsiTwEquiv :
    katoNATH M T ρ₀ hc₀ q ≃ₛₗ[((katoPsiTau ψb : fullIwasawaRing ≃+* fullIwasawaRing) :
      fullIwasawaRing →+* fullIwasawaRing)] katoNATH M T ρ₁ hc₁ q :=
  LinearEquiv.ofBijective (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁)
    (katoPsiTwH_bijective M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁)

theorem katoPsiTwEquiv_apply (x : katoNATH M T ρ₀ hc₀ q) :
    katoPsiTwEquiv M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x =
      katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x := rfl

end ZInQ.Contrib.K16KatoTwist

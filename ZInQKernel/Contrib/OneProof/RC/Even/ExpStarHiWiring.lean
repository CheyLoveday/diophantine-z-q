import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS3Points
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiNative

/-! # hi wiring: the character of the root and the rational meeting map `V(τ′)`

* `quadChar_ctrlCharEmb`: for the constituent's root `s ∈ ℚ(ζ_D)` (`s² = q`), the quadratic character of
  `ctrlCharEmb D s` is the constituent's Galois character `ctrlCharChi D s`.
* `tauPrimeEquiv`: `τ′` as a `ℤ₂`-linear isomorphism `T₂(E^h) ≃ T₂E′`, and `V2TauPrime` its base change
  `V₂(E^h) ≃ ℚ₂ ⊗ T₂E′`, with the twisted equivariance `V2TauPrime_equivariant`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open WeierstrassCurve ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

section Character

/-- **The character of the root**: the quadratic character of `s′ = ctrlCharEmb D s` is the constituent's Galois
character `ctrlCharChi D s` (so `χ_{s′} = ψ_s ∘ katoCycD D` by `ctrlCharChi_eq_psi`). -/
theorem quadChar_ctrlCharEmb {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q)
    (hs' : ctrlCharEmb D s ^ 2 = (q : katoGTOmega)) (hs0' : ctrlCharEmb D s ≠ 0) :
    quadChar (ctrlCharEmb D s) hs' hs0' = ctrlCharChi D s hs q hs2 := by
  refine MonoidHom.ext fun σ => Units.ext ?_
  have h1 := quadChar_smul (ctrlCharEmb D s) hs' hs0' σ
  rw [ctrlCharChi_smul D s hs q hs2 σ] at h1
  have h3 : (((quadChar (ctrlCharEmb D s) hs' hs0' σ : ℤˣ) : ℤ) : katoGTOmega) * ctrlCharEmb D s =
      (((ctrlCharChi D s hs q hs2 σ : ℤˣ) : ℤ) : katoGTOmega) * ctrlCharEmb D s := by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, h1]
  exact Int.cast_injective (mul_right_cancel₀ hs0' h3)

end Character

section Meeting

attribute [local instance] decEqQ2bar hasExt_gp2 FinSys.md

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) ((h : ℤ) : ℚ))

/-- `τ′` as an isomorphism `T₂(E^h) ≃ T₂E′`. -/
def tauPrimeEquiv : T2Carrier (ellE ℓ h) ≃ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega :=
  (tateTwistR hh hr).symm.trans (tateBridge (Ecurve ℓ)).symm

theorem tauPrimeEquiv_apply (t : T2Carrier (ellE ℓ h)) : tauPrimeEquiv hh hr t = tauPrime hh hr t := rfl

/-- **The rational meeting map** `V(τ′) : V₂(E^h) ≃ ℚ₂ ⊗ T₂E′`. -/
def V2TauPrime : V2Carrier (ellE ℓ h) ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega :=
  LinearEquiv.baseChange ℤ_[2] ℚ_[2] _ _ (tauPrimeEquiv hh hr)

theorem V2TauPrime_tmul (a : ℚ_[2]) (t : T2Carrier (ellE ℓ h)) :
    V2TauPrime hh hr (a ⊗ₜ t) = a ⊗ₜ tauPrime hh hr t := rfl

/-- **Twisted equivariance of `V(τ′)`**: `V(τ′) ∘ ρ_{V₂(E^h)}(g) = χ(g) · (ρ_{E′}(ι g) ⊗ 1) ∘ V(τ′)`. -/
theorem V2TauPrime_equivariant {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega)) (hs0 : s ≠ 0)
    (hrs : r = katoQbarEquiv s) (g : GK 2 ⊥) (v : V2Carrier (ellE ℓ h)) :
    V2TauPrime hh hr (v2Rho (ellE ℓ h) g v) =
      ((((quadChar s hs hs0 (katoLCIota (g : GQp 2)) : ℤˣ) : ℤ) : ℚ_[2])) •
        ((ellTateRep (Ecurve ℓ) katoGTOmega (katoLCIota (g : GQp 2))).toLinearMap.baseChange ℚ_[2])
          (V2TauPrime hh hr v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    rw [v2Rho_tmul, V2TauPrime_tmul, V2TauPrime_tmul, tauPrime_equivariant hh hr hs hs0 hrs g t,
      LinearMap.baseChange_tmul, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul ℤ_[2],
      Int.cast_smul_eq_zsmul ℚ_[2]]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]

end Meeting

end ZInQ.Manuscript.RC.Even.ExpStar

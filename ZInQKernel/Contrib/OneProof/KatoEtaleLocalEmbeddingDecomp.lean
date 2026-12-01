import ZInQKernel.Contrib.OneProof.KatoEtaleLocalEmbedding
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.OneProof.GaloisX1Local

/-! # The decomposition map at `2` is the local map of the Galois-group package

The local coefficient form embeds `ℚ̄ → Ω₂` by `katoLEEmb = qbarEmb (Ωp 2)` (`katoLEEmb_eq`). With
that embedding the decomposition map `katoLCIota : Gal(Ω₂/ℚ₂) →* Gal(ℚ̄/ℚ)` is the package's
`galToQbar ℚ_[2] (Ωp 2)`, so for every finite set `S` of rational primes with `2 ∈ S`, restricting to
`K_S` gives the local map at the place `2`: `resKS S ∘ katoLCIota = φvS S (placeTwo S h2)`.

## Main statements

* `katoLEIota_eq_galToQbar`: `katoLCIota σ = galToQbar ℚ_[2] (Ωp 2) σ`.
* `katoLEResKS_comp_iota`: `(resKS S).comp katoLCIota = locMap S 2`.
* `katoLEResKS_iota_eq_φvS`, `katoLEResKS_comp_iota_eq_φvS`: the same with `φvS S (placeTwo S h2)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.GaloisPT

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar

/-- The decomposition map at `2` is the package's `galToQbar ℚ_[2] (Ωp 2)`. -/
theorem katoLEIota_eq_galToQbar (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    katoLCIota σ = galToQbar ℚ_[2] (Ωp 2) σ := by
  ext y
  apply (algebraMap katoGTOmega katoLCOmega2).injective
  rw [katoLCIota_apply]
  change σ (katoLEEmb y) = katoLEEmb (galToQbar ℚ_[2] (Ωp 2) σ y)
  rw [katoLEEmb_eq]
  change σ ((((qbarEquiv (Ωp 2)).symm y : algebraicClosure ℚ (Ωp 2))) : Ωp 2) =
    (((qbarEquiv (Ωp 2)).symm (galToQbar ℚ_[2] (Ωp 2) σ y) : algebraicClosure ℚ (Ωp 2)) : Ωp 2)
  rw [galToQbar_apply, AlgEquiv.symm_apply_apply,
    ZInQ.Manuscript.RC.Even.coe_galRestrictQbar_apply]

/-- Restricted to `K_S`, the decomposition map at `2` is the local map `locMap S 2`. -/
theorem katoLEResKS_iota (S : Finset ℕ) (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    resKS S (katoLCIota σ) = locMap S 2 σ := by
  rw [katoLEIota_eq_galToQbar]
  rfl

/-- `(resKS S).comp katoLCIota = locMap S 2`. -/
theorem katoLEResKS_comp_iota (S : Finset ℕ) :
    (resKS S).comp katoLCIota = locMap S 2 :=
  MonoidHom.ext (katoLEResKS_iota S)

/-- The decomposition map at `2`, restricted to `K_S`, is `φvS S (placeTwo S h2)`. -/
theorem katoLEResKS_iota_eq_φvS (S : Finset ℕ) (h2 : 2 ∈ S) (σ : GvS S (placeTwo S h2)) :
    resKS S (katoLCIota σ) = φvS S (placeTwo S h2) σ := by
  rw [φvS_apply]
  exact katoLEResKS_iota S σ

/-- `resKS S ∘ katoLCIota = φvS S (placeTwo S h2)` as monoid homomorphisms. -/
theorem katoLEResKS_comp_iota_eq_φvS (S : Finset ℕ) (h2 : 2 ∈ S) :
    (resKS S).comp katoLCIota = (φvS S (placeTwo S h2)).toMonoidHom :=
  MonoidHom.ext (katoLEResKS_iota_eq_φvS S h2)

end ZInQ.Manuscript.RC.KatoSupport

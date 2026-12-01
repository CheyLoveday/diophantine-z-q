import ZInQKernel.Contrib.OneProof.K16Kato134IVV

/-!
# Irreducibility of `V₂E` from Serre's open-image leaf

The untwisted instance of Kato 13.4 (iv) (`k134_kato_iv` at the trivial character): for `E` without CM,
Serre's open-image statement (4) at `ℓ = 2` makes `ℚ₂ ⊗ T₂E` an irreducible `Gal(ℚ̄/ℚ)`-representation. This is
the semisimplicity input for the identification of the newform's representation with `V₂E(−1)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16Kato134IVV
  ZInQ.Contrib.K16KatoTwist

/-- The twist of the Tate representation by the trivial character is the Tate representation (PROVED). -/
theorem katoRTTwistRep_one (E : WeierstrassCurve ℚ) (σ : Gal(Qb/ℚ)) :
    katoRTTwistRep E 1 σ = (ellTateRep E Qb σ : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) := by
  simp [katoRTTwistRep]

/-- **`ℚ₂ ⊗ T₂E` is irreducible** (PROVED from Serre's open-image leaf and `EllNoCMQbar`): a `ℚ₂`-subspace
stable under the base change of every `ρ_E(σ)` is `⊥` or `⊤`. -/
theorem ellTate_baseChange_irreducible (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hS : SerreOpenImage2 E) (hE : EllNoCMQbar E)
    (W : Submodule ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] (ellTate E katoGTOmega)))
    (hW : ∀ σ : Gal(Qb/ℚ), ∀ v ∈ W,
      LinearMap.baseChange ℚ_[2] (ellTateRep E Qb σ : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) v ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  k134_kato_iv E hS hE 1 W fun σ v hv => by rw [katoRTTwistRep_one]; exact hW σ v hv

end ZInQ.Manuscript.RC.Even.Assembled

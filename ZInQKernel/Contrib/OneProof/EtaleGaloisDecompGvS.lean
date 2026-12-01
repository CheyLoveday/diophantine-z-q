import ZInQKernel.Contrib.OneProof.EtaleGaloisLocalCq

/-! # The decomposition map at `2` is the local map `G_2 → G_S`

`etaleGaloisLocPi M = resKS ∘ ι : Gal(Ω₂/ℚ₂) → G_S` (`Ω₂ = katoLCOmega2 = AlgebraicClosure ℚ_[2]`,
`ι = katoLCIota` restricting along the chosen embedding `ℚ̄ ⟶ Ω₂`) is the local map
`locMap (k16S M) 2 : Gp 2 → G_S` of `GaloisMaxUnramified` (restriction along
`qbarEmb (Ωp 2) : ℚ̄ → Ω_2`), provided the two embeddings `ℚ̄ → Ω₂` agree (`hj`). Here
`Ωp 2 = AlgebraicClosure ℚ_[2] = katoLCOmega2` and `Gp 2 = Gal(Ω₂/ℚ₂)` literally; the six-term
`GvS S (placeTwo S h2)` is `Gp 2` and `φvS S v σ = locMap S v.1 σ` (`φvS_apply`), both by `rfl`.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.GaloisPT

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

variable (M : ℕ)

/-- **`etaleGaloisDecomp_eq_GvS`** (conditional on the embedding `hj`): `resKS ∘ ι = locMap _ 2`. -/
theorem etaleGaloisDecomp_eq_GvS
    (hj : algebraMap katoGTOmega katoLCOmega2 = (qbarEmb (Ωp 2)).toRingHom) :
    etaleGaloisLocPi M = locMap (k16S M) 2 := by
  ext σ x
  apply (qbarEmb (Ωp 2)).injective
  have h1 : qbarEmb (Ωp 2) ((locMap (k16S M) 2 σ x : KS (k16S M)) : Qbar) =
      σ (qbarEmb (Ωp 2) (x : Qbar)) :=
    qbarEmb_locMapGen ℚ_[2] (Ωp 2) (k16S M) σ x
  have h2 : ((etaleGaloisLocPi M σ x : KS (k16S M)) : Qbar) = katoLCIota σ (x : Qbar) :=
    coe_resKS_apply (k16S M) (katoLCIota σ) x
  have h3 := katoLCIota_apply σ (x : Qbar)
  rw [hj] at h3
  change qbarEmb (Ωp 2) _ = qbarEmb (Ωp 2) _
  rw [h1, h2]
  exact h3

/-- Pointwise form. -/
theorem etaleGaloisDecomp_eq_GvS_apply
    (hj : algebraMap katoGTOmega katoLCOmega2 = (qbarEmb (Ωp 2)).toRingHom)
    (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    etaleGaloisLocPi M σ = locMap (k16S M) 2 σ :=
  DFunLike.congr_fun (etaleGaloisDecomp_eq_GvS M hj) σ

end ZInQ.Contrib.EtaleGaloisComparison

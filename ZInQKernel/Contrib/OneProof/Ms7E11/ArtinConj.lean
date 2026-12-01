import ZInQKernel.Contrib.CloudB3E1RingClass.Order
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Conjugate
import ZInQKernel.Contrib.OneProof.Ms7E11.RingClassConj

/-!
# The Galois-side bridge `ArtinConjCompat` for the ring class fields in `K_S`

For a quadratic field `K`, an order `ℤ + f𝒪_K` and an actual complex conjugation `Cc` of `K̄`
whose restriction `κ` to `K` is nontrivial, the restriction `G_{K,S} → Gal(H_f/K)` turns the
conjugation `g ↦ τ g τ⁻¹` into inversion (`ringClassRes_conj_eq_inv`). With the inversion of
`Pic(ℤ + f𝒪_K)` under conjugation, this is the bridge `ArtinConjCompat` at the ring-class
Artin isomorphism `ringClassPicEquiv` and the restriction `ringClassRes`
(`artinConjCompat_ringClass`): the Galois half of Cox, Lemma 9.3.
-/

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3E1RingClass

namespace ZInQ.Contrib.OneProof.Ms7E11

variable {K : Type} [Field K] [NumberField K]

/-- **Conjugation by an actual complex conjugation inverts the ring-class Galois group.** -/
theorem ringClassRes_conj_eq_inv (hK : Module.finrank ℚ K = 2) (f : ℕ) (hf : f ≠ 0)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (f : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj K S) (hκ : Cc.κ ≠ RingEquiv.refl K)
    (g : ZInQ.Manuscript.RC.SelmerComplex.GKS K S) :
    ringClassRes f hf S hS (Cc.conj g) = (ringClassRes f hf S hS g)⁻¹ := by
  rw [← map_inv]
  apply AlgEquiv.ext
  intro y
  apply Subtype.ext
  rw [ringClassRes]
  erw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  exact conj_apply_eq_symm_apply hK Cc.κ hκ (ringClassOrder (K := K) f hf)
    (ringClassFieldOf f hf S hS) (ringClassFieldOfEquiv f hf S hS)
    (ZInQ.Manuscript.RC.CoefModules.tauS K Cc.κ Cc.τ Cc.hτ S Cc.hS)
    (ZInQ.Manuscript.RC.CoefModules.tauS_algebraMap K Cc.κ Cc.τ Cc.hτ S Cc.hS) g y.2

/-- **The bridge `ArtinConjCompat` for the ring class field of `ℤ + f𝒪_K` in `K_S`**: the
ring-class Artin isomorphism intertwines conjugation of classes by `κ` with `g ↦ τ g τ⁻¹`
through the restriction `G_{K,S} → Gal(H_f/K)`. -/
theorem artinConjCompat_ringClass (hK : Module.finrank ℚ K = 2) (f : ℕ) (hf : f ≠ 0)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (f : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj K S) (hκ : Cc.κ ≠ RingEquiv.refl K) :
    Ms7E8.ArtinConjCompat (ringClassOrder (K := K) f hf).toSubalgebra
      (RingEquiv.toRatAlgEquiv Cc.κ)
      (Ms7E8.ringClassOrder_image_eq (K := K) f hf (RingEquiv.toRatAlgEquiv Cc.κ))
      (ringClassPicEquiv f hf S hS).toMonoidHom (ringClassRes f hf S hS) Cc.conj := by
  intro g x hgx
  have : Module.Finite ℤ (ringClassOrder (K := K) f hf).toSubalgebra :=
    (ringClassOrder (K := K) f hf).finite
  have hinv := Ms7E8.classGroup_conj_eq_inv (ringClassOrder (K := K) f hf).toSubalgebra
    (RingEquiv.toRatAlgEquiv Cc.κ) hK (Ms7E8.toRatAlgEquiv_ne_one Cc.κ hκ)
    (Ms7E8.ringClassOrder_image_eq (K := K) f hf (RingEquiv.toRatAlgEquiv Cc.κ)) x
  rw [hinv, map_inv, ← hgx]
  exact ringClassRes_conj_eq_inv hK f hf S hS Cc hκ g

end ZInQ.Contrib.OneProof.Ms7E11

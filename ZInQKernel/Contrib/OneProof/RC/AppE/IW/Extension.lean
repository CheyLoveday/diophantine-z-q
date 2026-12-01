import ZInQKernel.Contrib.OneProof.RC.AppE.IW.FixedField

/-!
# Extending an automorphism of `ℚ̄` to `ℂ`

Every automorphism `τ` of `ℚ̄ = algebraicClosure ℚ ℂ` extends to a ring automorphism of `ℂ`:
apply `τ` to the coefficients of the polynomial ring on a transcendence basis of `ℂ/ℚ̄`, and extend
to the algebraic closure `ℂ` (`IsAlgClosure.equivOfEquiv`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open MvPolynomial

theorem exists_ringEquiv_extend (τ : QbarC ≃ₐ[ℚ] QbarC) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : QbarC, σ (x : ℂ) = ((τ x : QbarC) : ℂ) := by
  classical
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' QbarC ℂ
  let A := Algebra.adjoin QbarC (Set.range v)
  let e : A ≃+* A := hv.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv ι τ.toRingEquiv).trans hv.1.aevalEquiv.toRingEquiv)
  let _ : IsAlgClosure A ℂ := ⟨inferInstance, hv.isAlgebraic⟩
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun x => ?_⟩
  have h1 : (x : ℂ) = algebraMap A ℂ (algebraMap QbarC A x) := rfl
  have h2 : e (algebraMap QbarC A x) = algebraMap QbarC A (τ x) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq]
    exact hv.1.aevalEquiv.commutes (τ x)
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap, h2]
  rfl

end ZInQ.Manuscript.RC.AppE.IW

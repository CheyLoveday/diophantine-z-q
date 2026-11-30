import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.GaloisMaxUnramified
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule

/-!
# The generic tower's `ℚ̄` as the algebraic closure of `ℚ` in `ℚ̄₂`

The generic tower's `ℚ̄` (`katoGTOmega = AlgebraicClosure ℚ`) embeds into `ℚ̄₂ = PadicAlgCl 2` by
`katoLEEmb`, and `σ ∈ G_{ℚ₂}` acts on it through the restriction `katoLCIota σ`. On the other side,
`galRestrictQbar` restricts `σ` to the relative algebraic closure
`algebraicClosure ℚ (PadicAlgCl 2)`.
This file identifies the two pictures, reusing `qbarEquiv` (no new isomorphism is constructed):

* `katoQbarEquiv : katoGTOmega ≃ₐ[ℚ] algebraicClosure ℚ (PadicAlgCl 2)`, the inverse of
  `qbarEquiv (PadicAlgCl 2)`, with `coe_katoQbarEquiv : ↑(katoQbarEquiv x) = katoLEEmb x`;
* `galRestrictQbar_katoQbarEquiv`: for every `σ ∈ G_{ℚ₂}`, `katoQbarEquiv` intertwines
  `katoLCIota σ` with `galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ`; equivalently
  `galRestrictQbar_eq_katoLCIota_conj`, and
  `katoLCIota_eq_galToQbar : katoLCIota = galToQbar ℚ_[2] (PadicAlgCl 2)`;
* `algebraMap_katoLCAlgebraQbar`, `algebraMap_katoLCAlgebraQbar_eq`: the algebra map of
  `katoLCAlgebraQbar` is `katoQbarEquiv` followed by the inclusion into `ℚ̄₂`.

All results are PROVED. Local instance: `katoLCAlgebraQbar`, in section `LCAlgebra` only.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.Even

/-- **The generic tower's `ℚ̄` is the algebraic closure of `ℚ` in `ℚ̄₂`**: the inverse of
`qbarEquiv (PadicAlgCl 2) : algebraicClosure ℚ (PadicAlgCl 2) ≃ₐ[ℚ] ℚ̄`. -/
def katoQbarEquiv : katoGTOmega ≃ₐ[ℚ] ↥(algebraicClosure ℚ (PadicAlgCl 2)) :=
  (qbarEquiv (PadicAlgCl 2)).symm

/-- `katoQbarEquiv⁻¹` is `qbarEquiv (PadicAlgCl 2)`. -/
theorem katoQbarEquiv_symm : katoQbarEquiv.symm = qbarEquiv (PadicAlgCl 2) :=
  AlgEquiv.symm_symm _

/-- **`katoQbarEquiv` is `katoLEEmb`**: `↑(katoQbarEquiv x) = katoLEEmb x` in `ℚ̄₂`. -/
theorem coe_katoQbarEquiv (x : katoGTOmega) :
    ((katoQbarEquiv x : ↥(algebraicClosure ℚ (PadicAlgCl 2))) : PadicAlgCl 2) = katoLEEmb x := by
  rw [katoLEEmb_eq, qbarEmb.eq_1]
  rfl

/-- `katoLEEmb ∘ katoQbarEquiv⁻¹` is the inclusion of the algebraic closure of `ℚ` into `ℚ̄₂`. -/
theorem katoLEEmb_katoQbarEquiv_symm (z : ↥(algebraicClosure ℚ (PadicAlgCl 2))) :
    katoLEEmb (katoQbarEquiv.symm z) = (z : PadicAlgCl 2) := by
  rw [← coe_katoQbarEquiv, AlgEquiv.apply_symm_apply]

/-- The image of `katoLEEmb` is the algebraic closure of `ℚ` in `ℚ̄₂`: `katoLEEmb x` is algebraic
over `ℚ`, and every element of `ℚ̄₂` algebraic over `ℚ` is `katoLEEmb x` for a unique `x`. -/
theorem katoLEEmb_mem_algebraicClosure (x : katoGTOmega) :
    katoLEEmb x ∈ algebraicClosure ℚ (PadicAlgCl 2) := by
  rw [← coe_katoQbarEquiv]
  exact (katoQbarEquiv x).2

/-- Every element of `ℚ̄₂` algebraic over `ℚ` is `katoLEEmb x` for a unique `x`. -/
theorem existsUnique_katoLEEmb_eq {z : PadicAlgCl 2} (hz : z ∈ algebraicClosure ℚ (PadicAlgCl 2)) :
    ∃! x : katoGTOmega, katoLEEmb x = z := by
  refine ⟨katoQbarEquiv.symm ⟨z, hz⟩, katoLEEmb_katoQbarEquiv_symm ⟨z, hz⟩, fun x hx => ?_⟩
  apply katoQbarEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  exact Subtype.ext ((coe_katoQbarEquiv x).trans hx)

section LCAlgebra

attribute [local instance] katoLCAlgebraQbar

/-- The algebra map of `katoLCAlgebraQbar` is `katoLEEmb`. -/
theorem algebraMap_katoLCAlgebraQbar_eq_katoLEEmb (y : katoGTOmega) :
    algebraMap katoGTOmega katoLCOmega2 y = katoLEEmb y :=
  rfl

/-- **`katoLCAlgebraQbar` through the bridge**: its algebra map sends `y` to
`↑(katoQbarEquiv y)`. -/
theorem algebraMap_katoLCAlgebraQbar (y : katoGTOmega) :
    algebraMap katoGTOmega katoLCOmega2 y =
      ((katoQbarEquiv y : ↥(algebraicClosure ℚ (PadicAlgCl 2))) : PadicAlgCl 2) :=
  (coe_katoQbarEquiv y).symm

/-- The algebra map of `katoLCAlgebraQbar` is `katoQbarEquiv` followed by the inclusion, as ring
homomorphisms. -/
theorem algebraMap_katoLCAlgebraQbar_eq :
    algebraMap katoGTOmega katoLCOmega2 =
      (algebraicClosure ℚ (PadicAlgCl 2)).val.toRingHom.comp
        katoQbarEquiv.toRingEquiv.toRingHom :=
  RingHom.ext algebraMap_katoLCAlgebraQbar

end LCAlgebra

/-- **Galois compatibility**: for every `σ ∈ G_{ℚ₂}`, the restriction of `σ` to the algebraic
closure of `ℚ` in `ℚ̄₂` corresponds to `katoLCIota σ`:
`galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ (katoQbarEquiv x) = katoQbarEquiv (katoLCIota σ x)`. -/
theorem galRestrictQbar_katoQbarEquiv (σ : PadicAlgCl 2 ≃ₐ[ℚ_[2]] PadicAlgCl 2) (x : katoGTOmega) :
    galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ (katoQbarEquiv x) = katoQbarEquiv (katoLCIota σ x) := by
  apply Subtype.ext
  rw [coe_galRestrictQbar_apply, coe_katoQbarEquiv, coe_katoQbarEquiv]
  exact (katoLCIota_apply σ x).symm

/-- The Galois compatibility through `katoQbarEquiv⁻¹`:
`katoQbarEquiv⁻¹ (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ z) = katoLCIota σ (katoQbarEquiv⁻¹ z)`. -/
theorem katoQbarEquiv_symm_galRestrictQbar (σ : PadicAlgCl 2 ≃ₐ[ℚ_[2]] PadicAlgCl 2)
    (z : ↥(algebraicClosure ℚ (PadicAlgCl 2))) :
    katoQbarEquiv.symm (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ z) =
      katoLCIota σ (katoQbarEquiv.symm z) := by
  apply katoQbarEquiv.injective
  rw [AlgEquiv.apply_symm_apply, ← galRestrictQbar_katoQbarEquiv, AlgEquiv.apply_symm_apply]

/-- `galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ` is `katoLCIota σ` conjugated by `katoQbarEquiv`. -/
theorem galRestrictQbar_eq_katoLCIota_conj (σ : PadicAlgCl 2 ≃ₐ[ℚ_[2]] PadicAlgCl 2) :
    galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ =
      (katoQbarEquiv.symm.trans (katoLCIota σ)).trans katoQbarEquiv := by
  refine AlgEquiv.ext fun z => ?_
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← galRestrictQbar_katoQbarEquiv,
    AlgEquiv.apply_symm_apply]

/-- **`katoLCIota` is `galToQbar ℚ_[2] (PadicAlgCl 2)`**: the restriction to the generic tower's
`ℚ̄` through `katoLEEmb` is the restriction to `ℚ̄` through `qbarEquiv`. -/
theorem katoLCIota_eq_galToQbar : katoLCIota = galToQbar ℚ_[2] (PadicAlgCl 2) := by
  refine MonoidHom.ext fun σ => AlgEquiv.ext fun x => ?_
  rw [galToQbar_apply]
  change _ = qbarEquiv (PadicAlgCl 2)
    (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ (katoQbarEquiv x))
  rw [galRestrictQbar_katoQbarEquiv]
  exact ((qbarEquiv (PadicAlgCl 2)).apply_symm_apply _).symm

end ZInQ.Manuscript.RC.KatoSupport

import ZInQKernel.Contrib.OneProof.EtaleGaloisLocTwist

/-! # The local comparison is the field-level comparison after `θ`

`etaleGaloisLocSheafTheta M N : g_U^* F_N ≅ E₂⁻¹(Res N)` is the sheaf-level `θ` (from its Galois form
`etaleGaloisLocTheta`). The field-level comparison for the sheaf `(Res N)~ = E₂⁻¹(Res N)` on
`Spec ℚ₂` is `etaleGaloisFieldCq` (`etaleCohomologyEquiv` with the counit of `E₂`).
**`etaleGaloisLocCq_theta`**: `Sheaf.H.map θ ∘ etaleGaloisLocCq = etaleGaloisFieldCq`; it uses
`etaleGaloisLocTwist_eq_id`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Abelian

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.GaloisPT

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ etaleGaloisE2_additive

variable (M : ℕ) [NeZero M]

/-- **θ** (sheaf level): `g_U^* F_N ≅ E₂⁻¹(Res N)`, natural in `N`. -/
def etaleGaloisLocSheafTheta (N : DiscreteModCat (GS (k16S M))) :
    (etaleInverseImage (katoRUg M)).obj ((k16SModuleSheaf M).obj N) ≅
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj ((etaleGaloisLocRes M).obj N) :=
  (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.app _ ≪≫
    (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.mapIso ((etaleGaloisLocTheta M).app N)

/-- The field-level comparison `H^q(G₂, A) → H^q(Spec ℚ₂, Ã)` for a discrete `G₂`-module `A`. -/
def etaleGaloisFieldCq (A : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (q : ℕ) :
    Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) A q →+
      Sheaf.H ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj A) q where
  toFun y := (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).symm
    (y.comp (Ext.mk₀ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).counitInv.app A)) (add_zero q))
  map_zero' := by simp
  map_add' a b := by simp

theorem etaleGaloisLoc_theta_counit (N : DiscreteModCat (GS (k16S M))) :
    (etaleGaloisLocTheta M).inv.app N ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map (etaleGaloisLocSheafTheta M N).hom =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).counitInv.app ((etaleGaloisLocRes M).obj N) := by
  have t := (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor_unit_comp
    ((etaleInverseImage (katoRUg M)).obj ((k16SModuleSheaf M).obj N))
  have n := (etaleSheafEquiv ℚ_[2] katoLCOmega2).counitInv.naturality ((etaleGaloisLocTheta M).hom.app N)
  have hu : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).unit.app
      ((etaleInverseImage (katoRUg M)).obj ((k16SModuleSheaf M).obj N))) =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).counitInv.app ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.obj
        ((etaleInverseImage (katoRUg M)).obj ((k16SModuleSheaf M).obj N))) := by
    exact (Category.comp_id _).symm.trans ((whisker_eq _ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).counitIso.hom_inv_id_app _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker t _).trans (Category.id_comp _))))
  refine (whisker_eq _ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map_comp _ _)).trans ?_
  refine (whisker_eq _ (eq_whisker hu _)).trans ?_
  refine (whisker_eq _ n.symm).trans ?_
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- **`etaleGaloisLocCq_theta`**: after `θ`, the local comparison is the field-level comparison for
`(Res N)~`. -/
theorem etaleGaloisLocCq_theta (N : DiscreteModCat (GS (k16S M))) (q : ℕ)
    (y : Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ((etaleGaloisLocRes M).obj N) q) :
    Sheaf.H.map (etaleGaloisLocSheafTheta M N).hom q (etaleGaloisLocCq M N q y) =
      etaleGaloisFieldCq ((etaleGaloisLocRes M).obj N) q y := by
  apply (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).injective
  rw [etaleCohomologyEquiv_ratTwo_natural, etaleCohomologyEquiv_etaleGaloisLocCq,
    etaleGaloisLocTwist_eq_id, Ext.mk₀_id_comp]
  change _ = (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q) ((etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).symm
    (y.comp (Ext.mk₀ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).counitInv.app ((etaleGaloisLocRes M).obj N)))
      (add_zero q)))
  rw [AddEquiv.apply_symm_apply, Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (by omega),
    Ext.mk₀_comp_mk₀, etaleGaloisLoc_theta_counit]

end ZInQ.Contrib.EtaleGaloisComparison

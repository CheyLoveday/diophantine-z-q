import ZInQKernel.Contrib.OneProof.EtaleGaloisLocRUPrime
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocTheta

/-! # Bridges between `R_U′`, `R_U` on `Sheaf.H`, and the two forms of `θ`

* `katoRUPrime_link`: on `Sheaf.H`, `R_U′` is `R_U` (`katoRUSheafH`) followed by `Sheaf.H.map θ_X`
  (definitional, plus naturality of `etaleHqEquivSheafH`).
* `etaleGaloisLocSheafTheta_eq_thetaX`: at `X = k16Infl N`, the `θ` of `etaleGaloisLocCq_theta` is
  `θ_X` followed by `E₂⁻¹` of the (identity-component) inflation isomorphism.
No named hypothesis is used.
-/

open CategoryTheory

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.MilneII29Printed

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (M : ℕ) [NeZero M]

/-- **(a)** `link_T ∘ R_U′ = Sheaf.H.map θ_X ∘ katoRUSheafH ∘ link_U`. -/
theorem katoRUPrime_link (q : ℕ) (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (x : (katoK16HqU ℚ M q).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X)) :
    etaleHqEquivSheafH (AlgebraicGeometry.Spec (CommRingCat.of ℚ_[2])) q
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj X))
        ((katoRUPrime M q X).hom x) =
      Sheaf.H.map (etaleGaloisLocThetaX M X).hom q
        (katoRUSheafH M q _ (katoK16HqU_equiv_sheafH M q _ x)) := by
  rw [katoRUSheafH_apply]
  exact etaleHqEquivSheafH_natural (AlgebraicGeometry.Spec (CommRingCat.of ℚ_[2])) q
    (etaleGaloisLocThetaX M X).hom (((katoRU M q).app _).hom x)

/-- **(b)** The two forms of `θ` at `X = k16Infl N`. -/
theorem etaleGaloisLocSheafTheta_eq_thetaX (N : DiscreteModCat (ZInQ.Contrib.GaloisPT.GS (k16S M))) :
    (etaleGaloisLocSheafTheta M N).hom =
      (etaleGaloisLocThetaX M ((k16Infl M).obj N)).hom ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((etaleGaloisLocInflIso M).hom.app N) := by
  have h : (etaleGaloisLocTheta M).hom.app N =
      (etaleGaloisLocPsi M).hom.app ((k16Infl M).obj N) ≫ (etaleGaloisLocInflIso M).hom.app N :=
    (Category.id_comp _).trans rfl
  refine (whisker_eq _ ((congrArg (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map h).trans
    ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map_comp _ _))).trans ?_
  exact (Category.assoc _ _ _).symm

end ZInQ.Contrib.EtaleGaloisComparison

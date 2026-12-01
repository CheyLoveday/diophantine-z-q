import ZInQKernel.Contrib.OneProof.KatoEtaleGenericPointAt2
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKato

/-! # The local restriction at `2` on the glue's limits

Notation as in `KatoEtaleGenericPointAt2`: `Y = Spec ℤ[1/2]`, `U = Spec ℤ[1/(2M)]`,
`j : U ⟶ Y`, `g : Spec ℚ₂ ⟶ Y`.

* `katoGPDerivedLoc`, `katoGPDerivedLoc_naturality`: restriction of derived sections along `g`,
  `RΓ(Y, F[0]) ⟶ RΓ(Spec ℚ₂, (g^* F)[0])`, natural in the sheaf `F` on `Y`.
* `katoGPLocTerm q : F ↦ H^q(Spec ℚ₂, g^* j_* F)` (additive) and the natural transformation
  `katoGPLocResNat q : H^q(Y, j_* -) ⟶ katoGPLocTerm q` on all abelian sheaves on `U`.
* `katoGPLocTermIso`: on `galoisSheaf N`, `katoGPLocTerm q` is `H^q(Spec ℚ₂, (Res_ι N)~)`
  (generic-point comparison), and `katoGPLocResNat_galois`: the transformation is then the local
  restriction `katoGPLocRes` of the coefficient form.
* `katoGPLocLim q`: the `Λ`-linear (`Λ = cycIwasawaRing`) map of limits from the glue's
  `lim_k H^q(Y, j_* galoisSheaf (A_k ⊗ ℤ[Γ_k]))` (`katoCKLim`) to
  `lim_k H^q(Spec ℚ₂, g^* j_* galoisSheaf (A_k ⊗ ℤ[Γ_k]))` (`katoGPLocLimTarget`);
  `katoGPLocKato`: after base change to a `Λ`-algebra `R` in which `2` is a unit, as an `R`-linear
  map on `R ⊗_KatoLam 𝐇^q` (through `katoCKLimEquivKato`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR

section Derived

/-- Restriction of derived sections along `g`, in degree zero:
`RΓ(Y, F[0]) ⟶ RΓ(Spec ℚ₂, (g^* F)[0])`. -/
def katoGPDerivedLoc (F : EtaleAb katoTowY) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero katoTowY F)) ⟶
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ ((etaleInverseImage katoGPg).obj F))) :=
  (etaleDerivedPullbackSections katoGPg).app _ ≫
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      (etaleFBCInverseImageDegreeZero katoGPg F).hom

theorem katoGPDerivedLoc_naturality {F F' : EtaleAb katoTowY} (a : F ⟶ F') :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap katoTowY a)) ≫
        katoGPDerivedLoc F' =
      katoGPDerivedLoc F ≫ (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((etaleInverseImage katoGPg).map a))) := by
  have h1 := etaleDerivedPullbackSections_naturality katoGPg
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap katoTowY a))
  have h2 := etaleFBCInverseImageDegreeZero_naturality katoGPg a
  unfold katoGPDerivedLoc
  rw [reassoc_of% h1, ← Functor.map_comp, h2, Functor.map_comp, Category.assoc]

end Derived

section Term

variable (M : ℕ) [NeZero M]

/-- `F ↦ H^q(Spec ℚ₂, g^* j_* F)` on abelian sheaves on `U`. -/
abbrev katoGPLocTerm (q : ℤ) : EtaleAb (katoTowU M) ⥤ AddCommGrpCat.{0} :=
  etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙ etaleInverseImage katoGPg ⋙
    etaleK16DegreeZeroFunctor (Spec (CommRingCat.of ℚ_[2])) ⋙ DerivedCategory.Plus.Q ⋙
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{0} q

/-- `katoGPLocTerm q` is additive. -/
instance katoGPLocTerm_additive (q : ℤ) : (katoGPLocTerm M q).Additive := by
  have := katoK16Add_deg0 (Spec (CommRingCat.of ℚ_[2]))
  have := katoK16Add_Q (Spec (CommRingCat.of ℚ_[2]))
  have := katoK16Add_gamma (Spec (CommRingCat.of ℚ_[2]))
  have := katoK16Add_iota
  have : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).Additive := inferInstance
  infer_instance

/-- **The local restriction at `2`** on `H^q(Y, j_* F)`, natural in the abelian sheaf `F` on
`U`: `H^q(Y, j_* F) ⟶ H^q(Spec ℚ₂, g^* j_* F)`. -/
def katoGPLocResNat (q : ℤ) : k16TermJ (katoFullOpen ℚ M) q ⟶ katoGPLocTerm M q where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map (DerivedCategory.Plus.ι.map
    (katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj F)))
  naturality F F' a := by
    have h := congrArg (fun φ => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
      (DerivedCategory.Plus.ι.map φ))
      (katoGPDerivedLoc_naturality ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map a))
    simp only [Functor.map_comp] at h
    exact h

end Term

section Galois

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

variable (M : ℕ) [NeZero M]

/-- On sheaves `galoisSheaf N`, `katoGPLocTerm q` is `H^q(Spec ℚ₂, (Res_ι N)~)`, naturally in `N`. -/
def katoGPLocTermIso (q : ℤ) :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙ katoGPLocTerm M q ≅
      katoLCResDecomp ⋙ katoLCCoeffFun ⋙ DerivedCategory.Plus.ι ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{0} q :=
  Functor.isoWhiskerRight (katoGPSheafIso M)
    (etaleK16DegreeZeroFunctor (Spec (CommRingCat.of ℚ_[2])) ⋙ DerivedCategory.Plus.Q ⋙
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{0} q)

/-- On `galoisSheaf N`, the local restriction `katoGPLocResNat` is the local restriction
`katoGPLocRes` of the coefficient form. -/
theorem katoGPLocResNat_galois (q : ℤ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGPLocResNat M q).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGPLocTermIso M q).hom.app N =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
        (DerivedCategory.Plus.ι.map (katoGPLocRes M N)) := by
  refine ((DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map_comp _ _).symm.trans ?_
  refine congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
    ((DerivedCategory.Plus.ι.map_comp _ _).symm.trans ?_)
  refine congrArg DerivedCategory.Plus.ι.map ?_
  change ((etaleDerivedPullbackSections katoGPg).app _ ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map _) ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map _ = _
  exact (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k)
    ((etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map_comp _ _).symm)

end Galois

section Limit

open ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone
  ZInQ.Manuscript.RC.K16Shapiro

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)

/-- The local limit `lim_k H^q(Spec ℚ₂, g^* j_* galoisSheaf (A_k ⊗ ℤ[Γ_k]))` for the glue's
coefficient sheaves, with its `Λ`-action (`[γ]` acting through translation by `γ⁻¹`). -/
abbrev katoGPLocLimTarget : Submodule cycIwasawaRing
    (∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
      (katoGPLocTerm M (q : ℤ)) k) :=
  seqLim (lamTrans (katoGPLocTerm M (q : ℤ)) (katoGL_hc M E χ hχ))

/-- **The local restriction at `2` on the glue's limit**: the `Λ`-linear map
`lim_k H^q(Y, j_* galoisSheaf (A_k ⊗ ℤ[Γ_k])) ⟶ lim_k H^q(Spec ℚ₂, g^* j_* galoisSheaf (A_k ⊗ ℤ[Γ_k]))`. -/
def katoGPLocLim : katoCKLim M E χ hχ q →ₗ[cycIwasawaRing] katoGPLocLimTarget M E χ hχ q :=
  seqLimMap _ _ (lamMap (katoGPLocResNat M (q : ℤ)))
    (lamMap_isSeqHom (katoGL_hc M E χ hχ) (katoGPLocResNat M (q : ℤ)))

theorem katoGPLocLim_apply_coe (x : katoCKLim M E χ hχ q) (k : ℕ) :
    ((katoGPLocLim M E χ hχ q x : katoGPLocLimTarget M E χ hχ q) :
        ∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
          (katoGPLocTerm M (q : ℤ)) k) k =
      ((katoGPLocResNat M (q : ℤ)).app (katoGLX M E χ hχ k)).hom
        ((x : ∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
          (k16TermJ (katoFullOpen ℚ M) (q : ℤ)) k) k) :=
  rfl

attribute [local instance] katoCKAlgOfCyc katoCKAlgLamOfCyc

variable (R : Type) [CommRing R] [Algebra cycIwasawaRing R] (h2 : IsUnit (2 : R))

/-- **The local restriction in Kato's terms**: for a `cycIwasawaRing`-algebra `R` in which `2` is a
unit, `R ⊗_KatoLam 𝐇^q ≃ R ⊗ lim_k H^q(Y, j_*(A_k ⊗ ℤ[Γ_k])~) ⟶
R ⊗ lim_k H^q(Spec ℚ₂, g^* j_*(A_k ⊗ ℤ[Γ_k])~)`. -/
def katoGPLocKato :
    R ⊗[KatoLam] katoCKH M E χ hχ q →ₗ[R] R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ q :=
  LinearMap.baseChange R (katoGPLocLim M E χ hχ q) ∘ₗ
    (katoCKLimEquivKato M E χ hχ q R h2).symm.toLinearMap

end Limit

end ZInQ.Manuscript.RC.KatoSupport

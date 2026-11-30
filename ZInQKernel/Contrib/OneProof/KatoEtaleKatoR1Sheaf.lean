import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1SheafLeft
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1SheafRight
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1SheafPoint

/-! # The R1 sheaf identity on `Spec ℚ₂`

Notation as in `KatoEtaleKatoLocalR1`: `Y = Spec ℤ[1/2]`, `π : Y_n ⟶ Y`, `g : Spec ℚ₂ ⟶ Y`,
`E = etaleSheafEquiv ℚ₂ Ω₂`, `X = j_* galoisSheaf (N ⊗ ℤ[G_n])`.

* `katoR1S_ext`: two maps `g^* X ⟶ E^{-1} Z` agree if their values on unit images agree at every
  `Ω₂`-point (adjunction `g^* ⊣ g_*` and the description of sections of `E^{-1} Z`).
* `katoR1S_equiv`: `a • f(θ • v) = c • f(v)` for an equivariant `f` and `a θ = c`.
* `katoR1_sheaf` **(the R1 sheaf identity)**: there is `τ ∈ G_n` with
  `katoKLR1Left ≫ E^{-1}(katoGPIso ⊗ ℤ[G_n]) = katoGPSheafIso ≫ E^{-1}(katoLCResTensorIso⁻¹) ≫
  E^{-1}(translation by τ)`. The values of both sides on unit images are computed in
  `katoR1S_left` and `katoR1S_right`, and compared by the point identity `katoR1S_point` and the
  equivariance of sections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

/-- Maps `g^* X ⟶ E^{-1} Z` agree once they agree on the values of unit images. -/
theorem katoR1S_ext {Y : Scheme.{0}}
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ_[2])) Y)
    (X : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0})
    (Z : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (L R : (etaleInverseImage g).obj X ⟶ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj Z)
    (h : ∀ (W : Y.Etale) (b : X.obj.obj (op W))
      (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange g).obj W)),
      (((L.hom.app (op ((etaleBaseChange g).obj W))).hom
          ((((etaleInverseImageAdjunction g).unit.app X).hom.app (op W)).hom b) :
          (galAction ℚ_[2] katoLCOmega2).equivariantMaps Z.obj ((etaleBaseChange g).obj W)).1 w) =
        (((R.hom.app (op ((etaleBaseChange g).obj W))).hom
          ((((etaleInverseImageAdjunction g).unit.app X).hom.app (op W)).hom b) :
          (galAction ℚ_[2] katoLCOmega2).equivariantMaps Z.obj ((etaleBaseChange g).obj W)).1 w)) :
    L = R := by
  apply ((etaleInverseImageAdjunction g).homEquiv X ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj Z)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext1
  refine NatTrans.ext (funext fun W => ?_)
  induction W with | op W => ?_
  ext b
  exact Subtype.ext (funext fun w => h W b w)

/-- Equivariance step: `a • f(θ • v) = c • f(v)` for an equivariant `f` when `a θ = c`. -/
theorem katoR1S_equiv {X : (Spec (CommRingCat.of ℚ)).Etale}
    (A : Action AddCommGrpCat.{0} (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (f : Fib ℚ katoGTOmega X → A.V)
    (hf : ∀ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : Fib ℚ katoGTOmega X),
      f ((galAction ℚ katoGTOmega).smul σ t) = (A.ρ σ).asHom.hom (f t))
    (v : Fib ℚ katoGTOmega X) (a θ c : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (h : a * θ = c) :
    (A.ρ a).asHom.hom (f ((galAction ℚ katoGTOmega).smul θ v)) = (A.ρ c).asHom.hom (f v) := by
  rw [hf θ v, ← rho_mul_apply, h]

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- **(A) The R1 sheaf identity.** -/
theorem katoR1_sheaf (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    ∃ τ : katoTowG n,
      katoKLR1Left M n N ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)) =
        (katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
              (katoLCResDecomp.obj N)) := by
  obtain ⟨τ, hτ⟩ := katoR1S_point M n
  refine ⟨τ, katoR1S_ext katoGPg _ _ _ _ (fun W b w => funext fun x => ?_)⟩
  refine (katoR1S_left M n N W b w x).trans ?_
  refine Eq.trans ?_ (katoR1S_right M n τ N W b w x).symm
  rw [hτ W w x]
  refine katoR1S_equiv N.obj _
    (fun σ t => Subtype.prop (((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b :
        (galAction ℚ katoGTOmega).equivariantMaps N.obj
          ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))))) σ t) _ _ _ _ ?_
  rw [map_inv, inv_mul_cancel_left]

end ZInQ.Manuscript.RC.KatoSupport

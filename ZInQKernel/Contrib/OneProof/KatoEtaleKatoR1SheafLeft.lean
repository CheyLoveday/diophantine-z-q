import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Local
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1GermIso

/-! # Values of the left side of the R1 sheaf identity

Notation as in `KatoEtaleKatoLocalR1` and `KatoEtaleKatoR1GermIso`: `Y = Spec ℤ[1/2]`,
`j : U ⟶ Y`, `π = katoTowPi n : Y_n ⟶ Y`, `g = katoGPg : Spec ℚ₂ ⟶ Y`,
`ε : Spec L'_n ⟶ Spec ℚ₂`, `F = j_* Ñ`, `X = j_* (N ⊗ ℤ[G_n])~`, `Ψ = (katoGPIso M).hom.app N`.

* `katoR1SL_sections`: on the unit image of a section `b` of `X` over `W`, `katoKLR1Left` is the
  local coefficient isomorphism applied to the two restrictions of the unit image of
  `b'' = katoLCGlobalIso.inv b` (unit naturality and finite base change on units).
* `katoR1SL_germ_res`: germs of a section restricted twice.
* `katoR1SL_chain`: the final computation (equivariance of `Ψ`), generic in the two forms of the
  source module of `Ψ`.
* `katoR1S_left` **(values of the left side)**: the value at `w` and `x ∈ G_n` of the image of
  the unit of `b` under `katoKLR1Left ≫ E⁻¹(Ψ ⊗ ℤ[G_n])` is `ι(σ_x)⁻¹ • b''(u)`, with `u` the
  point of `katoR1GP_germ` attached to the image of the point of `Spec L'_n` over `σ_x • w`.

The generic lemmas take every object that occurs in two syntactic forms as a separate variable,
with the identification as a hypothesis; they are instantiated once with explicit arguments, so
that the instantiated statements are syntactically the terms of the target. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- `E⁻¹` of `galCoindTensor.map f` acts pointwise on values (generic). -/
theorem katoR1SL_post_apply {A A' : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (f : A ⟶ A') (V : (Spec (CommRingCat.of ℚ_[2])).Etale)
    (s : ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj
      ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A)).obj.obj (op V))
    (w : Fib ℚ_[2] katoLCOmega2 V) (x : katoTowG n) :
    ((((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map f)).hom.app (op V)).hom s :
        (galAction ℚ_[2] katoLCOmega2).equivariantMaps
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A').obj V).1 w x =
      f.hom.hom.hom ((s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A).obj V).1 w x) :=
  rfl

section GenericFBC

universe u

/-- Finite base change on units, on sections, with the flipped square and its commutativity
given as separate hypotheses (generic form). -/
theorem katoR1SL_fbc_unit_app {X Y T T' : Scheme.{u}} (π : X ⟶ Y) (g : T ⟶ Y) (π' : T' ⟶ T)
    (g' : T' ⟶ X) (i1 : Etale π) (i2 : Etale π') (i3 : IsSeparated π) (i4 : IsSeparated π')
    (j1 : Etale π) (j2 : Etale π')
    (hsq : IsPullback g' π' π g) (hsqf : IsPullback π' g' g π) (hw : π' ≫ g = g' ≫ π)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π'))
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (W : Y.Etale) :
    ((etaleInverseImageAdjunction g).unit.app ((etaleDirectImage π AddCommGrpCat.{u}).obj
        ((@etaleOrdinaryRestriction _ _ π i1 AddCommGrpCat.{u} _).obj F)) ≫
      (etaleDirectImage g AddCommGrpCat.{u}).map
        ((@etaleFBCDirect _ _ _ _ π g π' g' i1 i2 i3 i4 hsq hπ hπ').hom.app
            ((@etaleOrdinaryRestriction _ _ π i1 AddCommGrpCat.{u} _).obj F) ≫
          (etaleDirectImage π' AddCommGrpCat.{u}).map
            ((@etaleFBCInverseImageMap _ _ _ _ π g π' g' i1 i2 hsq).app F))).hom.app (op W) =
    ((etaleInverseImageAdjunction g).unit.app F).hom.app
        (op ((etalePostcompose π).obj ((etaleBaseChange π).obj W))) ≫
      ((etaleInverseImage g).obj F).obj.map
        ((@etaleR1BaseChangePostcomposeIso _ _ _ _ g π j1 π' g' j2 hsqf).hom.app
          ((etaleBaseChange π).obj W)).op ≫
      ((@etaleOrdinaryRestriction _ _ π' j2 AddCommGrpCat.{u} _).obj ((etaleInverseImage g).obj F)).obj.map
        ((etaleBaseChangeSquareIso π g π' g' hw).hom.app W).op :=
  @katoR1_fbc_unit_app _ _ _ _ π g π' g' i1 i2 i3 i4 hsq hπ hπ' F W

end GenericFBC

section Generic

/-- Unit naturality on sections, generic. -/
theorem katoR1SL_unitSections {Y T : Scheme.{0}}
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) T Y)
    {X X' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}}
    {Z1 Z : Sheaf T.smallEtaleTopology AddCommGrpCat.{0}}
    (GI : X ⟶ X') (k1 : (etaleInverseImage g).obj X' ⟶ Z1) (k2 : Z1 ⟶ Z)
    (A : (etaleInverseImage g).obj X ⟶ Z) (hA : A = (etaleInverseImage g).map GI ≫ k1 ≫ k2)
    (W : Y.Etale) (E : X'.obj.obj (op W) ⟶ Z1.obj.obj (op ((etaleBaseChange g).obj W)))
    (hu : ((etaleInverseImageAdjunction g).unit.app X' ≫
      (etaleDirectImage g AddCommGrpCat.{0}).map k1).hom.app (op W) = E)
    (b : X.obj.obj (op W)) :
    (A.hom.app (op ((etaleBaseChange g).obj W))).hom
      ((((etaleInverseImageAdjunction g).unit.app X).hom.app (op W)).hom b) =
    (k2.hom.app (op ((etaleBaseChange g).obj W))).hom (E.hom ((GI.hom.app (op W)).hom b)) := by
  subst hA hu
  have h := katoR1_unit_nat_comp (etaleInverseImageAdjunction g) GI (k1 ≫ k2)
  have h1 := congrArg (fun f => (f.hom.app (op W)).hom b) h
  exact h1

end Generic

/-- `katoKLR1Left` as `g^*` of the global isomorphism followed by the base change part and the
local coefficient isomorphism. -/
theorem katoR1SL_hA (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoKLR1Left M n N = (etaleInverseImage katoGPg).map ((katoLCGlobalIso n M).inv.app N) ≫ ((etaleFBCDirect (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n)
      (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
        (S := Localization.Away (2 : 𝓞 (Kn n))))
      (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n))).hom.app
        ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
      ((etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
        (katoLCPadic_isPullback n)).app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) ≫ (katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom := by
  simp only [katoKLR1Left, Category.assoc]

/-- Finite base change on units at `2`, on sections over `W`. -/
theorem katoR1SL_hu (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale) :
    ((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) ≫
      (etaleDirectImage katoGPg AddCommGrpCat.{0}).map ((etaleFBCDirect (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n)
      (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
        (S := Localization.Away (2 : 𝓞 (Kn n))))
      (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n))).hom.app
        ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫ (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
      ((etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
        (katoLCPadic_isPullback n)).app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))))).hom.app (op W) = (((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom.app
            (op ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ≫
        ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj.map
          ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
            (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W)).op ≫
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).obj.map
          ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
            (katoLCPadic_isPullback n).w.symm).hom.app W).op) :=
  @katoR1SL_fbc_unit_app _ _ _ _ (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ _ _ _ _
    (katoTowPi_etale n) (etale_specMap_of_finiteDimensional (katoLCLn n)) (katoLCPadic_isPullback n)
    (katoLCPadic_isPullback n).flip (katoLCPadic_isPullback n).w.symm
      (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
        (S := Localization.Away (2 : 𝓞 (Kn n))))
      (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n)) ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) W

/-- `katoKLR1Left` on unit images of sections. -/
theorem katoR1SL_sections (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale)
    (b : ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))).obj.obj (op W)) :
    ((katoKLR1Left M n N).hom.app (op ((etaleBaseChange katoGPg).obj W))).hom
      ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))).hom.app (op W)).hom b) =
    ((katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom.hom.app (op ((etaleBaseChange katoGPg).obj W))).hom
      ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom.app
            (op ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ≫
        ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj.map
          ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
            (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W)).op ≫
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).obj.map
          ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
            (katoLCPadic_isPullback n).w.symm).hom.app W).op).hom
            ((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b)) :=
  katoR1SL_unitSections katoGPg (X := ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))) (X' := ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))))) (Z1 := ((etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))))) ((katoLCGlobalIso n M).inv.app N)
    ((etaleFBCDirect (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n)
      (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
        (S := Localization.Away (2 : 𝓞 (Kn n))))
      (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n))).hom.app
        ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
      ((etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
        (katoLCPadic_isPullback n)).app
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))))
    (katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom
    (katoKLR1Left M n N) (katoR1SL_hA M n N) W _
    (katoR1SL_hu M n N W) b


/-- Germ of a section restricted twice (generic, with the composite map, the base point and the
target object of the first map given separately). -/
theorem katoR1SL_germ_res {X1 X1' X2 Z : (Spec (@CommRingCat.of ℚ_[2] Field.toCommRing)).Etale}
    (P : (Spec (CommRingCat.of ℚ_[2])).Etaleᵒᵖ ⥤ AddCommGrpCat.{0})
    (rr : X1 ⟶ Z) (r1 : X2 ⟶ Z) (r2 : X1 ⟶ X2) (hrr : rr = r2 ≫ r1)
    (q : (point ℚ_[2] katoLCOmega2).fiber.obj X1') (q' : (point ℚ_[2] katoLCOmega2).fiber.obj X1)
    (hX : X1' = X1) (hq : HEq q q') {A B : AddCommGrpCat.{0}} (u : A ⟶ B) (hB : B = P.obj (op Z))
    (m2 : P.obj (op X2) ⟶ P.obj (op X1')) (hm2 : HEq m2 (P.map r2.op))
    (k : B ⟶ P.obj (op X1')) (hk : HEq k (P.map r1.op ≫ m2)) (a : A) (b : P.obj (op Z))
    (hb : HEq (u.hom a) b) :
    ((point ℚ_[2] katoLCOmega2).toPresheafFiber X1' q P).hom ((u ≫ k).hom a) =
      ((point ℚ_[2] katoLCOmega2).toPresheafFiber Z
        ((point ℚ_[2] katoLCOmega2).fiber.map rr q') P).hom b := by
  subst hX hrr hB
  cases hq
  cases hm2
  cases hk
  cases hb
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    (point ℚ_[2] katoLCOmega2).toPresheafFiber_w_apply,
    (point ℚ_[2] katoLCOmega2).toPresheafFiber_w_apply, Functor.map_comp, ConcreteCategory.comp_apply]

/-- Germs at the same point of the same section for two forms of the same presheaf and object
(generic). -/
theorem katoR1SL_germ_heq {Z Z' : (Spec (CommRingCat.of ℚ_[2])).Etale}
    {P P' : (Spec (CommRingCat.of ℚ_[2])).Etaleᵒᵖ ⥤ AddCommGrpCat.{0}}
    {q : (point ℚ_[2] katoLCOmega2).fiber.obj Z} {q' : (point ℚ_[2] katoLCOmega2).fiber.obj Z'}
    {a : P.obj (op Z)} {a' : P'.obj (op Z')}
    (hZ : Z = Z') (hP : P = P') (hq : HEq q q') (ha : HEq a a') :
    HEq (((point ℚ_[2] katoLCOmega2).toPresheafFiber Z q P).hom a)
      (((point ℚ_[2] katoLCOmega2).toPresheafFiber Z' q' P').hom a') := by
  subst hZ hP
  cases hq
  cases ha
  rfl


/-- The final computation, generic in the two forms `A`, `A'` of the source module of `f`. -/
theorem katoR1SL_chain {G : Type} [Group G] [TopologicalSpace G] {A A' B : DiscreteGMod G}
    (f : A' ⟶ B) (hA : A = A') (σ : G) (v0 v1 v2 : A.obj.V) (v0' v2' : A'.obj.V) (y : B.obj.V)
    (h3 : v0 = (A.obj.ρ σ).asHom.hom v1) (h4 : v1 = v2) (h6 : f.hom.hom.hom v2' = y)
    (h0 : HEq v0 v0') (h2 : HEq v2 v2') :
    f.hom.hom.hom v0' = (B.obj.ρ σ).asHom.hom y := by
  subst hA
  cases h0
  cases h2
  subst h3 h4 h6
  exact hom_rho_apply f.hom σ v1

/-- Values of the left side. -/
theorem katoR1S_left (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale)
    (b : ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))).obj.obj (op W))
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n) :
    (((((katoKLR1Left M n N ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)))).hom.app (op ((etaleBaseChange katoGPg).obj W))).hom ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))).hom.app (op W)).hom b) :
        (galAction ℚ_[2] katoLCOmega2).equivariantMaps ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCResDecomp.obj N)).obj ((etaleBaseChange katoGPg).obj W)).1 w) x =
      (N.obj.ρ (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x)⁻¹)).asHom.hom
        (((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b :
        (galAction ℚ katoGTOmega).equivariantMaps N.obj
          ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))))).1 ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
                (katoLCPadic_isPullback n).w.symm).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W)
            ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w)))))))) := by

  have h1 := katoR1SL_post_apply n ((katoGPIso M).hom.app N) ((etaleBaseChange katoGPg).obj W) (((katoKLR1Left M n N).hom.app (op ((etaleBaseChange katoGPg).obj W))).hom ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))).hom.app (op W)).hom b)) w x
  have h2 := katoR1SL_sections M n N W b
  have h3 := katoR1L_localCoeff_apply n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ((etaleBaseChange katoGPg).obj W) (((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom.app (op ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))) ≫ (((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj.map ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W)).op) ≫ (((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).obj.map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W).op)).hom ((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b)) w x
  have h4 := katoR1SL_germ_res (((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj) (((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W)) ≫ ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))) ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W)) ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W)) rfl (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W) ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w))) (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W) ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w))) rfl HEq.rfl (((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom.app (op ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))) rfl (((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).obj.map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W).op) HEq.rfl ((((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj.map ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W)).op) ≫ (((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).obj.map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W).op)) HEq.rfl ((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b) _ HEq.rfl
  have h6 := katoR1GP_germ M N ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b) ((point ℚ_[2] katoLCOmega2).fiber.map (((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W)) ≫ ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))) (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W) ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w))))
  exact h1.trans ((congrArg (fun s => ((katoGPIso M).hom.app N).hom.hom.hom (((s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCLocalModule ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).obj ((etaleBaseChange katoGPg).obj W)).1 w) x)) h2).trans (katoR1SL_chain (A := katoLCLocalModule ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ((katoGPIso M).hom.app N) rfl (Function.surjInv (katoLCQ2_surjective n) x)⁻¹ _ _ _ _ _ _ h3 h4 h6 HEq.rfl (@katoR1SL_germ_heq ((etalePostcompose (katoTowPi n) ⋙ etaleBaseChange katoGPg).obj ((etaleBaseChange (katoTowPi n)).obj W)) ((etaleBaseChange katoGPg).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) (((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj) (((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj) ((point ℚ_[2] katoLCOmega2).fiber.map (((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W)) ≫ ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))) (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W) ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w)))) ((point ℚ_[2] katoLCOmega2).fiber.map (((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).w.symm).hom.app W)) ≫ ((etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))) (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W) ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w)))) ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom.app (op ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))).hom ((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b)) ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom.app (op ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))).hom ((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b)) rfl rfl HEq.rfl HEq.rfl)))
end ZInQ.Manuscript.RC.KatoSupport

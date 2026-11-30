import ZInQKernel.Contrib.OneProof.KatoEtaleOddStrictNbhd
import ZInQKernel.Contrib.OneProof.KatoEtaleNbhdPresentation
import ZInQKernel.Contrib.OneProof.KatoEtaleNbhdCofinal

/-! The punctured strict henselian trait at a deleted odd place as a limit of étale
neighbourhoods, and the degree-zero stalk of `j_*`.

Setting: `X = Spec 𝓞_K[1/2]`, `U = Spec 𝓞_K[1/(2M)]` with the full-support open immersion
`j = katoFullOpen K M : U ⟶ X`, an original deleted odd prime `v`, `R = 𝓞_{K,v}`, a separably
closed field `Ω` over `κ(v)`, the geometric point `v̄ : Spec Ω ⟶ X`, `R^{sh} = StrictHenselization R Ω`
and `Y = Spec Frac(R^{sh})` with its map `p : Y ⟶ U` (`katoTraitGenericToFull`).

* Target 2: `katoOddPlaceProPresentation`, a presentation of `Y` over `U` by the affine étale
  `U`-schemes `U ×_X V = Spec(𝓞_K[1/(2M)] ⊗ B)`, indexed by the pointed affine étale
  neighbourhoods `(V = Spec B, v̄')` of `v̄`; the stages are identified with the actual base
  changes `U ×_X V` by `nbhdBaseChangeIso`.
* Target 3 (cofinality) is `nbhdToElements_initial` at `A = 𝓞_K[1/2]`.
* Target 4: `katoOddPlaceDirectImageStalkIso`, `(j_* F)_{v̄} ≅ Γ(Y, p^* F)` (Stacks 03Q9 in
  degree zero). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField IsLocalRing
  StrictHenselization

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] katoFullAlgebra etaleContinuityHasPullbacksAlong
  etaleContinuityStableAlong

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

omit [NumberField K] [NeZero M] in
/-- The full-support open immersion is the structure map of the algebra `𝓞_K[1/2] → 𝓞_K[1/(2M)]`. -/
lemma katoFullOpen_eq_specMap :
    katoFullOpen K M = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 K))
      (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) := rfl

/-- Target 2: the punctured strict henselian trait `Y = Spec Frac(R^{sh})`, with its map
`p : Y ⟶ U` to the full-support open, is the limit of the affine étale `U`-schemes
`U ×_X V = Spec(𝓞_K[1/(2M)] ⊗_{𝓞_K[1/2]} B)` over the pointed affine étale neighbourhoods
`(Spec B, v̄')` of the geometric point (the continuity package's notion of presentation). -/
noncomputable def katoOddPlaceProPresentation :
    EtaleProPresentation (katoTraitGenericToFull K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω))
      (Nbhd (Localization.Away (2 : 𝓞 K)) Ω)ᵒᵖ
      (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of (FractionRing (katoOddPlaceStrict K v Ω)))))) :=
  nbhdProPresentation Ω _ _ (katoDyadicStrict_isPushout K v Ω)

lemma katoOddPlaceProPresentation_D :
    (katoOddPlaceProPresentation K v Ω).D =
      nbhdBaseChangeDiagram (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) Ω := rfl

/-- The stages of the presentation are the actual base changes `U ×_X V` of the neighbourhoods
along the full-support open immersion. -/
noncomputable def katoOddPlaceProPresentationStageIso :
    (katoOddPlaceProPresentation K v Ω).D ⋙ Scheme.AffineEtale.Spec _ ≅
      nbhdEtale (Localization.Away (2 : 𝓞 K)) Ω ⋙ etaleBaseChange (katoFullOpen K M) :=
  nbhdBaseChangeIso (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) Ω

variable [IsSepClosed Ω]

/-- Target 3 at the deleted odd place: the pointed affine étale neighbourhoods are initial
(cofinal) among all étale neighbourhoods of the geometric point used by `pointSmallEtale`. -/
instance katoOddPlaceNbhd_initial :
    (nbhdToElements (Localization.Away (2 : 𝓞 K)) Ω).Initial :=
  nbhdToElements_initial _ _

/-- The diagrams `V ↦ (j_* F)(V)` and `V ↦ F(U ×_X V)` (the presentation's stages) agree on
pointed neighbourhoods. -/
noncomputable def katoOddPlaceStalkDiagramIso
    (F : Sheaf (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))).smallEtaleTopology
      AddCommGrpCat.{u}) :
    (nbhdEtale (Localization.Away (2 : 𝓞 K)) Ω).op ⋙
        (sheafToPresheaf _ AddCommGrpCat.{u}).obj ((katoFullDirectImage K M).obj F) ≅
      (katoOddPlaceProPresentation K v Ω).D.op ⋙
        ((etaleAffineRestrict _).obj F).obj :=
  Functor.isoWhiskerRight (NatIso.op (katoOddPlaceProPresentationStageIso K v Ω)) F.obj

/-- Target 4 (Stacks 03Q9 in degree zero): the stalk of `j_* F` at the geometric point over the
deleted odd place is the group of sections of the inverse image of `F` on the punctured strict
henselian trait, `(j_* F)_{v̄} ≅ Γ(Spec Frac(R^{sh}), p^* F)`. -/
noncomputable def katoOddPlaceDirectImageStalkIso
    (F : Sheaf (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))).smallEtaleTopology
      AddCommGrpCat.{u}) :
    (Scheme.pointSmallEtale (nbhdGeomPoint (Localization.Away (2 : 𝓞 K)) Ω)).sheafFiber.obj
        ((katoFullDirectImage K M).obj F) ≅
      ((etaleInverseImage (katoTraitGenericToFull K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω))).obj F).obj.obj
          (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of
            (FractionRing (katoOddPlaceStrict K v Ω))))))) :=
  nbhdSheafFiberIso _ Ω _ ≪≫ HasColimit.isoOfNatIso (katoOddPlaceStalkDiagramIso K v Ω F) ≪≫
    (etaleInverseImageGlobalSectionsIso (katoOddPlaceProPresentation K v Ω) F).symm

end ZInQ.Manuscript.RC.KatoSupport

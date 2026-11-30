import ZInQKernel.Contrib.OneProof.K16GapAStalk

/-! # Gap A: the stalk comparison from the strict-trait sections

Assembly of the stalk comparison `KatoGapAStalkComparison` (closed-point stalk of `j_*` is the
inertia invariants of the generic stalk, as discrete `D ⧸ I`-modules, naturally) from:

* the closed-point stalk isomorphism `katoGapAClosedStalkIso : (j_* G)_x̄ ≅ (q^* G)(Spec Kˢʰ)`
  with its germ formula at pointed neighbourhoods (`K16GapAStalk`);
* the action of `D` on the neighbourhood points (`katoGapA_smul_nbhdPoint`,
  `katoGapA_decomp_baseChangeLift`);
* a strict-sections datum `KatoGapAStrictSectionsData`: an isomorphism
  `(q^* G)(Spec Kˢʰ) ≅ (G_η̄)^I`, natural in `G`, given on restricted adjunction units by the germ
  at the induced generic geometric point (`katoGapAGenericFiberPt`).

Main result: `katoGapAStalkComparisonOfData`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField StrictHenselization
open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

section Place

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra katoGapAHensAlgebra

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- `Kʰ` acts on `Ω'` through `Rʰ → Rˢʰ → Ω'` (the structure used by the generic stalk). -/
abbrev katoGapAKhOmegaAlgebra : Algebra (FractionRing (katoOddPlaceHensel K v)) Ω' :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
theorem katoGapAKhOmega_geomPt :
    Spec.map (CommRingCat.ofHom (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω')) ≫
        Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)) =
      @geomPt (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhOmegaAlgebra K v Ω Ω') := by
  rw [← Spec.map_comp, geomPt]
  congr 1
  ext x
  exact katoGapAGenericMap_compat K v Ω Ω' x

/-- The generic geometric point of `Y` induced by a section `σ` of its base change to
`Spec Kˢʰ`: `Spec Ω' → Spec Kˢʰ → Y ×_{Kʰ} Spec Kˢʰ → Y`. -/
def katoGapAGenericFiberPt (Y : (Spec (.of (FractionRing (katoOddPlaceHensel K v)))).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) ⟶
      (etaleBaseChange (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).obj Y) :
    @Fib (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhOmegaAlgebra K v Ω Ω') Y :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω')) ≫
      σ.left ≫ pullback.fst _ _) (by
    let _ := katoGapAKhOmegaAlgebra K v Ω Ω'
    change Spec.map _ ≫ (σ.left ≫ pullback.fst _ _) ≫ Y.hom = geomPt _ _
    have e : (σ.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))) ≫
        Y.hom = Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)) := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (σ.left ≫ ·) pullback.condition).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))
        (MorphismProperty.Over.w σ)).trans ?_
      exact Category.id_comp _
    exact (congrArg (Spec.map (CommRingCat.ofHom
      (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω')) ≫ ·) e).trans
      (katoGapAKhOmega_geomPt K v Ω Ω'))

variable [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsSepClosed Ω']

/-- **The strict-sections datum.** An isomorphism `(q^* G)(Spec Kˢʰ) ≅ (G_η̄)^I`, natural in
`G`, sending a restricted adjunction unit to the germ at the induced generic geometric point. -/
structure KatoGapAStrictSectionsData where
  /-- the isomorphism -/
  iso : ∀ G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))),
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).obj G).obj.obj
        (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of (FractionRing (katoOddPlaceStrict K v Ω))))))) ≅
      ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj ((katoGapAGeneric K v Ω Ω').obj G)).obj.V
  /-- naturality in the sheaf -/
  naturality : ∀ {G₁ G₂ : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))}
    (α : G₁ ⟶ G₂),
    ((sheafToPresheaf _ _).map ((etaleInverseImage
        (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).map α)).app
        (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of (FractionRing (katoOddPlaceStrict K v Ω))))))) ≫
      (iso G₂).hom =
    (iso G₁).hom ≫ ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).map
      ((katoGapAGeneric K v Ω Ω').map α)).hom.hom
  /-- the germ formula -/
  germ : ∀ (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    (Y : (Spec (.of (FractionRing (katoOddPlaceHensel K v)))).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) ⟶
      (etaleBaseChange (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).obj Y),
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction
        (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).unit.app G)).app (op Y) ≫
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).obj G).obj.map
        σ.op ≫ (iso G).hom ≫
      AddCommGrpCat.ofHom (invariants ((katoGapAGeneric K v Ω Ω').obj G).obj
        (katoOddPlaceI K v Ω Ω')).subtype =
    (@point (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhOmegaAlgebra K v Ω Ω') _).toPresheafFiber
      Y (katoGapAGenericFiberPt K v Ω Ω' Y σ) G.obj

omit [NumberField K] [NeZero M] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- Maps out of the closed-point stalk are determined on the germs at pointed neighbourhoods. -/
theorem katoGapA_stalk_hom_ext {H : EtaleAb (Spec (.of (katoOddPlaceHensel K v)))}
    {T : AddCommGrpCat.{u}} (f₁ f₂ : (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).sheafFiber.obj H ⟶ T)
    (h : ∀ B : Nbhd (katoOddPlaceHensel K v) Ω,
      (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
          ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) (katoGapANbhdPoint K v Ω B) H.obj ≫ f₁ =
        (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
          ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) (katoGapANbhdPoint K v Ω B) H.obj ≫ f₂) :
    f₁ = f₂ := by
  let P := (nbhdSheafFiberIso (katoOddPlaceHensel K v) Ω H).inv ≫
    (pointSmallEtaleSheafFiberIsoOfEq (katoGapA_geomPoint_eq K v Ω) H).inv
  have hP : ∀ B : Nbhd (katoOddPlaceHensel K v) Ω,
      colimit.ι ((nbhdEtale (katoOddPlaceHensel K v) Ω).op ⋙
        (sheafToPresheaf (Spec (CommRingCat.of (katoOddPlaceHensel K v))).smallEtaleTopology
          AddCommGrpCat.{u}).obj H) (op (op B)) ≫ P =
      (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
          ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) (katoGapANbhdPoint K v Ω B) H.obj := by
    intro B
    have e1 := ι_nbhdSheafFiberIso_inv (katoOddPlaceHensel K v) Ω H B
    have e2 := toPresheafFiber_pointSmallEtaleSheafFiberIsoOfEq (katoGapA_geomPoint_eq K v Ω) H _
      (katoGapANbhdPoint K v Ω B) (nbhdPointOver _ Ω B) rfl
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (pointSmallEtaleSheafFiberIsoOfEq (katoGapA_geomPoint_eq K v Ω) H).inv) e1).trans ?_
    rw [← e2]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
      (Category.comp_id _))
  have : IsIso P := inferInstance
  rw [← cancel_epi P]
  apply colimit.hom_ext
  rintro ⟨⟨B⟩⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f₁) (hP B)).trans ((h B).trans
    ((congrArg (· ≫ f₂) (hP B)).symm.trans (Category.assoc _ _ _))))

/-- The affine stage `Spec (Kʰ ⊗_{Rʰ} B)` of a pointed neighbourhood, as an étale `Kʰ`-scheme. -/
abbrev katoGapAStage (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    (Spec (.of (FractionRing (katoOddPlaceHensel K v)))).Etale :=
  (Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω (katoGapAStrictToGeneric K v Ω)
    (katoGapAGenericMap K v Ω) (katoGapA_isPushout K v Ω)).D.obj (op B))

/-- The generic geometric point of the stage of `B`. -/
abbrev katoGapAStagePt (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    @Fib (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhOmegaAlgebra K v Ω Ω')
      (katoGapAStage K v Ω B) :=
  katoGapAGenericFiberPt K v Ω Ω' (katoGapAStage K v Ω B)
    ((nbhdProPresentation Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
      (katoGapA_isPushout K v Ω)).toBaseChange (op B))

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] [IsSepClosed Ω'] in
omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
theorem katoGapAStagePt_left (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    (katoGapAStagePt K v Ω Ω' B).left = Spec.map (CommRingCat.ofHom
      ((algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
        (nbhdBaseChangeLift Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
          (katoGapA_isPushout K v Ω) B))) := by
  have e := nbhdProPresentation_toBaseChange_left_fst Ω (katoGapAStrictToGeneric K v Ω)
    (katoGapAGenericMap K v Ω) (katoGapA_isPushout K v Ω) (op B)
  exact (congrArg (Spec.map (CommRingCat.ofHom
    (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω')) ≫ ·) e).trans (Spec.map_comp _ _).symm

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsSepClosed Ω'] in
/-- **The decomposition group moves the generic geometric point of a stage** to that of the
pushed-forward neighbourhood. -/
theorem katoGapA_galOver_stagePt (g : katoOddPlaceD K v Ω Ω') (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    letI := katoGapAKhOmegaAlgebra K v Ω Ω'
    galOver ((katoOddPlaceDecompEquiv K v Ω Ω').symm g) ≫ katoGapAStagePt K v Ω Ω' B =
      katoGapAStagePt K v Ω Ω' (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B) := by
  let _ := katoGapAKhOmegaAlgebra K v Ω Ω'
  apply Over.OverMorphism.ext
  change (galOver _).left ≫ (katoGapAStagePt K v Ω Ω' B).left = _
  rw [galOver_left, katoGapAStagePt_left, katoGapAStagePt_left]
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have hτ : ∀ x : Ω', ((katoOddPlaceDecompEquiv K v Ω Ω').symm g) x =
      (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) x := fun x => by
    conv_rhs => rw [← (katoOddPlaceDecompEquiv K v Ω Ω').apply_symm_apply g]
    rfl
  exact (hτ _).trans (katoGapA_decomp_baseChangeLift K v Ω Ω' g B z)

variable {K v Ω Ω'} (data : KatoGapAStrictSectionsData K v Ω Ω')

/-- The underlying isomorphism of the comparison: `(j_* G)_x̄ ≅ (q^* G)(Spec Kˢʰ) ≅ (G_η̄)^I`. -/
def katoGapAComparisonIsoV (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))) :
    ((katoGapAStalk K v Ω Ω').obj ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G)).obj.V ≅
      ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj ((katoGapAGeneric K v Ω Ω').obj G)).obj.V :=
  katoGapAClosedStalkIso K v Ω G ≪≫ data.iso G

/-- The germ formula of the comparison at a pointed neighbourhood. -/
theorem katoGapAComparisonIsoV_germ (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
        ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) (katoGapANbhdPoint K v Ω B)
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G).obj ≫
      (katoGapAComparisonIsoV data G).hom ≫
      AddCommGrpCat.ofHom (invariants ((katoGapAGeneric K v Ω Ω').obj G).obj
        (katoOddPlaceI K v Ω Ω')).subtype =
    G.obj.map ((nbhdBaseChangeIso (FractionRing (katoOddPlaceHensel K v)) Ω).hom.app (op B)).op ≫
      (@point (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhOmegaAlgebra K v Ω Ω') _).toPresheafFiber
        (katoGapAStage K v Ω B) (katoGapAStagePt K v Ω Ω' B) G.obj := by
  have h1 := katoGapAClosedStalkIso_germ K v Ω G B
  have h2 := data.germ G (katoGapAStage K v Ω B)
    ((nbhdProPresentation Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
      (katoGapA_isPushout K v Ω)).toBaseChange (op B))
  change _ ≫ ((katoGapAClosedStalkIso K v Ω G).hom ≫ (data.iso G).hom) ≫ _ = _
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h2

/-- **Equivariance.** The comparison intertwines the action of `D ⧸ I` on the closed-point stalk
(through `katoGapAQuotientEquiv`) with its action on the inertia invariants. -/
theorem katoGapAComparisonIsoV_comm
    (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    (d : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') :
    (((katoGapAStalk K v Ω Ω').obj ((etaleDirectImage (katoK16OddPuncture K v)
        AddCommGrpCat.{u}).obj G)).obj.ρ d).asHom ≫ (katoGapAComparisonIsoV data G).hom =
      (katoGapAComparisonIsoV data G).hom ≫
        (((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj
          ((katoGapAGeneric K v Ω Ω').obj G)).obj.ρ d).asHom := by
  induction d using QuotientGroup.induction_on with
  | H g =>
  let sub : ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj
      ((katoGapAGeneric K v Ω Ω').obj G)).obj.V ⟶ ((katoGapAGeneric K v Ω Ω').obj G).obj.V :=
    AddCommGrpCat.ofHom (invariants ((katoGapAGeneric K v Ω Ω').obj G).obj
      (katoOddPlaceI K v Ω Ω')).subtype
  have hmono : Mono sub := (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  refine (cancel_mono sub).mp ?_
  have hsub : (((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj
      ((katoGapAGeneric K v Ω Ω').obj G)).obj.ρ (QuotientGroup.mk g)).asHom ≫ sub =
      sub ≫ (((katoGapAGeneric K v Ω Ω').obj G).obj.ρ g).asHom := by
    ext x
    rfl
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsub)).symm
  refine (Category.assoc _ _ _).trans ?_
  refine katoGapA_stalk_hom_ext K v Ω _ _ fun B => ?_
  have hρ : (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
        ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) (katoGapANbhdPoint K v Ω B)
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G).obj ≫
      (((katoGapAStalk K v Ω Ω').obj ((etaleDirectImage (katoK16OddPuncture K v)
        AddCommGrpCat.{u}).obj G)).obj.ρ (QuotientGroup.mk g)).asHom =
      (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
        ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B))
        (katoGapANbhdPoint K v Ω (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B))
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G).obj :=
    ((henselianGaloisAction (katoOddPlaceHensel K v) Ω).toPresheafFiber_comp_act _
      (katoGapAQuotientEquiv K v Ω Ω' (QuotientGroup.mk g)) _ _).trans
      (congrArg (fun t => (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
        ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) t
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G).obj)
        (katoGapA_smul_nbhdPoint K v Ω Ω' g B))
  have hE : (@point (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhOmegaAlgebra K v Ω Ω') _).toPresheafFiber
        (katoGapAStage K v Ω B) (katoGapAStagePt K v Ω Ω' B) G.obj ≫
      (((katoGapAGeneric K v Ω Ω').obj G).obj.ρ g).asHom =
      (@point (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhOmegaAlgebra K v Ω Ω') _).toPresheafFiber
        (katoGapAStage K v Ω B)
        (katoGapAStagePt K v Ω Ω' (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B)) G.obj := by
    let _ := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
    let _ := katoGapAKhOmegaAlgebra K v Ω Ω'
    let _ := StrictHenselizationGalois.baseFracAlgebra (katoOddPlaceLocalRing K v)
      (FractionRing (katoOddPlaceLocalRing K v))
    have := StrictHenselizationGalois.isScalarTower_baseFrac (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    have hs : Algebra.IsSeparable (FractionRing (katoOddPlaceHensel K v)) Ω' :=
      (StrictHenselizationGalois.isSepClosure_henselization (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
        (FractionRing (katoOddPlaceHensel K v))).separable
    refine ((galAction (FractionRing (katoOddPlaceHensel K v)) Ω').toPresheafFiber_comp_act G
      ((katoOddPlaceDecompEquiv K v Ω Ω').symm g) _ _).trans ?_
    exact congrArg (fun t => (point (FractionRing (katoOddPlaceHensel K v)) Ω').toPresheafFiber
      (katoGapAStage K v Ω B) t G.obj) (katoGapA_galOver_stagePt K v Ω Ω' g B)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hρ).trans ?_
  refine (katoGapAComparisonIsoV_germ data G _).trans ?_
  refine (congrArg (_ ≫ ·) hE.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (katoGapAComparisonIsoV_germ data G B).symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **The stalk comparison from a strict-sections datum**: `(j_* G)_x̄ ≅ (G_η̄)^I` as discrete
`D ⧸ I`-modules, naturally in `G`. -/
def katoGapAStalkComparisonOfData : KatoGapAStalkComparison K v Ω Ω' :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (Action.mkIso (katoGapAComparisonIsoV data G)
    (fun d => katoGapAComparisonIsoV_comm data G d))) (by
    intro G₁ G₂ α
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    change (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).sheafFiber.map
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).map α) ≫
      ((katoGapAClosedStalkIso K v Ω G₂).hom ≫ (data.iso G₂).hom) =
      ((katoGapAClosedStalkIso K v Ω G₁).hom ≫ (data.iso G₁).hom) ≫
        ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).map ((katoGapAGeneric K v Ω Ω').map α)).hom.hom
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (katoGapAClosedStalkIso_naturality K v Ω α)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (data.naturality α)).trans ?_
    exact (Category.assoc _ _ _).symm)

end Place

end ZInQ.Manuscript.RC.KatoSupport

import ZInQKernel.Contrib.OneProof.K16GapAGalois

/-! # Gap A: the closed-point stalk of `j_*` on the henselian trait

At a deleted odd place, with `Rʰ = katoOddPlaceHensel K v`, `Kʰ = Frac Rʰ`,
`Rˢʰ = katoOddPlaceStrict K v Ω` and `Kˢʰ = Frac Rˢʰ`:

* `katoGapA_strictHensMap_eq`: the two maps `Rʰ → Rˢʰ` (the pointed map and the functorial map
  along `κ ⊆ Ω`) agree.
* `katoGapAGenericMap : Kʰ →+* Kˢʰ`, with `katoGapAGenericMap_compat` (compatible with the
  embeddings into `Ω'`) and `katoGapA_isPushout` (`Kˢʰ = Kʰ ⊗_{Rʰ} (Rʰ)ˢʰ`).
* `katoGapA_geomPoint_eq`: the closed geometric point of the henselian package is the
  neighbourhood package's geometric point.
* `katoGapAClosedStalkIso G : (j_* G)_x̄ ≅ (q^* G)(Spec Kˢʰ)`, natural in `G`, with its value on
  the stalk injection at a pointed neighbourhood (`katoGapAClosedStalkIso_germ`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField StrictHenselization

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

section PointTransport

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Equal geometric points have the same stalks. -/
def pointSmallEtaleSheafFiberIsoOfEq {f g : Spec (.of Ω) ⟶ X} (h : f = g)
    (H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Scheme.pointSmallEtale f).sheafFiber.obj H ≅ (Scheme.pointSmallEtale g).sheafFiber.obj H :=
  eqToIso (by rw [h])

theorem toPresheafFiber_pointSmallEtaleSheafFiberIsoOfEq {f g : Spec (.of Ω) ⟶ X} (h : f = g)
    (H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (Y : X.Etale)
    (t : (Scheme.pointSmallEtale f).fiber.obj Y) (t' : (Scheme.pointSmallEtale g).fiber.obj Y)
    (ht : t.left = t'.left) :
    (Scheme.pointSmallEtale f).toPresheafFiber Y t H.obj ≫
        (pointSmallEtaleSheafFiberIsoOfEq h H).hom =
      (Scheme.pointSmallEtale g).toPresheafFiber Y t' H.obj := by
  subst h
  have : t = t' := Over.OverMorphism.ext ht
  subst this
  simp only [pointSmallEtaleSheafFiberIsoOfEq, eqToIso_refl, Iso.refl_hom]
  exact Category.comp_id _

theorem pointSmallEtaleSheafFiberIsoOfEq_naturality {f g : Spec (.of Ω) ⟶ X} (h : f = g)
    {H₁ H₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : H₁ ⟶ H₂) :
    (Scheme.pointSmallEtale f).sheafFiber.map α ≫ (pointSmallEtaleSheafFiberIsoOfEq h H₂).hom =
      (pointSmallEtaleSheafFiberIsoOfEq h H₁).hom ≫ (Scheme.pointSmallEtale g).sheafFiber.map α := by
  subst h
  simp [pointSmallEtaleSheafFiberIsoOfEq]

end PointTransport

section Place

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra katoGapAHensAlgebra

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- The pointed map `Rʰ → Rˢʰ` is the functorial map along `κ ⊆ Ω`. -/
theorem katoGapA_strictHensMap_eq :
    strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω =
      StrictHenselizationGalois.henselizationToSh (katoOddPlaceLocalRing K v) Ω := by
  apply iterStrictHens_ringHom_ext (A := katoOddPlaceLocalRing K v)
    (algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω) toK
    (fun _ ht => isUnit_of_toK_ne_zero ht)
  · intro a
    rw [strictHensMap_algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  · intro a
    exact StrictHenselizationGalois.henselizationToSh_algebraMap _ Ω a
  · intro y
    rw [toK_strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  · intro y
    exact StrictHenselizationGalois.toK_henselizationToSh _ Ω y

/-- The map of generic points `Kʰ → Kˢʰ`. -/
abbrev katoGapAGenericMap :
    FractionRing (katoOddPlaceHensel K v) →+* FractionRing (katoOddPlaceStrict K v Ω) :=
  katoHensGenericMap K v Ω (strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω)
    (strictHensMap_algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω)

/-- The comparison `(Rʰ)ˢʰ → Kˢʰ` through `(Rʰ)ˢʰ ≅ Rˢʰ`. -/
abbrev katoGapAStrictToGeneric :
    StrictHenselization (katoOddPlaceHensel K v) Ω →+* FractionRing (katoOddPlaceStrict K v Ω) :=
  (algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω))).comp
    (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω
      (katoGapAHens_hpt K v Ω)).toRingHom

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- **`Kˢʰ = Kʰ ⊗_{Rʰ} (Rʰ)ˢʰ`.** -/
theorem katoGapA_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap (katoOddPlaceHensel K v)
        (FractionRing (katoOddPlaceHensel K v))))
      (CommRingCat.ofHom (algebraMap (katoOddPlaceHensel K v)
        (StrictHenselization (katoOddPlaceHensel K v) Ω)))
      (CommRingCat.ofHom (katoGapAGenericMap K v Ω))
      (CommRingCat.ofHom (katoGapAStrictToGeneric K v Ω)) :=
  katoHens_isPushout K v Ω _ _ _
    (strictIteratedEquiv_algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω
      (katoGapAHens_hpt K v Ω))

omit [NumberField K] [NeZero M] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- **The closed geometric point** of the henselian package is the neighbourhood package's
geometric point `Spec Ω → Spec Rʰ`. -/
theorem katoGapA_geomPoint_eq :
    henselianGeomPoint (katoOddPlaceHensel K v) Ω = nbhdGeomPoint (katoOddPlaceHensel K v) Ω := by
  rw [henselianGeomPoint, ZInQ.Contrib.EtaleFieldGalois.geomPt, henselianClosedPoint, nbhdGeomPoint, ← Spec.map_comp]
  congr 1

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
omit [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `Kʰ → Kˢʰ → Ω'` is the structure map `Kʰ → Ω'` used for the generic stalk. -/
theorem katoGapAGenericMap_compat (x : FractionRing (katoOddPlaceHensel K v)) :
    letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
    letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (katoGapAGenericMap K v Ω x) =
      algebraMap (FractionRing (katoOddPlaceHensel K v)) Ω' x := by
  let _ := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  let _ := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  have key : (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
      (katoGapAGenericMap K v Ω) = algebraMap (FractionRing (katoOddPlaceHensel K v)) Ω' := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (katoOddPlaceHensel K v))
    ext a
    simp only [RingHom.comp_apply]
    rw [katoHensGenericMap_algebraMap]
    change _ = IsFractionRing.lift _ (algebraMap (katoOddPlaceHensel K v) _ a)
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, katoGapA_strictHensMap_eq,
      ← IsScalarTower.algebraMap_apply]
  exact congrArg (fun f => f x) key

variable [IsSepClosed Ω]

/-- The closed geometric point lifted to a pointed neighbourhood, as an element of the fiber of
the henselian package's point. -/
def katoGapANbhdPoint (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).fiber.obj
      ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) :=
  Over.homMk (nbhdPointLift _ Ω B) (by
    change nbhdPointLift _ Ω B ≫ nbhdStructureMap _ Ω B = henselianGeomPoint _ Ω
    rw [nbhdPointLift_comp, katoGapA_geomPoint_eq])

/-- **The closed-point stalk of `j_*`**: `(j_* G)_x̄ ≅ (q^* G)(Spec Kˢʰ)`. -/
def katoGapAClosedStalkIso (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))) :
    (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).sheafFiber.obj
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G) ≅
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).obj G).obj.obj
        (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of (FractionRing (katoOddPlaceStrict K v Ω))))))) :=
  pointSmallEtaleSheafFiberIsoOfEq (katoGapA_geomPoint_eq K v Ω) _ ≪≫
    nbhdDirectImageStalkIso Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
      (katoGapA_isPushout K v Ω) G

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
theorem katoGapAClosedStalkIso_naturality
    {G₁ G₂ : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))} (α : G₁ ⟶ G₂) :
    (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).sheafFiber.map
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).map α) ≫
      (katoGapAClosedStalkIso K v Ω G₂).hom =
    (katoGapAClosedStalkIso K v Ω G₁).hom ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImage
        (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).map α)).app
        (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of (FractionRing (katoOddPlaceStrict K v Ω))))))) := by
  have e1 := pointSmallEtaleSheafFiberIsoOfEq_naturality (katoGapA_geomPoint_eq K v Ω)
    ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).map α)
  have e2 := nbhdDirectImageStalkIso_naturality Ω (katoGapAStrictToGeneric K v Ω)
    (katoGapAGenericMap K v Ω) (katoGapA_isPushout K v Ω) α
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e2).trans (Category.assoc _ _ _).symm)))

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- **The germ formula** for `katoGapAClosedStalkIso` at a pointed neighbourhood. -/
theorem katoGapAClosedStalkIso_germ
    (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    (henselianGaloisPoint (katoOddPlaceHensel K v) Ω).toPresheafFiber
        ((nbhdEtale (katoOddPlaceHensel K v) Ω).obj (op B)) (katoGapANbhdPoint K v Ω B)
        ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G).obj ≫
      (katoGapAClosedStalkIso K v Ω G).hom =
    G.obj.map ((nbhdBaseChangeIso (FractionRing (katoOddPlaceHensel K v)) Ω).hom.app (op B)).op ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction
        (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).unit.app G)).app
        (op ((Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω (katoGapAStrictToGeneric K v Ω)
          (katoGapAGenericMap K v Ω) (katoGapA_isPushout K v Ω)).D.obj (op B)))) ≫
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (katoGapAGenericMap K v Ω)))).obj G).obj.map
        ((nbhdProPresentation Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
          (katoGapA_isPushout K v Ω)).toBaseChange (op B)).op := by
  have h1 := toPresheafFiber_pointSmallEtaleSheafFiberIsoOfEq (katoGapA_geomPoint_eq K v Ω)
    ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj G) _
    (katoGapANbhdPoint K v Ω B) (nbhdPointOver _ Ω B) rfl
  have h2 := toPresheafFiber_nbhdDirectImageStalkIso_hom Ω (katoGapAStrictToGeneric K v Ω)
    (katoGapAGenericMap K v Ω) (katoGapA_isPushout K v Ω) G B
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)

/-- **The Galois action on neighbourhood points.** `ḡ ∈ Gal(Ω/κ(Rʰ))` (the image of `g ∈ D`)
moves the point of `B` to the point of `B` pushed forward along `ḡ`. -/
theorem katoGapA_smul_nbhdPoint [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
    (g : katoOddPlaceD K v Ω Ω') (B : Nbhd (katoOddPlaceHensel K v) Ω) :
    (henselianGaloisAction (katoOddPlaceHensel K v) Ω).smul
        (katoGapAQuotientEquiv K v Ω Ω' (QuotientGroup.mk g)) (katoGapANbhdPoint K v Ω B) =
      katoGapANbhdPoint K v Ω (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B) := by
  apply Over.OverMorphism.ext
  rw [henselianGaloisAction_smul_left]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

omit [IsSepClosed Ω] in
/-- Elements of `D` fix `Kʰ ⊆ Ω'`. -/
theorem katoGapA_decomp_fix_hens (g : katoOddPlaceD K v Ω Ω')
    (x : FractionRing (katoOddPlaceHensel K v)) :
    letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
    letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (FractionRing (katoOddPlaceHensel K v)) Ω' x) =
      algebraMap (FractionRing (katoOddPlaceHensel K v)) Ω' x := by
  let _ := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  let _ := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  rw [← (katoOddPlaceDecompEquiv K v Ω Ω').apply_symm_apply g]
  exact AlgEquiv.commutes ((katoOddPlaceDecompEquiv K v Ω Ω').symm g) x

omit [IsSepClosed Ω] in
/-- **The decomposition group on the neighbourhood points of `Spec Kˢʰ`.** For `g ∈ D`, the
comparison map `Kʰ ⊗_{Rʰ} B → Kˢʰ ⊆ Ω'` followed by `g` is the comparison map of the
neighbourhood `B` pushed forward along `ḡ`. -/
theorem katoGapA_decomp_baseChangeLift (g : katoOddPlaceD K v Ω Ω')
    (B : Nbhd (katoOddPlaceHensel K v) Ω)
    (z : TensorProduct (katoOddPlaceHensel K v) (FractionRing (katoOddPlaceHensel K v)) B.Ring) :
    (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
          (nbhdBaseChangeLift Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
            (katoGapA_isPushout K v Ω) B z)) =
      algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
        (nbhdBaseChangeLift Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
          (katoGapA_isPushout K v Ω) (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B) z) := by
  have ha : ∀ a : FractionRing (katoOddPlaceHensel K v),
      (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (katoGapAGenericMap K v Ω a)) =
      algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (katoGapAGenericMap K v Ω a) := by
    intro a
    have h1 := katoGapAGenericMap_compat K v Ω Ω' a
    have h2 := katoGapA_decomp_fix_hens K v Ω Ω' g a
    rw [h1, h2]
  have hb : ∀ b : B.Ring,
      (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (katoGapAStrictToGeneric K v Ω (ι B b))) =
      algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
        (katoGapAStrictToGeneric K v Ω (ι (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B) b)) := by
    intro b
    change (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
          (algebraMap (katoOddPlaceStrict K v Ω) _ (strictIteratedEquiv _ Ω (katoGapAHens_hpt K v Ω)
            (ι B b)))) =
      algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
        (algebraMap (katoOddPlaceStrict K v Ω) _ (strictIteratedEquiv _ Ω (katoGapAHens_hpt K v Ω)
          (ι (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B) b)))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      katoGapA_decomp_algebraMap_iterated, mapRingHom_ι]
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    erw [nbhdBaseChangeLift_tmul, nbhdBaseChangeLift_tmul]
    rw [(algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').map_mul,
      (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').map_mul, map_mul, ha a, hb b]
  | add x y hx hy =>
    rw [(nbhdBaseChangeLift Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
      (katoGapA_isPushout K v Ω) B).map_add]
    erw [(nbhdBaseChangeLift Ω (katoGapAStrictToGeneric K v Ω) (katoGapAGenericMap K v Ω)
      (katoGapA_isPushout K v Ω) (Nbhd.pushPt (katoGapAHensResidueAlgHom K v Ω Ω' g) B)).map_add]
    rw [(algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').map_add,
      (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').map_add, map_add, hx, hy]

end Place

end ZInQ.Manuscript.RC.KatoSupport

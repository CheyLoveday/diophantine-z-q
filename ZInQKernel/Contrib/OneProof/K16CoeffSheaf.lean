import ZInQKernel.Contrib.OneProof.K16IwasawaGlueGapAL4
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisComparison
import ZInQKernel.Contrib.OneProof.K16CoeffFieldStalk
import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImageComp
import ZInQKernel.Contrib.OneProof.GaloisRestrict
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericCounit

/-! # The K16 coefficient sheaves from a system of finite Galois modules

Let `K` be a number field, `M ≠ 0`, `U = Spec 𝓞_K[1/(2M)]`, `Ω_K` a separable closure of `K`
and `π : Gal(Ω_K/K) →* H` a continuous homomorphism; in the application `H = G_{K,S}` and `π`
is restriction to `K_S`. A coefficient system (`GaloisCoeffSystem H`) is an inverse system
`(M_n, τ_n)` of discrete `H`-modules with compatible actions of `O_n = cycLevel n` and
`2ⁿ M_n = 0`.

**(A), (B).**
* `coeffX S n` is the étale sheaf `η_* M̃_n` on `U` (`sModuleSheaf` along the generic point).
* `coeffτ S n` gives the transitions.
* `coeffAct S n` gives the `O_n`-actions.
* `coeff_hc` proves `IsCompatAction cycTransition coeffX coeffτ coeffAct`.
* `coeff_htors` proves `2ⁿ • 𝟙 = 0`.

**(C).** At a deleted odd place `v`:
* `coeffEmbedding` constructs the embedding data (`OddPlaceEmbedding`):
  - the field map `φ = coeffφ : K → K^h_v`; the generic point of the henselian trait factors through
    it (`coeff_hφ`);
  - a `K`-embedding `ε : Ω_K → Ω'`;
  - the restriction `ρ_v : D_v → Gal(Ω_K/K)` along `ε`, with `ε ∘ ρ_v(δ) = δ ∘ ε`.
* `coeff_hGS` proves that the generic-point counit `η^* η_* G ≅ G` is an isomorphism on `Spec K`
  (from `etaleGenericCounit_isIso`).
* `coeffNIso` gives `N_v(η_* M̃) ≅ res_{D_v} M` as discrete `D_v`-modules, naturally in `M`
  (`coeffNIso_naturality`). The proof factors `t_{U,v}` through the generic point, applies the
  counit, identifies pullback along the field extension with restriction of Galois modules
  (`fieldStalkResIso`), and uses the counit of the field equivalence.
* `coeffιs`, `coeff_hτ`, `coeff_hg` and `coeff_hNfin` give the glue's `ιs`, `hτ`, `hg` and `hNfin`
  from local identifications `res_{D_v} M_n ≅ levelTwist I P_n N_n`. These must be compatible with
  the transitions and with the group elements.
* For `M_n = A_n ⊗ P_n` with `I_v` acting trivially on `res P_n` (`GaloisCoeffSystem.ofTensor`),
  `coeffLocalIsoOfTensor` gives these identifications, with `N_n = res A_n` and `P'_n = res P_n`
  descended to `D_v ⧸ I_v`. `coeffOfTensor_hτloc` and `coeffOfTensor_hgloc` give the
  compatibilities.
* `coeffK16LevelCycDataOfSystem` feeds all of this into `katoK16LevelCycDataOfGapA`, producing the
  glue's `K16LevelCycData`. `coeff_hNfin_all'` gives `hNfin` at every deleted odd place.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology

noncomputable section

universe u

namespace ZInQ.Contrib.K16CoeffSheaf

section EndMap

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- An additive functor induces a ring homomorphism on endomorphism rings. -/
def endMap (F : C ⥤ D) [F.Additive] (X : C) : End X →+* End (F.obj X) where
  toFun f := End.of (F.map f.asHom)
  map_one' := by
    rw [End.one_asHom, CategoryTheory.Functor.map_id]
    rfl
  map_mul' f g := by
    rw [End.mul_asHom, CategoryTheory.Functor.map_comp]
    rfl
  map_zero' := by
    have h0 : (0 : End X).asHom = 0 := rfl
    rw [h0, CategoryTheory.Functor.map_zero]
    rfl
  map_add' f g := by
    have hfg : (f + g).asHom = f.asHom + g.asHom := rfl
    rw [hfg, CategoryTheory.Functor.map_add]
    rfl

theorem endMap_asHom (F : C ⥤ D) [F.Additive] (X : C) (f : End X) :
    (endMap F X f).asHom = F.map f.asHom := rfl

end EndMap

section System

/-- An inverse system of discrete `H`-modules `M_n`, with compatible `O_n = cycLevel n`-actions
and `2ⁿ M_n = 0`. -/
structure GaloisCoeffSystem (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] where
  /-- The modules `M_n`. -/
  mod : ℕ → DiscreteModCat H
  /-- The transitions `M_{n+1} → M_n`. -/
  trans : ∀ n, mod (n + 1) ⟶ mod n
  /-- The `O_n`-actions by `H`-equivariant endomorphisms. -/
  act : ∀ n, cycLevel n →+* End (mod n)
  /-- The actions are compatible with the transitions. -/
  compat : IsCompatAction cycTransition mod trans act
  /-- `2ⁿ M_n = 0`. -/
  tors : ∀ n, (2 ^ n : ℕ) • 𝟙 (mod n) = 0

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  (ΩK : Type) [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (ΩK ≃ₐ[K] ΩK) →* H) (hπ : Continuous π)

/-- The generic point `η : Spec K ⟶ U`. -/
abbrev coeffEta : Spec (CommRingCat.of K) ⟶ k16U K M := k16GenericPoint K M (NeZero.ne M)

/-- `M ↦ η_* M̃`, from discrete `H`-modules to étale sheaves on `U = Spec 𝓞_K[1/(2M)]`. -/
abbrev coeffFunctor : DiscreteModCat H ⥤ EtaleAb (k16U K M) :=
  sModuleSheaf (coeffEta (K := K) (M := M)) ΩK π hπ

instance coeffFunctor_additive : (coeffFunctor (M := M) ΩK π hπ).Additive := by
  have : (etaleSheafEquiv K ΩK).inverse.Additive :=
    inferInstanceAs (etaleSheafEquiv K ΩK).symm.functor.Additive
  dsimp only [coeffFunctor, sModuleSheaf, galoisSheaf]
  infer_instance

variable (S : GaloisCoeffSystem H)

/-- **(A)** The coefficient sheaves `X n = η_* M̃_n`. -/
abbrev coeffX (n : ℕ) : EtaleAb (k16U K M) := (coeffFunctor (M := M) ΩK π hπ).obj (S.mod n)

/-- The transitions `X (n+1) ⟶ X n`. -/
abbrev coeffτ (n : ℕ) : coeffX (M := M) ΩK π hπ S (n + 1) ⟶ coeffX ΩK π hπ S n :=
  (coeffFunctor (M := M) ΩK π hπ).map (S.trans n)

/-- The `O_n`-actions on `X n`. -/
abbrev coeffAct (n : ℕ) : cycLevel n →+* End (coeffX (M := M) ΩK π hπ S n) :=
  (endMap (coeffFunctor (M := M) ΩK π hπ) (S.mod n)).comp (S.act n)

/-- **`hc`**: the actions commute with the transitions. -/
theorem coeff_hc :
    IsCompatAction cycTransition (coeffX (M := M) ΩK π hπ S) (coeffτ ΩK π hπ S)
      (coeffAct ΩK π hπ S) := by
  intro n r
  change (endMap (coeffFunctor (M := M) ΩK π hπ) _ (S.act (n + 1) r)).asHom ≫
      (coeffFunctor (M := M) ΩK π hπ).map (S.trans n) =
    (coeffFunctor (M := M) ΩK π hπ).map (S.trans n) ≫
      (endMap (coeffFunctor (M := M) ΩK π hπ) _ (S.act n (cycTransition n r))).asHom
  rw [endMap_asHom, endMap_asHom, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, S.compat n r]

/-- **`htors`**: `2ⁿ • 𝟙 (X n) = 0`. -/
theorem coeff_htors (n : ℕ) : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (coeffX (M := M) ΩK π hπ S n) = 0 :=
  ⟨n, by
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul, S.tors n,
      CategoryTheory.Functor.map_zero]⟩

end System

section OddPlace

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]

/-- The `K^h_v`-algebra structure on `Ω'` used by the generic stalk `katoGapAGeneric`. -/
abbrev coeffKhAlgebra : Algebra (FractionRing (katoOddPlaceHensel K v)) Ω' :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

variable (ΩK : Type) [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]

/-- **Embedding data at a deleted odd place.**
* `φ : K → K^h_v` is a field map through which the generic point of the henselian trait
  factors (`hφ`).
* `ε : Ω_K → Ω'` is compatible with `φ`.
* `ρ : D_v → Gal(Ω_K/K)` is a continuous homomorphism with `ε ∘ ρ(δ) = δ ∘ ε`, where `δ` acts on
  `Ω'` as an element of `Gal(Ω'/K^h_v) ≃ D_v`; this is restriction of automorphisms to `ε(Ω_K)`. -/
structure OddPlaceEmbedding where
  /-- The field map `K → K^h_v`. -/
  φ : K →+* FractionRing (katoOddPlaceHensel K v)
  /-- The generic point of the trait factors through `Spec K`. -/
  hφ : katoK16OddGeneric K v = Spec.map (CommRingCat.ofHom φ) ≫ coeffEta (K := K) (M := M)
  /-- The embedding of separable closures. -/
  ε : ΩK →+* Ω'
  /-- Compatibility of `ε` with `φ`. -/
  hε : letI := coeffKhAlgebra v Ω Ω'
    ε.comp (algebraMap K ΩK) = (algebraMap (FractionRing (katoOddPlaceHensel K v)) Ω').comp φ
  /-- The restriction homomorphism `D_v → Gal(Ω_K/K)`. -/
  ρ : katoOddPlaceD K v Ω Ω' →* (ΩK ≃ₐ[K] ΩK)
  /-- `ρ` is continuous. -/
  hρ : Continuous ρ
  /-- `ε ∘ ρ(δ) = δ ∘ ε`. -/
  hρε : ∀ (δ : katoOddPlaceD K v Ω Ω') (y : ΩK),
    ε (ρ δ y) = (katoOddPlaceDecompEquiv K v Ω Ω').symm δ (ε y)

variable {v Ω Ω' ΩK} (E : OddPlaceEmbedding v Ω Ω' ΩK)

/-- The field step: as discrete `D_v`-modules, the generic stalk of the pullback to `K^h_v`
of a sheaf `G` on `Spec K` is `ρ^*(G_x̄)`, naturally in `G`. -/
def coeffFieldIso :
    (etaleSheafEquiv K ΩK).functor ⋙ discreteResHom E.ρ E.hρ ≅
      etaleInverseImage (Spec.map (CommRingCat.ofHom E.φ)) ⋙ katoGapAGeneric K v Ω Ω' :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  letI := StrictHenselizationGalois.baseFracAlgebra (katoOddPlaceLocalRing K v)
    (FractionRing (katoOddPlaceLocalRing K v))
  haveI := StrictHenselizationGalois.isScalarTower_baseFrac (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  haveI hsc := StrictHenselizationGalois.isSepClosure_henselization (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (FractionRing (katoOddPlaceHensel K v))
  haveI := hsc.sep_closed
  haveI := hsc.separable
  fieldStalkResIso E.φ ΩK Ω' E.ε E.hε E.ρ E.hρ
    (katoOddPlaceDecompEquiv K v Ω Ω').symm.toMulEquiv.toMonoidHom
    (katoOddPlaceDecompEquiv K v Ω Ω').symm.continuous E.hρε

variable (hGS : ∀ G : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat,
  IsIso ((etaleInverseImageAdjunction (coeffEta (K := K) (M := M))).counit.app G))

/-- The counit `η^* η_* ≅ 𝟭` under the generic-point hypothesis. -/
def coeffCounitIso :
    etaleDirectImage (coeffEta (K := K) (M := M)) AddCommGrpCat ⋙
        etaleInverseImage (coeffEta (K := K) (M := M)) ≅ 𝟭 _ :=
  haveI : IsIso (etaleInverseImageAdjunction (coeffEta (K := K) (M := M))).counit :=
    NatIso.isIso_of_isIso_app _
  asIso (etaleInverseImageAdjunction (coeffEta (K := K) (M := M))).counit

/-- `t_{U,v}^* ≅ η^* ⋙ φ^*`. -/
def coeffPullbackIso :
    etaleInverseImage (katoK16OddGeneric K v) ≅
      etaleInverseImage (coeffEta (K := K) (M := M)) ⋙
        etaleInverseImage (Spec.map (CommRingCat.ofHom E.φ)) :=
  eqToIso (congrArg etaleInverseImage E.hφ) ≪≫
    (etaleInverseImageComp (Spec.map (CommRingCat.ofHom E.φ)) (coeffEta (K := K) (M := M))).symm

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (ΩK ≃ₐ[K] ΩK) →* H) (hπ : Continuous π)

/-- Restriction `res_{D_v}` of discrete `H`-modules along `π ∘ ρ`. -/
abbrev coeffLocRes : DiscreteModCat H ⥤ DiscMod (katoOddPlaceD K v Ω Ω') :=
  inflation π hπ ⋙ discreteResHom E.ρ E.hρ

/-- **(C), core.** `N_v(η_* M̃) ≅ res_{D_v} M` as discrete `D_v`-modules, naturally in `M`. -/
def coeffNIso :
    coeffFunctor (M := M) ΩK π hπ ⋙ katoGapANFunctor K v Ω Ω' ≅ coeffLocRes E π hπ :=
  Functor.isoWhiskerLeft (inflation π hπ ⋙ (etaleSheafEquiv K ΩK).inverse ⋙
      etaleDirectImage (coeffEta (K := K) (M := M)) AddCommGrpCat)
    (Functor.isoWhiskerRight (coeffPullbackIso E) (katoGapAGeneric K v Ω Ω')) ≪≫
  Functor.isoWhiskerLeft (inflation π hπ ⋙ (etaleSheafEquiv K ΩK).inverse)
    (Functor.isoWhiskerRight (coeffCounitIso hGS)
      (etaleInverseImage (Spec.map (CommRingCat.ofHom E.φ)) ⋙ katoGapAGeneric K v Ω Ω')) ≪≫
  Functor.isoWhiskerLeft (inflation π hπ ⋙ (etaleSheafEquiv K ΩK).inverse)
    (coeffFieldIso E).symm ≪≫
  Functor.isoWhiskerLeft (inflation π hπ)
    (Functor.isoWhiskerRight (etaleSheafEquiv K ΩK).counitIso (discreteResHom E.ρ E.hρ))

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsTopologicalGroup H] in
/-- Naturality of `coeffNIso`. -/
theorem coeffNIso_naturality {A B : DiscreteModCat H} (f : A ⟶ B) :
    (katoGapANFunctor K v Ω Ω').map ((coeffFunctor (M := M) ΩK π hπ).map f) ≫
        (coeffNIso E hGS π hπ).hom.app B =
      (coeffNIso E hGS π hπ).hom.app A ≫ (coeffLocRes E π hπ).map f :=
  (coeffNIso E hGS π hπ).hom.naturality f

end OddPlace

section Tensor

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- A discrete `D`-module on which `I` acts trivially, as a discrete `D ⧸ I`-module. -/
def descendDisc (X : DiscMod D) (hX : ∀ i ∈ I, X.obj.ρ i = 1) : DiscMod (D ⧸ I) :=
  DiscMod.mk (descend I X.obj hX) (fun x => isOpen_quotient_of_isOpen_preimage I (X.isOpen_stab x))

/-- A morphism of such modules, descended. -/
def descendDiscMap {X Y : DiscMod D} (hX : ∀ i ∈ I, X.obj.ρ i = 1) (hY : ∀ i ∈ I, Y.obj.ρ i = 1)
    (f : X ⟶ Y) : descendDisc I X hX ⟶ descendDisc I Y hY :=
  DiscMod.homMk (descendMap I hX hY f.hom)

/-- Inflating the descended module gives the module back. -/
def inflDescendIso (X : DiscMod D) (hX : ∀ i ∈ I, X.obj.ρ i = 1) :
    (inflationFunctor I).obj (descendDisc I X hX) ≅ X := Iso.refl _

end Tensor

section Embedding

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

/-- `𝓞_K → K^h_v` is injective. -/
theorem coeff_base_injective :
    Function.Injective ((algebraMap (katoOddPlaceHensel K v)
      (FractionRing (katoOddPlaceHensel K v))).comp
        (algebraMap (𝓞 K) (katoOddPlaceHensel K v))) := by
  have h1 := StrictHenselizationGalois.base_injective (katoOddPlaceLocalRing K v)
  have h2 : Function.Injective (algebraMap (𝓞 K) (katoOddPlaceLocalRing K v)) :=
    IsLocalization.injective _ v.1.asIdeal.primeCompl_le_nonZeroDivisors
  exact h1.comp h2

/-- The field map `φ : K → K^h_v`. -/
def coeffφ : K →+* FractionRing (katoOddPlaceHensel K v) :=
  IsFractionRing.lift (coeff_base_injective v)

theorem coeffφ_algebraMap (x : 𝓞 K) :
    coeffφ v (algebraMap (𝓞 K) K x) =
      algebraMap (katoOddPlaceHensel K v) (FractionRing (katoOddPlaceHensel K v))
        (algebraMap (𝓞 K) (katoOddPlaceHensel K v) x) :=
  IsFractionRing.lift_algebraMap _ _

/-- The generic point of the henselian trait factors through the generic point of `U`. -/
theorem coeff_hφ :
    katoK16OddGeneric K v = Spec.map (CommRingCat.ofHom (coeffφ v)) ≫ coeffEta (K := K) (M := M) := by
  rw [coeffEta, k16GenericPoint, ← Spec.map_comp]
  unfold katoK16OddGeneric katoTraitGenericToFull
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers ((2 : 𝓞 K) * (M : 𝓞 K)))
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    IsLocalization.Away.lift_eq, coeffφ_algebraMap]

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsSepClosed Ω']
  (ΩK : Type) [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]

/-- **The embedding data at a deleted odd place, constructed.**
* `φ = coeffφ`;
* `ε` is a `K`-embedding `Ω_K → Ω'`, which exists because `Ω'` is algebraically closed of
  characteristic `0`;
* `ρ` is restriction along `ε`, composed with `D_v ≃ Gal(Ω'/K^h_v)`. -/
def coeffEmbedding : OddPlaceEmbedding v Ω Ω' ΩK :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  letI := StrictHenselizationGalois.baseFracAlgebra (katoOddPlaceLocalRing K v)
    (FractionRing (katoOddPlaceLocalRing K v))
  haveI := StrictHenselizationGalois.isScalarTower_baseFrac (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  haveI hsc := StrictHenselizationGalois.isSepClosure_henselization (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (FractionRing (katoOddPlaceHensel K v))
  haveI := hsc.separable
  letI : Algebra K (FractionRing (katoOddPlaceHensel K v)) := (coeffφ v).toAlgebra
  letI : Algebra K Ω' :=
    ((algebraMap (FractionRing (katoOddPlaceHensel K v)) Ω').comp (coeffφ v)).toAlgebra
  haveI : IsScalarTower K (FractionRing (katoOddPlaceHensel K v)) Ω' :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap K Ω').injective
  haveI : CharZero ΩK := charZero_of_injective_algebraMap (algebraMap K ΩK).injective
  haveI : IsAlgClosure K ΩK := ⟨inferInstance, inferInstance⟩
  haveI : IsAlgClosure (FractionRing (katoOddPlaceHensel K v)) Ω' := ⟨inferInstance, inferInstance⟩
  let j : ΩK →ₐ[K] Ω' := IsAlgClosed.lift
  { φ := coeffφ v
    hφ := coeff_hφ v
    ε := j.toRingHom
    hε := j.comp_algebraMap
    ρ := (henselGalRestrict (L := FractionRing (katoOddPlaceHensel K v)) j).comp
      (katoOddPlaceDecompEquiv K v Ω Ω').symm.toMulEquiv.toMonoidHom
    hρ := (henselGalRestrict_continuous (L := FractionRing (katoOddPlaceHensel K v)) j).comp
      (katoOddPlaceDecompEquiv K v Ω Ω').symm.continuous
    hρε := fun _ y => henselGalRestrict_spec j _ y }

end Embedding

section TensorLocal

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M] {v : oddClosedSupport K M}
  {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  {ΩK : Type} [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]
  (E : OddPlaceEmbedding v Ω Ω' ΩK)
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (ΩK ≃ₐ[K] ΩK) →* H) (hπ : Continuous π)
  (I : Subgroup (katoOddPlaceD K v Ω Ω')) [I.Normal]

/-- **Local identification for a tensor product.** For discrete `H`-modules `A`, `P` such that
`I_v` acts trivially on `res_{D_v} P`, `res_{D_v}(A ⊗ P) ≅ levelTwist I P' (res_{D_v} A)` with
`P' = res_{D_v} P` as a `D_v ⧸ I_v`-module. -/
def coeffLocalIsoOfTensor (A P : DiscMod H)
    (hP : ∀ i ∈ I, (DiscMod.obj ((coeffLocRes E π hπ).obj P)).ρ i = 1) :
    (coeffLocRes E π hπ).obj (tensObj A P) ≅
      levelTwist I (descendDisc I ((coeffLocRes E π hπ).obj P) hP) ((coeffLocRes E π hπ).obj A) :=
  Iso.refl _

omit [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK] in
/-- Compatibility of `coeffLocalIsoOfTensor` with `f ⊗ g` (transitions). -/
theorem coeffLocalIsoOfTensor_tens {A A' P P' : DiscMod H} (f : A' ⟶ A) (g : P' ⟶ P)
    (hP : ∀ i ∈ I, (DiscMod.obj ((coeffLocRes E π hπ).obj P)).ρ i = 1)
    (hP' : ∀ i ∈ I, (DiscMod.obj ((coeffLocRes E π hπ).obj P')).ρ i = 1) :
    (coeffLocRes E π hπ).map (tensMap f P' ≫ tensMapRight A g) ≫
        (coeffLocalIsoOfTensor E π hπ I A P hP).hom =
      (coeffLocalIsoOfTensor E π hπ I A' P' hP').hom ≫
        levelTwistMap I ((coeffLocRes E π hπ).map f)
          (descendDiscMap I hP' hP ((coeffLocRes E π hπ).map g)) :=
  rfl

omit [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK] in
/-- Compatibility of `coeffLocalIsoOfTensor` with `1 ⊗ r` (group elements). -/
theorem coeffLocalIsoOfTensor_right (A : DiscMod H) {P : DiscMod H} (r : P ⟶ P)
    (hP : ∀ i ∈ I, (DiscMod.obj ((coeffLocRes E π hπ).obj P)).ρ i = 1) :
    (coeffLocRes E π hπ).map (tensMapRight A r) ≫ (coeffLocalIsoOfTensor E π hπ I A P hP).hom =
      (coeffLocalIsoOfTensor E π hπ I A P hP).hom ≫
        tensMapRight ((coeffLocRes E π hπ).obj A)
          ((inflationFunctor I).map (descendDiscMap I hP hP ((coeffLocRes E π hπ).map r))) :=
  rfl

/-- A coefficient system `M_n = A_n ⊗ P_n` with transitions `τ_A ⊗ τ_P`. -/
def GaloisCoeffSystem.ofTensor (A P : ℕ → DiscMod H) (τA : ∀ n, A (n + 1) ⟶ A n)
    (τP : ∀ n, P (n + 1) ⟶ P n)
    (act : ∀ n, cycLevel n →+* End (show DiscreteModCat H from tensObj (A n) (P n)))
    (compat : IsCompatAction cycTransition (fun n => (show DiscreteModCat H from tensObj (A n) (P n)))
      (fun n => tensMap (τA n) (P (n + 1)) ≫ tensMapRight (A n) (τP n)) act)
    (tors : ∀ n, (2 ^ n : ℕ) • 𝟙 (show DiscreteModCat H from tensObj (A n) (P n)) = 0) :
    GaloisCoeffSystem H where
  mod n := tensObj (A n) (P n)
  trans n := tensMap (τA n) (P (n + 1)) ≫ tensMapRight (A n) (τP n)
  act := act
  compat := compat
  tors := tors

variable (A P : ℕ → DiscMod H) (τA : ∀ n, A (n + 1) ⟶ A n) (τP : ∀ n, P (n + 1) ⟶ P n)
  (act : ∀ n, cycLevel n →+* End (show DiscreteModCat H from tensObj (A n) (P n)))
  (compat : IsCompatAction cycTransition (fun n => (show DiscreteModCat H from tensObj (A n) (P n)))
    (fun n => tensMap (τA n) (P (n + 1)) ≫ tensMapRight (A n) (τP n)) act)
  (tors : ∀ n, (2 ^ n : ℕ) • 𝟙 (show DiscreteModCat H from tensObj (A n) (P n)) = 0)
  (hP : ∀ n, ∀ i ∈ I, (DiscMod.obj ((coeffLocRes E π hπ).obj (P n))).ρ i = 1)

omit [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK] in
/-- **`hτloc`** for a tensor system. -/
theorem coeffOfTensor_hτloc (n : ℕ) :
    (coeffLocRes E π hπ).map ((GaloisCoeffSystem.ofTensor A P τA τP act compat tors).trans n) ≫
        (coeffLocalIsoOfTensor E π hπ I (A n) (P n) (hP n)).hom =
      (coeffLocalIsoOfTensor E π hπ I (A (n + 1)) (P (n + 1)) (hP (n + 1))).hom ≫
        levelTwistMap I ((coeffLocRes E π hπ).map (τA n))
          (descendDiscMap I (hP (n + 1)) (hP n) ((coeffLocRes E π hπ).map (τP n))) :=
  coeffLocalIsoOfTensor_tens E π hπ I (τA n) (τP n) (hP n) (hP (n + 1))

omit [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK] in
/-- **`hgloc`** for a tensor system whose group elements act by `1 ⊗ r_g`. -/
theorem coeffOfTensor_hgloc (rG : ∀ n, CycGroup n → (P n ⟶ P n))
    (hact : ∀ n (g : CycGroup n), (act n (MonoidAlgebra.single g 1)).asHom = tensMapRight (A n) (rG n g))
    (n : ℕ) (g : CycGroup n) :
    (coeffLocRes E π hπ).map
        (((GaloisCoeffSystem.ofTensor A P τA τP act compat tors).act n
          (MonoidAlgebra.single g 1)).asHom) ≫
        (coeffLocalIsoOfTensor E π hπ I (A n) (P n) (hP n)).hom =
      (coeffLocalIsoOfTensor E π hπ I (A n) (P n) (hP n)).hom ≫
        tensMapRight ((coeffLocRes E π hπ).obj (A n))
          ((inflationFunctor I).map (descendDiscMap I (hP n) (hP n) ((coeffLocRes E π hπ).map (rG n g)))) := by
  change (coeffLocRes E π hπ).map ((act n (MonoidAlgebra.single g 1)).asHom) ≫ _ = _
  rw [hact n g]
  exact coeffLocalIsoOfTensor_right E π hπ I (A n) (rG n g) (hP n)

end TensorLocal

section GenericCounit

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- **The generic-point counit is an isomorphism** for `η : Spec K ⟶ Spec 𝓞_K[1/(2M)]`. -/
theorem coeff_hGS (G : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat) :
    IsIso ((etaleInverseImageAdjunction (coeffEta (K := K) (M := M))).counit.app G) := by
  let _ : Algebra (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K :=
    (IsLocalization.Away.lift ((2 : 𝓞 K) * (M : 𝓞 K))
      (k16_isUnit_twoM K M (NeZero.ne M))).toAlgebra
  have : IsScalarTower (𝓞 K) (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.Away.lift_eq _ _ x).symm)
  have : IsFractionRing (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers ((2 : 𝓞 K) * (M : 𝓞 K))) _ _
  have : IsDomain (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) :=
    (IsFractionRing.injective (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K).isDomain _
  exact ZInQ.Contrib.EtaleGenericStalk.etaleGenericCounit_isIso
    (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K G

end GenericCounit

section LevelData

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M] {v : oddClosedSupport K M}
  {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
  {ΩK : Type} [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]
  (E : OddPlaceEmbedding v Ω Ω' ΩK)
  (hGS : ∀ G : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat,
    IsIso ((etaleInverseImageAdjunction (coeffEta (K := K) (M := M))).counit.app G))
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (ΩK ≃ₐ[K] ΩK) →* H) (hπ : Continuous π) (S : GaloisCoeffSystem H)

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
include E hGS in
/-- **`hNfin`**: the generic stalks `N_v(X n)` are finite when the `M_n` are. -/
theorem coeff_hNfin (n : ℕ) [Finite (ObjectProperty.FullSubcategory.obj (S.mod n)).V] :
    Finite ((katoGapANFunctor K v Ω Ω').obj (coeffX (M := M) ΩK π hπ S n)).obj.V := by
  have h : Finite ((DiscMod.ι _ ⋙ Action.forget _ _).obj ((coeffLocRes E π hπ).obj (S.mod n))) :=
    inferInstanceAs (Finite (ObjectProperty.FullSubcategory.obj (S.mod n)).V)
  exact Finite.of_equiv _ (((DiscMod.ι _ ⋙ Action.forget _ _).mapIso
    ((coeffNIso E hGS π hπ).app (S.mod n))).addCommGroupIsoToAddEquiv.toEquiv.symm)

variable (I : Subgroup (katoOddPlaceD K v Ω Ω')) [I.Normal]
  (P : ℕ → DiscMod (katoOddPlaceD K v Ω Ω' ⧸ I)) (N : ℕ → DiscMod (katoOddPlaceD K v Ω Ω'))
  (πN : ∀ n, N (n + 1) ⟶ N n) (πP : ∀ n, P (n + 1) ⟶ P n)
  (rmul : ∀ n, CycGroup n → (P n ⟶ P n))
  (eloc : ∀ n, (coeffLocRes E π hπ).obj (S.mod n) ≅ levelTwist I (P n) (N n))

/-- **`ιs`**: `N_v(X n) ≅ levelTwist I P_n N_n`, from `coeffNIso` and a local identification. -/
def coeffιs (n : ℕ) :
    (katoGapANFunctor K v Ω Ω').obj (coeffX (M := M) ΩK π hπ S n) ≅ levelTwist I (P n) (N n) :=
  (coeffNIso E hGS π hπ).app (S.mod n) ≪≫ eloc n

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- **`hτ`** from the local compatibility with the transitions. -/
theorem coeff_hτ
    (hτloc : ∀ n, (coeffLocRes E π hπ).map (S.trans n) ≫ (eloc n).hom =
      (eloc (n + 1)).hom ≫ levelTwistMap I (πN n) (πP n)) (n : ℕ) :
    (katoGapANFunctor K v Ω Ω').map (coeffτ (M := M) ΩK π hπ S n) ≫
        (coeffιs E hGS π hπ S I P N eloc n).hom =
      (coeffιs E hGS π hπ S I P N eloc (n + 1)).hom ≫ levelTwistMap I (πN n) (πP n) := by
  change (katoGapANFunctor K v Ω Ω').map ((coeffFunctor (M := M) ΩK π hπ).map (S.trans n)) ≫
      ((coeffNIso E hGS π hπ).hom.app (S.mod n) ≫ (eloc n).hom) =
    ((coeffNIso E hGS π hπ).hom.app (S.mod (n + 1)) ≫ (eloc (n + 1)).hom) ≫
      levelTwistMap I (πN n) (πP n)
  rw [← Category.assoc, coeffNIso_naturality E hGS π hπ (S.trans n), Category.assoc, hτloc n,
    Category.assoc]

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- **`hg`** from the local compatibility with the group elements. -/
theorem coeff_hg
    (hgloc : ∀ n (g : CycGroup n),
      (coeffLocRes E π hπ).map ((S.act n (MonoidAlgebra.single g 1)).asHom) ≫ (eloc n).hom =
        (eloc n).hom ≫ tensMapRight (N n) ((inflationFunctor I).map (rmul n g)))
    (n : ℕ) (g : CycGroup n) :
    (katoGapANFunctor K v Ω Ω').map ((coeffAct (M := M) ΩK π hπ S n
        (MonoidAlgebra.single g 1)).asHom) ≫ (coeffιs E hGS π hπ S I P N eloc n).hom =
      (coeffιs E hGS π hπ S I P N eloc n).hom ≫
        tensMapRight (N n) ((inflationFunctor I).map (rmul n g)) := by
  change (katoGapANFunctor K v Ω Ω').map ((coeffFunctor (M := M) ΩK π hπ).map
        ((S.act n (MonoidAlgebra.single g 1)).asHom)) ≫
      ((coeffNIso E hGS π hπ).hom.app (S.mod n) ≫ (eloc n).hom) =
    ((coeffNIso E hGS π hπ).hom.app (S.mod n) ≫ (eloc n).hom) ≫
      tensMapRight (N n) ((inflationFunctor I).map (rmul n g))
  rw [← Category.assoc, coeffNIso_naturality E hGS π hπ, Category.assoc, hgloc n g,
    Category.assoc]

end LevelData

section GlueLevelData

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω : oddClosedSupport K M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing K v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  {Ω' : oddClosedSupport K M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing K v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict K v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict K v (Ω v)) (FractionRing (katoOddPlaceStrict K v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] (data : ∀ v, KatoGapAStrictSectionsData K v (Ω v) (Ω' v))
  {ι Act : Type} (part : oddClosedSupport K M ≃ ι ⊕ Act)
  {κι : ι → Type} [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] {Wb : ι → Type}
  [∀ q, AddCommGroup (Wb q)] [∀ q, Module ℤ_[2] (Wb q)]
  {b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)} {Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q}
  {σ : ι → cycIwasawaRingˣ}


variable {ΩK : Type} [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (ΩK ≃ₐ[K] ΩK) →* H) (hπ : Continuous π) (S : GaloisCoeffSystem H)
  (E : ∀ v, OddPlaceEmbedding v (Ω v) (Ω' v) ΩK)
  (hGS : ∀ G : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat,
    IsIso ((etaleInverseImageAdjunction (coeffEta (K := K) (M := M))).counit.app G))

/-- **The glue's level data for the coefficient sheaves `X n = η_* M̃_n`.** All of L4's local
level data are passed through unchanged; `ιs`, `hτ`, `hg` are supplied by `coeffιs`,
`coeff_hτ`, `coeff_hg` from local identifications `eloc` of `res_{D_v} M_n` with
`levelTwist I P_n N_n` compatible with the transitions (`hτloc`) and the group elements
(`hgloc`). -/
def coeffK16LevelCycData
    (P : ∀ q, ℕ → DiscMod (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
      katoK16GapAI part (Ω := Ω) (Ω' := Ω') q))
    [∀ q n, Module.Free ℤ (P q n).obj.V] [∀ q n, Module.Finite ℤ (P q n).obj.V]
    {N' : ∀ q, Subgroup (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)}
    {Fq : ∀ q, katoK16GapAI part (Ω := Ω) (Ω' := Ω') q}
    (hq : ∀ q, HasTwoAdicFrobenius (N' q) (Fq q))
    (N : ∀ q, ℕ → DiscMod (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q))
    (htriv : ∀ q n (g : katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (m : (N q n).obj.V), g • m = m)
    (eN : ∀ q n, (N q n).obj.V ≃+ (κι q → ZMod (2 ^ n)))
    (eP : ∀ q n, (P q n).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : ∀ q n, CycGroup n → (P q n ⟶ P q n))
    (hrmul : ∀ q n g p, eP q n ((rmul q n g).hom.hom.hom p) = eP q n p * MonoidAlgebra.single g 1)
    (Φ : ∀ q, katoK16GapAD part (Ω := Ω) (Ω' := Ω') q)
    (hΦ : ∀ q, (Φ q : katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
        katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) =
      katoOddPlaceFrob K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q)))
        (Ω' (part.symm (Sum.inl q))))
    (qq qinv : ι → ℕ)
    (htame : ∀ q (U : Subgroup (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)), IsOpen (U : Set (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)) →
      (Fq q)⁻¹ * conjInv (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (Φ q) (Fq q) ^ qq q ∈ N' q ⊔ U)
    (hqinv : ∀ q n (m : (N q n).obj.V), (qinv q * qq q) • m = m)
    (hFr : ∀ q n (m : (N q n).obj.V), eN q n (qinv q • ((N q n).obj.ρ (Φ q)).asHom.hom m) =
      (frModMatrix (b q) (Fr q) n).mulVec (eN q n m))
    (hP : ∀ q n (p : (P q n).obj.V),
      intToLevel n (eP q n (((P q n).obj.ρ (Φ q : katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
          katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)).asHom.hom p)) =
        seqRingLimProj cycTransition n (((σ q)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
          intToLevel n (eP q n p))
    (πN : ∀ q n, N q (n + 1) ⟶ N q n) (πP : ∀ q n, P q (n + 1) ⟶ P q n)
    (hcN : ∀ q n a i, eN q n ((πN q n).hom.hom.hom a) i = cycCoeffReduction n (eN q (n + 1) a i))
    (hcP : ∀ q n p, eP q n ((πP q n).hom.hom.hom p) = intGroupReduction n (eP q (n + 1) p))
    (eloc : ∀ q n, (coeffLocRes (E (part.symm (Sum.inl q))) π hπ).obj (S.mod n) ≅
      levelTwist (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (P q n) (N q n))
    (hτloc : ∀ q n, (coeffLocRes (E (part.symm (Sum.inl q))) π hπ).map (S.trans n) ≫
        (eloc q n).hom =
      (eloc q (n + 1)).hom ≫ levelTwistMap (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (πN q n) (πP q n))
    (hgloc : ∀ q n (g : CycGroup n),
      (coeffLocRes (E (part.symm (Sum.inl q))) π hπ).map
          ((S.act n (MonoidAlgebra.single g 1)).asHom) ≫ (eloc q n).hom =
        (eloc q n).hom ≫ tensMapRight (N q n)
          ((inflationFunctor (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)).map (rmul q n g))) :
    K16LevelCycData K M (X := coeffX ΩK π hπ S) (τ := coeffτ ΩK π hπ S) (act := coeffAct ΩK π hπ S)
      (katoK16GapAOfData data) part κι Wb b Fr σ :=
  katoK16LevelCycDataOfGapA data part P hq N htriv eN eP rmul hrmul Φ hΦ qq qinv htame hqinv hFr
    hP πN πP hcN hcP
    (fun q n => coeffιs (E (part.symm (Sum.inl q))) hGS π hπ S _ (P q) (N q) (eloc q) n)
    (fun q n => coeff_hτ (E (part.symm (Sum.inl q))) hGS π hπ S _ (P q) (N q) (πN q) (πP q)
      (eloc q) (hτloc q) n)
    (fun q n g => coeff_hg (E (part.symm (Sum.inl q))) hGS π hπ S _ (P q) (N q) (rmul q)
      (eloc q) (hgloc q) n g)

/-- **The glue's level data, with no hypotheses beyond L4's local data and `eloc`.** The
embedding data are `coeffEmbedding` and the generic-point counit is `coeff_hGS`. -/
def coeffK16LevelCycDataOfSystem
    (P : ∀ q, ℕ → DiscMod (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
      katoK16GapAI part (Ω := Ω) (Ω' := Ω') q))
    [∀ q n, Module.Free ℤ (P q n).obj.V] [∀ q n, Module.Finite ℤ (P q n).obj.V]
    {N' : ∀ q, Subgroup (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)}
    {Fq : ∀ q, katoK16GapAI part (Ω := Ω) (Ω' := Ω') q}
    (hq : ∀ q, HasTwoAdicFrobenius (N' q) (Fq q))
    (N : ∀ q, ℕ → DiscMod (katoK16GapAD part (Ω := Ω) (Ω' := Ω') q))
    (htriv : ∀ q n (g : katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (m : (N q n).obj.V), g • m = m)
    (eN : ∀ q n, (N q n).obj.V ≃+ (κι q → ZMod (2 ^ n)))
    (eP : ∀ q n, (P q n).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : ∀ q n, CycGroup n → (P q n ⟶ P q n))
    (hrmul : ∀ q n g p, eP q n ((rmul q n g).hom.hom.hom p) = eP q n p * MonoidAlgebra.single g 1)
    (Φ : ∀ q, katoK16GapAD part (Ω := Ω) (Ω' := Ω') q)
    (hΦ : ∀ q, (Φ q : katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
        katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) =
      katoOddPlaceFrob K (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q)))
        (Ω' (part.symm (Sum.inl q))))
    (qq qinv : ι → ℕ)
    (htame : ∀ q (U : Subgroup (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)), IsOpen (U : Set (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)) →
      (Fq q)⁻¹ * conjInv (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (Φ q) (Fq q) ^ qq q ∈ N' q ⊔ U)
    (hqinv : ∀ q n (m : (N q n).obj.V), (qinv q * qq q) • m = m)
    (hFr : ∀ q n (m : (N q n).obj.V), eN q n (qinv q • ((N q n).obj.ρ (Φ q)).asHom.hom m) =
      (frModMatrix (b q) (Fr q) n).mulVec (eN q n m))
    (hP : ∀ q n (p : (P q n).obj.V),
      intToLevel n (eP q n (((P q n).obj.ρ (Φ q : katoK16GapAD part (Ω := Ω) (Ω' := Ω') q ⧸
          katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)).asHom.hom p)) =
        seqRingLimProj cycTransition n (((σ q)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
          intToLevel n (eP q n p))
    (πN : ∀ q n, N q (n + 1) ⟶ N q n) (πP : ∀ q n, P q (n + 1) ⟶ P q n)
    (hcN : ∀ q n a i, eN q n ((πN q n).hom.hom.hom a) i = cycCoeffReduction n (eN q (n + 1) a i))
    (hcP : ∀ q n p, eP q n ((πP q n).hom.hom.hom p) = intGroupReduction n (eP q (n + 1) p))
    (eloc : ∀ q n, (coeffLocRes (coeffEmbedding (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q))) (Ω' (part.symm (Sum.inl q))) ΩK) π hπ).obj (S.mod n) ≅
      levelTwist (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (P q n) (N q n))
    (hτloc : ∀ q n, (coeffLocRes (coeffEmbedding (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q))) (Ω' (part.symm (Sum.inl q))) ΩK) π hπ).map (S.trans n) ≫
        (eloc q n).hom =
      (eloc q (n + 1)).hom ≫ levelTwistMap (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q) (πN q n) (πP q n))
    (hgloc : ∀ q n (g : CycGroup n),
      (coeffLocRes (coeffEmbedding (part.symm (Sum.inl q)) (Ω (part.symm (Sum.inl q))) (Ω' (part.symm (Sum.inl q))) ΩK) π hπ).map
          ((S.act n (MonoidAlgebra.single g 1)).asHom) ≫ (eloc q n).hom =
        (eloc q n).hom ≫ tensMapRight (N q n)
          ((inflationFunctor (katoK16GapAI part (Ω := Ω) (Ω' := Ω') q)).map (rmul q n g))) :
    K16LevelCycData K M (X := coeffX ΩK π hπ S) (τ := coeffτ ΩK π hπ S) (act := coeffAct ΩK π hπ S)
      (katoK16GapAOfData data) part κι Wb b Fr σ :=
  coeffK16LevelCycData (data := data) (part := part) (π := π) (hπ := hπ) (S := S)
    (E := fun v => coeffEmbedding v (Ω v) (Ω' v) ΩK) (hGS := coeff_hGS) (P := P) (hq := hq) (N := N)
    (htriv := htriv) (eN := eN) (eP := eP) (rmul := rmul) (hrmul := hrmul) (Φ := Φ) (hΦ := hΦ)
    (qq := qq) (qinv := qinv) (htame := htame) (hqinv := hqinv) (hFr := hFr) (hP := hP)
    (πN := πN) (πP := πP) (hcN := hcN) (hcP := hcP) (eloc := eloc) (hτloc := hτloc)
    (hgloc := hgloc)

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)] in
/-- **`hNfin`** at every deleted odd place, with no further hypotheses. -/
theorem coeff_hNfin_all' [∀ n, Finite (ObjectProperty.FullSubcategory.obj (S.mod n)).V]
    (v : oddClosedSupport K M) (n : ℕ) :
    Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (coeffX (M := M) ΩK π hπ S n)).obj.V :=
  coeff_hNfin (coeffEmbedding v (Ω v) (Ω' v) ΩK) coeff_hGS π hπ S n

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] in
include E hGS in
/-- **`hNfin`** at every deleted odd place, for finite `M_n`. -/
theorem coeff_hNfin_all [∀ n, Finite (ObjectProperty.FullSubcategory.obj (S.mod n)).V]
    (v : oddClosedSupport K M) (n : ℕ) :
    Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (coeffX (M := M) ΩK π hπ S n)).obj.V :=
  coeff_hNfin (E v) hGS π hπ S n

end GlueLevelData

end ZInQ.Contrib.K16CoeffSheaf

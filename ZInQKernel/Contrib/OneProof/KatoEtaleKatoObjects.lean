import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsLayerA
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsAlg
import ZInQKernel.Contrib.OneProof.KatoEtaleK16Additive

/-! # Kato's global objects and our coefficient form

Setting: `U = Spec ℤ[1/(2M)]`, `Y = Spec ℤ[1/2]`, `K_n = ℚ(ζ_{2^{n+2}})` (our tower index `n` is
Kato's `n + 2`), `U_n`, `Y_n` the corresponding rings of `S`-integers, `π_n : U_n ⟶ U`,
`ρ_n : U_{n+1} ⟶ U_n`, `j_n = katoFullOpen (Kn n) M : U_n ⟶ Y_n`, `G_n = Gal(K_n/ℚ)`, and a
tower `A_m` of discrete `Gal(Ω/ℚ)`-modules with maps `t m : A_{m+1} ⟶ A_m`, `A_m` killed by `2^m`,
`F̃_m = galoisSheaf A_m` on `U`.

* **(K1)** `katoKOLevel n m = H^q(Y_n, j_{n*} π_n^{-1} F̃_m)`; `katoKOCor`: Kato's corestriction
  (`etaleC2CorY` with the canonical trace of `ρ_n`); `katoKOH`: the compatible families
  `lim_n lim_m`, along corestrictions and coefficient maps.
* `katoKOCor_phi`: under Shapiro on `Y` (`katoKOPhi`), corestriction is `H^q(Y, j_* -)` of the
  layer trace (`katoTow_inverseSystemY`).
* `katoKOInd`: the induced-sheaf isomorphism `π_{n*}π_n^{-1}(galoisSheaf N) ≅ galoisSheaf(N ⊗ ℤ[G_n])`
  re-normalised by translations `c_n` (`katoKOC`) absorbing the twists between the independently
  chosen embeddings `K_n → Ω`; for it, corestriction is exactly the coefficient projection
  (`katoKOInd_cor`) and the Galois action is translation (`katoKOInd_action`).
* **(K2)** `katoKOActK`: the Galois action on Kato's levels; `katoKOKatoPsi`: the action of
  `Λ = lim_k ℤ/2^k[(ℤ/2^{k+2})^×]` (`fullIwasawaRing`) through `ℤ/2^m[G_n]`; `katoKOKato_compat`:
  compatibility with both transitions; `katoKOHMod`: Kato's global object as a `Λ`-module;
  `katoKOHModuleLam`: as a `KatoLam`-module through `katoFullEquiv`.
* **(K3)** `katoKOPsiIso` (levels), `katoKOE_isHom`, and `katoKOHIso`:
  `katoKOH ≅ lim_n lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[G_n]))` as `Λ`-modules, corestriction ↔
  coefficient projection, Galois action ↔ translation on the group-ring factor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Groups

/-- Restriction `G_{n+1} → G_n` is `deltaCGalRes`. -/
theorem katoKO_res_eq_galRes (n : ℕ) (σ : katoTowG (n + 1)) : katoTowRes n σ = deltaCGalRes n σ := by
  ext x
  apply (katoTowEmb n).toRingHom.injective
  change katoTowEmb n (katoTowRes n σ x) = katoTowEmb n (deltaCGalRes n σ x)
  rw [katoTowRes_commutes, deltaCGalRes_restrict n (katoTowEmb n) (katoTowEmb_zeta n)]

/-- Under the cyclotomic characters, restriction is reduction. -/
theorem katoKO_chi_res (n : ℕ) (σ : katoTowG (n + 1)) :
    deltaCChi n (katoTowRes n σ) = katoKOGroupRed (Nat.le_succ n) (deltaCChi (n + 1) σ) := by
  rw [katoKO_res_eq_galRes, deltaCChi_galRes]
  rfl

theorem katoKO_res_chi_symm (n : ℕ) (γ : FullGroup (n + 1)) :
    katoTowRes n ((deltaCChi (n + 1)).symm γ) = (deltaCChi n).symm (katoKOGroupRed (Nat.le_succ n) γ) := by
  apply (deltaCChi n).injective
  rw [katoKO_chi_res, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Groups

section Generic

variable {C : Type*} [Category C]

/-- A commutative group acting on `Y` gives, through an additive functor `H` and an isomorphism
`P ≅ H Y`, an action on `P` by additive maps. -/
def katoKOConjHom {Γ : Type*} [Group Γ] (hcomm : ∀ x y : Γ, x * y = y * x)
    (H : C ⥤ AddCommGrpCat.{0}) {Y : C} (a : Γ → (Y ⟶ Y)) (h1 : a 1 = 𝟙 Y)
    (hmul : ∀ x y, a (x * y) = a x ≫ a y) {P : AddCommGrpCat.{0}} (e : P ≅ H.obj Y) :
    Γ →* AddMonoid.End P where
  toFun x := (e.hom ≫ H.map (a x) ≫ e.inv).hom
  map_one' := by
    rw [h1, H.map_id, Category.id_comp, Iso.hom_inv_id]
    rfl
  map_mul' x y := by
    rw [hcomm, hmul, H.map_comp]
    refine DFunLike.ext _ _ fun z => ?_
    change (e.hom ≫ (H.map (a y) ≫ H.map (a x)) ≫ e.inv).hom z =
      (e.hom ≫ H.map (a x) ≫ e.inv).hom ((e.hom ≫ H.map (a y) ≫ e.inv).hom z)
    simp only [Category.assoc, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
    rw [← AddCommGrpCat.comp_apply e.inv e.hom, Iso.inv_hom_id, AddCommGrpCat.id_apply]

theorem katoKOConjHom_apply {Γ : Type*} [Group Γ] (hcomm : ∀ x y : Γ, x * y = y * x)
    (H : C ⥤ AddCommGrpCat.{0}) {Y : C} (a : Γ → (Y ⟶ Y)) (h1 : a 1 = 𝟙 Y)
    (hmul : ∀ x y, a (x * y) = a x ≫ a y) {P : AddCommGrpCat.{0}} (e : P ≅ H.obj Y) (x : Γ)
    (z : P) : katoKOConjHom hcomm H a h1 hmul e x z = (e.hom ≫ H.map (a x) ≫ e.inv).hom z :=
  rfl

/-- A commutative group acting on an object (by a right action written as composition) acts on its
image under an additive functor. -/
def katoKOGroupHom {Γ : Type*} [Group Γ] (hcomm : ∀ x y : Γ, x * y = y * x)
    (H : C ⥤ AddCommGrpCat.{0}) {Y : C} (a : Γ → (Y ⟶ Y)) (h1 : a 1 = 𝟙 Y)
    (hmul : ∀ x y, a (x * y) = a x ≫ a y) : Γ →* AddMonoid.End (H.obj Y) where
  toFun x := (H.map (a x)).hom
  map_one' := by
    rw [h1, H.map_id]
    rfl
  map_mul' x y := by
    rw [hcomm, hmul, H.map_comp]
    rfl

theorem katoKOGroupHom_apply {Γ : Type*} [Group Γ] (hcomm : ∀ x y : Γ, x * y = y * x)
    (H : C ⥤ AddCommGrpCat.{0}) {Y : C} (a : Γ → (Y ⟶ Y)) (h1 : a 1 = 𝟙 Y)
    (hmul : ∀ x y, a (x * y) = a x ≫ a y) (x : Γ) (y : H.obj Y) :
    katoKOGroupHom hcomm H a h1 hmul x y = (H.map (a x)).hom y :=
  rfl

end Generic

/-- Transport of `f^{-1} F` along an equality of étale morphisms. -/
def katoKORestrCongr {X Y : Scheme.{0}} {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g)
    (F : EtaleAb Y) :
    (etaleOrdinaryRestriction f AddCommGrpCat.{0}).obj F ≅
      (etaleOrdinaryRestriction g AddCommGrpCat.{0}).obj F := by
  subst h
  exact Iso.refl _

theorem katoKORestrCongr_naturality {X Y : Scheme.{0}} {f g : X ⟶ Y} [Etale f] [Etale g]
    (h : f = g) {F F' : EtaleAb Y} (a : F ⟶ F') :
    (etaleOrdinaryRestriction f AddCommGrpCat.{0}).map a ≫ (katoKORestrCongr h F').hom =
      (katoKORestrCongr h F).hom ≫ (etaleOrdinaryRestriction g AddCommGrpCat.{0}).map a := by
  subst h
  simp [katoKORestrCongr]

theorem katoKOBPushPullCongr_naturality {X Y : Scheme.{0}} {f g : X ⟶ Y} [Etale f] [Etale g]
    (h : f = g) {F F' : EtaleAb Y} (a : F ⟶ F') :
    (etaleDirectImage f AddCommGrpCat.{0}).map ((etaleOrdinaryRestriction f AddCommGrpCat.{0}).map a) ≫
        (katoKOBPushPullCongr h F').hom =
      (katoKOBPushPullCongr h F).hom ≫
        (etaleDirectImage g AddCommGrpCat.{0}).map ((etaleOrdinaryRestriction g AddCommGrpCat.{0}).map a) := by
  subst h
  simp [katoKOBPushPullCongr]

/-- **The Shapiro isomorphisms commute with transport** along equalities of the maps. -/
theorem katoKOShY_congr {U' U Y' Y : Scheme.{0}} (j : U ⟶ Y) (j' : U' ⟶ Y') {p p' : U' ⟶ U}
    {pY pY' : Y' ⟶ Y} [Etale p] [Etale p'] (hp : p = p') (hpY : pY = pY')
    (hsq : j' ≫ pY = p ≫ j) (hsq' : j' ≫ pY' = p' ≫ j)
    (hE : (etaleDirectImage pY AddCommGrpCat.{0}).PreservesEpimorphisms)
    (hE' : (etaleDirectImage pY' AddCommGrpCat.{0}).PreservesEpimorphisms) (F : EtaleAb U) :
    (etaleGamma Y').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y' ((etaleDirectImage j' AddCommGrpCat.{0}).map
          (katoKORestrCongr hp F).hom))) ≫
      (etaleR1ShapiroY j j' p' pY' hsq' hE' ((etaleOrdinaryRestriction p' AddCommGrpCat.{0}).obj F)).hom =
    (etaleR1ShapiroY j j' p pY hsq hE ((etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj F)).hom ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{0}).map
          (katoKOBPushPullCongr hp F).hom))) := by
  subst hp
  subst hpY
  simp only [katoKORestrCongr, katoKOBPushPullCongr, Iso.refl_hom, CategoryTheory.Functor.map_id,
    etaleSheafInDegreeZeroMap_id, Category.id_comp, Category.comp_id]

/-- `H^q(Y, j_*(-))` on morphisms, unfolded. -/
theorem katoKOHqY_map (K : Type) [Field K] (M q : ℕ)
    {F F' : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : NumberField.RingOfIntegers K) *
      (M : NumberField.RingOfIntegers K)))))} (a : F ⟶ F') :
    (katoK16HqY K M q).map a = (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
      (DerivedCategory.Plus.ι.map ((etaleGamma _).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{0}).map a))))) :=
  rfl

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `L1`'s sheaf functor on `U = Spec ℤ[1/(2M)]`. -/
abbrev katoKOSheaf : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) ⥤ EtaleAb (katoTowU M) :=
  galoisSheaf (katoGTEtaQ M) katoGTOmega

/-- `galoisSheaf` is additive (local instance). -/
local instance katoKOSheaf_additive : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoKOHqY_additive : (katoK16HqY ℚ M q).Additive := katoK16HqY_additive ℚ M q

section Levels

variable (n : ℕ)

/-- **Kato's level** `H^q(Y_n, j_{n*} π_n^{-1} F)`, `Y_n = Spec 𝓞_{K_n}[1/2]`, for `F` on
`U`. -/
abbrev katoKOKatoObj (F : EtaleAb (katoTowU M)) : AddCommGrpCat.{0} :=
  (katoK16HqY (Kn n) M q).obj ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)

/-- Kato's level on morphisms. -/
abbrev katoKOKatoMap {F F' : EtaleAb (katoTowU M)} (a : F ⟶ F') :
    katoKOKatoObj M q n F ⟶ katoKOKatoObj M q n F' :=
  (katoK16HqY (Kn n) M q).map ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map a)

/-- The Shapiro isomorphism on `Y`: `RΓ(Y_n, j_{n*} G) ≅ RΓ(Y, j_* π_{n*} G)`. -/
abbrev katoKOShY (G : EtaleAb (katoTowUn n M)) :=
  etaleR1ShapiroY (katoFullOpen ℚ M) (katoFullOpen (Kn n) M) (katoTowPiU n M) (katoTowPi n)
    (katoCyc_hsq n M) (katoTowPi_exact n) G

/-- **Shapiro on cohomology**: `H^q(Y_n, j_{n*} π_n^{-1} F) ≅ H^q(Y, j_* π_{n*} π_n^{-1} F)`. -/
def katoKOPhi (F : EtaleAb (katoTowU M)) :
    katoKOKatoObj M q n F ≅
      (katoK16HqY ℚ M q).obj ((etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).mapIso
    (DerivedCategory.Plus.ι.mapIso
      (katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)))

/-- Shapiro is natural in the coefficient sheaf. -/
theorem katoKOPhi_naturality {F F' : EtaleAb (katoTowU M)} (a : F ⟶ F') :
    katoKOKatoMap M q n a ≫ (katoKOPhi M q n F').hom =
      (katoKOPhi M q n F).hom ≫ (katoK16HqY ℚ M q).map
        ((etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map
          ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map a)) := by
  have h := etaleShT_shapiroY_naturality (katoFullOpen ℚ M) (katoFullOpen (Kn n) M)
    (katoTowPiU n M) (katoTowPi n) (katoCyc_hsq n M) (katoTowPi_exact n)
    ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map a)
  have h' := congrArg (fun t => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
    (DerivedCategory.Plus.ι.map t)) h
  simp only [Functor.map_comp] at h'
  exact h'

/-- Corestriction along the layer in derived form: `etaleC2CorY` with the canonical trace of
`ρ_n`, `RΓ(Y_{n+1}, j_* ρ_n^{-1} π_n^{-1} F) → RΓ(Y_n, j_* π_n^{-1} F)`. -/
def katoKOCorDer (F : EtaleAb (katoTowU M)) :
    (etaleGamma (katoTowYn (n + 1))).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero (katoTowYn (n + 1))
          ((etaleDirectImage (katoFullOpen (Kn (n + 1)) M) AddCommGrpCat.{0}).obj
            ((etaleOrdinaryRestriction (katoTowRelFull n M) AddCommGrpCat.{0}).obj
              ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F))))) ⟶
      (etaleGamma (katoTowYn n)).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero (katoTowYn n)
          ((etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0}).obj
            ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)))) :=
  etaleC2CorY (katoFullOpen (Kn n) M) (katoFullOpen (Kn (n + 1)) M) (katoTowRelFull n M)
    (katoTowRel n) (katoTowRel_fullOpen n M) (katoTowRel_exact n)
    ((etaleR1Trace (katoTowRelFull n M) (katoTowRelFull_shriekToStar_isIso n M)).app
      ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F))

/-- `katoKOCorDer` on `H^q`. -/
def katoKOCorH (F : EtaleAb (katoTowU M)) :
    (katoK16HqY (Kn (n + 1)) M q).obj
        ((etaleOrdinaryRestriction (katoTowRelFull n M) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)) ⟶
      katoKOKatoObj M q n F :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
    (DerivedCategory.Plus.ι.map (katoKOCorDer M n F))

/-- `π_{n+1}^{-1} F ≅ (ρ_n ≫ π_n)^{-1} F ≅ ρ_n^{-1} π_n^{-1} F`. -/
def katoKOCorPre (F : EtaleAb (katoTowU M)) :
    (etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).obj F ⟶
      (etaleOrdinaryRestriction (katoTowRelFull n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F) :=
  (katoKORestrCongr (katoTowRelFull_comp n M).symm F).hom ≫
    (etaleTrRestrictionCompIso (katoTowRelFull n M) (katoTowPiU n M) F).inv

/-- **Kato's corestriction** `H^q(Y_{n+1}, j_* π_{n+1}^{-1} F) → H^q(Y_n, j_* π_n^{-1} F)`:
write `π_{n+1} = ρ_n ≫ π_n`, then apply `etaleC2CorY` with the canonical trace of `ρ_n`
(`etaleR1Trace`), as in `katoTow_inverseSystemY`. -/
def katoKOCor (F : EtaleAb (katoTowU M)) :
    katoKOKatoObj M q (n + 1) F ⟶ katoKOKatoObj M q n F :=
  (katoK16HqY (Kn (n + 1)) M q).map (katoKOCorPre M n F) ≫ katoKOCorH M q n F

/-- **Kato's transition maps in Shapiro form**: corestriction is `H^q(Y, j_* -)` of
`π_{n*}` of the trace of the layer. -/
theorem katoKOCor_phi (F : EtaleAb (katoTowU M)) :
    katoKOCor M q n F ≫ (katoKOPhi M q n F).hom =
      (katoKOPhi M q (n + 1) F).hom ≫ (katoK16HqY ℚ M q).map
        ((katoKOBPushPullCongr (katoTowRelFull_comp n M).symm F).hom ≫ katoKOBCorSheaf n M F) := by
  have hI := katoTow_inverseSystemY n M F
  rw [Iso.inv_comp_eq] at hI
  have hC := katoKOShY_congr (katoFullOpen ℚ M) (katoFullOpen (Kn (n + 1)) M)
    (katoTowRelFull_comp n M).symm (katoTowRel_comp n).symm (katoCyc_hsq (n + 1) M)
    (etaleShTY_sq_comp _ _ _ _ _ _ _ (katoTowRel_fullOpen n M) (katoCyc_hsq n M))
    (katoTowPi_exact (n + 1))
    (etaleShT_preservesEpi_comp _ _ (katoTowRel_exact n) (katoTowPi_exact n)) F
  have key : (etaleGamma (katoTowYn (n + 1))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap (katoTowYn (n + 1))
          ((etaleDirectImage (katoFullOpen (Kn (n + 1)) M) AddCommGrpCat.{0}).map
            (katoKOCorPre M n F)))) ≫ katoKOCorDer M n F ≫
        (katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)).hom =
      (katoKOShY M (n + 1)
          ((etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).obj F)).hom ≫
        (etaleGamma katoTowY).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap katoTowY
            ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
              ((katoKOBPushPullCongr (katoTowRelFull_comp n M).symm F).hom ≫
                katoKOBCorSheaf n M F)))) := by
    dsimp only [katoKOCorPre, katoKOCorDer, katoKOBCorSheaf]
    simp only [Functor.map_comp, etaleSheafInDegreeZeroMap_comp, Category.assoc]
    rw [hI, reassoc_of% hC]
    simp only [Functor.map_comp, etaleSheafInDegreeZeroMap_comp]
  have h' := congrArg (fun t => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
    (DerivedCategory.Plus.ι.map t)) key
  rw [katoKOCor, Category.assoc, katoKOHqY_map, katoKOHqY_map]
  dsimp only [katoKOPhi, katoKOCorH, Functor.mapIso_hom]
  simp only [Functor.map_comp] at h' ⊢
  exact h'

end Levels

section Renorm

/-- **Re-normalising elements** `c_n ∈ G_n` with `res c_{n+1} = τ_n c_n`, where `τ_n` is the twist
between the embeddings `K_n → Ω` and `K_{n+1} → Ω` (`katoKOLATwist`). The embeddings are
compatible (`katoCREmb_compat`), so every twist is trivial and `c_n = 1`. -/
def katoKOC (n : ℕ) : katoTowG n := 1

theorem katoKOC_res (n : ℕ) : katoTowRes n (katoKOC (n + 1)) = katoKOLATwist n * katoKOC n := by
  rw [katoKOLATwist_eq_one n (katoCREmb_compat n), katoKOC, katoKOC, map_one, one_mul]

/-- Translation by `γ ∈ G_n` as an automorphism of `M ↦ M ⊗ ℤ[G_n]`. -/
def katoKOTranslateIso (n : ℕ) (γ : katoTowG n) :
    galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) where
  hom := galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ
  inv := galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ⁻¹
  hom_inv_id := by
    rw [← galCoindTensorTranslate_mul, mul_inv_cancel, galCoindTensorTranslate_one]
  inv_hom_id := by
    rw [← galCoindTensorTranslate_mul, inv_mul_cancel, galCoindTensorTranslate_one]

theorem katoKO_translate_comm (n : ℕ) (γ δ : katoTowG n)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N =
      (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← galCoindTensorTranslate_mul,
    ← galCoindTensorTranslate_mul, katoKOB_galois_comm]

/-- **The re-normalised induced-sheaf isomorphism**
`π_{n*} π_n^{-1} (galoisSheaf M) ≅ galoisSheaf (M ⊗ ℤ[G_n])`: `katoGBInducedIsoTower` followed by
the translation by `c_n`. With it, corestriction is exactly the coefficient projection
(`katoKOInd_cor`). -/
def katoKOInd (n : ℕ) :
    katoKOSheaf M ⋙ etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙ katoKOSheaf M :=
  katoGBInducedIsoTower n M ≪≫ Functor.isoWhiskerRight (katoKOTranslateIso n (katoKOC n)) _

theorem katoKOInd_hom_app (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKOInd M n).hom.app N = (katoGBInducedIsoTower n M).hom.app N ≫
      (katoKOSheaf M).map ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n)
        (katoKOC n)).app N) :=
  rfl

/-- **Corestriction is the coefficient projection** for the re-normalised isomorphisms. -/
theorem katoKOInd_cor (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    ((katoKOBPushPullCongr (katoTowRelFull_comp n M).symm ((katoKOSheaf M).obj N)).hom ≫
        katoKOBCorSheaf n M ((katoKOSheaf M).obj N)) ≫ (katoKOInd M n).hom.app N =
      (katoKOInd M (n + 1)).hom.app N ≫ (katoKOSheaf M).map ((katoKOBProj n).app N) := by
  have h := katoKOLA_cor_proj_tw n M N
  have e : ((katoKOBProj n).app N ≫
      (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoKOLATwist n)).app N) ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoKOC n)).app N =
      (galCoindTensorTranslate (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1))
        (katoKOC (n + 1))).app N ≫ (katoKOBProj n).app N := by
    rw [katoKOLA_translate_proj, katoKOC_res, galCoindTensorTranslate_mul, NatTrans.comp_app,
      Category.assoc]
  rw [katoKOInd_hom_app, katoKOInd_hom_app]
  simp only [Category.assoc]
  rw [reassoc_of% h, ← Functor.map_comp, ← Functor.map_comp, e]

/-- **The Galois action** for the re-normalised isomorphisms: `etaleGalSheafAct δ` is
`galoisSheaf` of the translation by `δ` (from `katoGBCTower_action`; `G_n` is abelian). -/
theorem katoKOInd_action (n : ℕ) (δ : katoTowG n)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGalSheafAct (katoTowCoverFull n M) δ ((katoKOSheaf M).obj N) ≫ (katoKOInd M n).hom.app N =
      (katoKOInd M n).hom.app N ≫ (katoKOSheaf M).map
        ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N) := by
  rw [katoKOInd_hom_app, ← Category.assoc, katoGBCTower_action, Category.assoc,
    ← Functor.map_comp, katoKO_translate_comm, Functor.map_comp, Category.assoc]

end Renorm

section Psi

variable (n : ℕ)

/-- **The level isomorphism** `H^q(Y_n, j_{n*} π_n^{-1} F̃) ≅ H^q(Y, j_* galoisSheaf (N ⊗ ℤ[G_n]))`
for `F̃ = galoisSheaf N`: Shapiro on `Y`, then the re-normalised induced-sheaf isomorphism. -/
def katoKOPsiIso (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoKOKatoObj M q n ((katoKOSheaf M).obj N) ≅
      (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) :=
  katoKOPhi M q n ((katoKOSheaf M).obj N) ≪≫ (katoK16HqY ℚ M q).mapIso ((katoKOInd M n).app N)

/-- **Corestriction ↔ coefficient projection** on cohomology. -/
theorem katoKOPsiIso_cor (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoKOCor M q n ((katoKOSheaf M).obj N) ≫ (katoKOPsiIso M q n N).hom =
      (katoKOPsiIso M q (n + 1) N).hom ≫
        (katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app N)) := by
  dsimp only [katoKOPsiIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, katoKOCor_phi, Category.assoc, ← Functor.map_comp, katoKOInd_cor,
    Functor.map_comp, Category.assoc]

/-- **Coefficient maps ↔ coefficient maps** on cohomology. -/
theorem katoKOPsiIso_naturality {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a : N ⟶ N') :
    katoKOKatoMap M q n ((katoKOSheaf M).map a) ≫ (katoKOPsiIso M q n N').hom =
      (katoKOPsiIso M q n N).hom ≫ (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map a)) := by
  dsimp only [katoKOPsiIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  have h := (katoKOInd M n).hom.naturality a
  dsimp only [Functor.comp_map] at h
  rw [← Category.assoc, katoKOPhi_naturality, Category.assoc, ← Functor.map_comp, h,
    Functor.map_comp, Category.assoc]

/-- **The Galois action on Kato's level**: for `γ ∈ G_n`, `H^q` of the action of `γ` on
`π_{n*} π_n^{-1} F` (restriction along `1 ×_U act γ`), transported by Shapiro on `Y`. -/
def katoKOActK (γ : katoTowG n) (F : EtaleAb (katoTowU M)) :
    katoKOKatoObj M q n F ⟶ katoKOKatoObj M q n F :=
  (katoKOPhi M q n F).hom ≫ (katoK16HqY ℚ M q).map (etaleGalSheafAct (katoTowCoverFull n M) γ F) ≫
    (katoKOPhi M q n F).inv

/-- **Galois action ↔ translation** on cohomology. -/
theorem katoKOPsiIso_action (γ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoKOActK M q n γ ((katoKOSheaf M).obj N) ≫ (katoKOPsiIso M q n N).hom =
      (katoKOPsiIso M q n N).hom ≫ (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N)) := by
  dsimp only [katoKOActK, katoKOPsiIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, katoKOInd_action]

end Psi

section Objects

variable (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (t : ∀ m, A (m + 1) ⟶ A m)

/-- Kato's level `(n, m)`: `H^q(Y_n, j_{n*} π_n^{-1} F̃_m)`, `F̃_m = galoisSheaf A_m`. -/
abbrev katoKOLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  katoKOKatoObj M q n ((katoKOSheaf M).obj (A m))

/-- Kato's transition in the tower direction: corestriction `katoKOCor`. -/
def katoKOTn (n m : ℕ) : katoKOLevel M q A (n + 1) m →+ katoKOLevel M q A n m :=
  (katoKOCor M q n ((katoKOSheaf M).obj (A m))).hom

/-- Kato's transition in the coefficient direction, induced by `A_{m+1} → A_m`. -/
def katoKOTm (n m : ℕ) : katoKOLevel M q A n (m + 1) →+ katoKOLevel M q A n m :=
  (katoKOKatoMap M q n ((katoKOSheaf M).map (t m))).hom

/-- **(K1) Kato's global object**
`lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} F̃_m)`, along corestrictions (in `n`) and coefficient maps
(in `m`), as the group of compatible families. -/
abbrev katoKOH : AddSubgroup (∀ n m, katoKOLevel M q A n m) :=
  katoKODbl (katoKOTn M q A) (katoKOTm M q A t)

/-- Our level `(n, m)`: `H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[G_n]))`. -/
abbrev katoKOOursLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj
    ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m)))

/-- Our transition in the tower direction: the coefficient projection `ℤ[G_{n+1}] → ℤ[G_n]`. -/
def katoKOOursTn (n m : ℕ) : katoKOOursLevel M q A (n + 1) m →+ katoKOOursLevel M q A n m :=
  ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app (A m)))).hom

/-- Our transition in the coefficient direction. -/
def katoKOOursTm (n m : ℕ) : katoKOOursLevel M q A n (m + 1) →+ katoKOOursLevel M q A n m :=
  ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
    ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (t m)))).hom

/-- **Our coefficient form** `lim_n lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[G_n]))`. -/
abbrev katoKOOurs : AddSubgroup (∀ n m, katoKOOursLevel M q A n m) :=
  katoKODbl (katoKOOursTn M q A) (katoKOOursTm M q A t)

/-- The level isomorphisms (`katoKOPsiIso`). -/
def katoKOE (n m : ℕ) : katoKOLevel M q A n m ≃+ katoKOOursLevel M q A n m :=
  (katoKOPsiIso M q n (A m)).addCommGroupIsoToAddEquiv

theorem katoKOE_apply (n m : ℕ) (x : katoKOLevel M q A n m) :
    katoKOE M q A n m x = (katoKOPsiIso M q n (A m)).hom x :=
  rfl

/-- `FullGroup n` is commutative. -/
theorem katoKOFull_comm (n : ℕ) (x y : FullGroup n) : x * y = y * x := mul_comm x y

/-- **`G_n` acts on our level by translation** on the group-ring factor (`G_n ≅ (ℤ/2^{n+2})^×`
through the cyclotomic character `deltaCChi`). -/
def katoKOOursG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoKOOursLevel M q A n m) :=
  katoKOGroupHom (katoKOFull_comm n) (katoK16HqY ℚ M q)
    (fun γ => (katoKOSheaf M).map ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n)
      ((deltaCChi n).symm γ)).app (A m)))
    (by rw [map_one, galCoindTensorTranslate_one, NatTrans.id_app, CategoryTheory.Functor.map_id])
    (fun x y => by rw [map_mul, galCoindTensorTranslate_mul, NatTrans.comp_app, Functor.map_comp])

/-- **`G_n` acts on Kato's level by the Galois action** `katoKOActK`. -/
def katoKOKatoG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoKOLevel M q A n m) :=
  katoKOConjHom (katoKOFull_comm n) (katoK16HqY ℚ M q)
    (fun γ => etaleGalSheafAct (katoTowCoverFull n M) ((deltaCChi n).symm γ) ((katoKOSheaf M).obj (A m)))
    (by rw [map_one, etaleGalSheafAct_one])
    (fun x y => by rw [map_mul, etaleGalSheafAct_mul])
    (katoKOPhi M q n ((katoKOSheaf M).obj (A m)))

theorem katoKOKatoG_apply (n m : ℕ) (γ : FullGroup n) (x : katoKOLevel M q A n m) :
    katoKOKatoG M q A n m γ x =
      (katoKOActK M q n ((deltaCChi n).symm γ) ((katoKOSheaf M).obj (A m))).hom x :=
  rfl

variable {A} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

include hA in
/-- Our levels are killed by `2^m`. -/
theorem katoKOOurs_torsion (n m : ℕ) (y : katoKOOursLevel M q A n m) : (2 ^ m : ℕ) • y = 0 := by
  have h0 : (2 ^ m : ℕ) • 𝟙 ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m)) = 0 := by
    ext f
    funext x
    change ((2 ^ m : ℕ) • f) x = 0
    exact hA m (f x)
  have h1 : (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      ((2 ^ m : ℕ) • 𝟙 ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m)))) = 0 := by
    rw [h0, Functor.map_zero, Functor.map_zero]
  rw [Functor.map_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h1
  have h2 := congrArg (fun f => f.hom y) h1
  simpa using h2

include hA in
/-- Kato's levels are killed by `2^m`. -/
theorem katoKOLevel_torsion (n m : ℕ) (x : katoKOLevel M q A n m) : (2 ^ m : ℕ) • x = 0 :=
  (katoKOE M q A n m).injective (by
    rw [map_nsmul, map_zero, katoKOOurs_torsion M q hA])

/-- **The `Λ`-action on our levels** (`Λ = lim_k ℤ/2^k[G_k]`, through `ℤ/2^m[G_n]`). -/
def katoKOOursPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoKOOursLevel M q A n m) :=
  katoKOPsi (katoKOOurs_torsion M q hA) (katoKOOursG M q A)

/-- **The `Λ`-action on Kato's levels**, through the Galois action. -/
def katoKOKatoPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoKOLevel M q A n m) :=
  katoKOPsi (katoKOLevel_torsion M q hA) (katoKOKatoG M q A)

/-- Translations commute with the coefficient projection and the coefficient maps. -/
theorem katoKOOurs_compat :
    KatoKOCompat (katoKOOursTn M q A) (katoKOOursTm M q A t) (katoKOOursPsi M q hA) := by
  refine katoKOPsi_compat _ _ _ _ (fun n m γ x => ?_) (fun n m γ x => ?_)
  · change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app (A m)))).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoGBQ (n + 1))
          (katoGBQ_continuous (n + 1)) ((deltaCChi (n + 1)).symm γ)).app (A m)))).hom x) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoGBQ n)
          (katoGBQ_continuous n) ((deltaCChi n).symm (katoKOGroupRed (Nat.le_succ n) γ))).app
            (A m)))).hom (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
              ((katoKOBProj n).app (A m)))).hom x)
    rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, katoKOLA_translate_proj,
      katoKO_res_chi_symm]
  · change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (t m)))).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoGBQ n)
          (katoGBQ_continuous n) ((deltaCChi n).symm γ)).app (A (m + 1))))).hom x) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoGBQ n)
          (katoGBQ_continuous n) ((deltaCChi n).symm γ)).app (A m)))).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (t m)))).hom x)
    rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) ((deltaCChi n).symm γ)).naturality]

/-- The level isomorphisms intertwine both transitions and the `Λ`-actions. -/
theorem katoKOE_isHom :
    KatoKOIsHom (tn := katoKOTn M q A) (tm := katoKOTm M q A t) (ψ := katoKOKatoPsi M q hA)
      (tn' := katoKOOursTn M q A) (tm' := katoKOOursTm M q A t) (ψ' := katoKOOursPsi M q hA)
      fun n m => (katoKOE M q A n m).toAddMonoidHom where
  fst n m x := by
    have h := congrArg (fun f => f.hom x) (katoKOPsiIso_cor M q n (A m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h.symm
  snd n m x := by
    have h := congrArg (fun f => f.hom x) (katoKOPsiIso_naturality M q n (t m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h.symm
  act n m l x := by
    refine katoKOLevelAct_compat m (katoKOLevel_torsion M q hA n m) (katoKOOurs_torsion M q hA n m)
      (katoKOKatoG M q A n m) (katoKOOursG M q A n m) (katoKOE M q A n m).toAddMonoidHom
      (MonoidHom.id _) dvd_rfl (RingHom.id _) (fun γ r => ?_) (fun γ y => ?_) _ x
    · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
      congr 1
      exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
        (Subsingleton.elim (RingHom.id _) _)
    · have h := congrArg (fun f => f.hom y)
        (katoKOPsiIso_action M q n ((deltaCChi n).symm γ) (A m))
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
      exact h

/-- Compatibility of the Galois actions with corestriction and coefficient maps. -/
theorem katoKOKato_compat :
    KatoKOCompat (katoKOTn M q A) (katoKOTm M q A t) (katoKOKatoPsi M q hA) :=
  katoKOCompat_of_equiv _ _ _ (katoKOE M q A) (katoKOE_isHom M q t hA) (katoKOOurs_compat M q t hA)

/-- **(K2) Kato's global object as a `Λ`-module**, `Λ = lim_k ℤ/2^k[(ℤ/2^{k+2})^×]`
(`fullIwasawaRing`), acting on each level through `ℤ/2^m[G_n]` by the Galois action. -/
def katoKOHMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoKOKato_compat M q t hA)

/-- Our coefficient form as a `Λ`-module (translations on the group-ring factor). -/
def katoKOOursMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoKOOurs_compat M q t hA)

/-- **(K2) The `KatoLam`-module structure** on Kato's global object, through
`katoFullEquiv : KatoLam ≃+* fullIwasawaRing`. -/
abbrev katoKOHModuleLam : Module KatoLam (katoKOHMod M q t hA) :=
  Module.compHom (katoKOHMod M q t hA) katoFullEquiv.toRingHom

/-- **(K3) Identification with our coefficient form**, as `Λ`-modules:
`lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} F̃_m) ≅ lim_n lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[G_n]))`,
with corestriction ↔ coefficient projection, Galois action ↔ translation. -/
def katoKOHIso : katoKOHMod M q t hA ≅ katoKOOursMod M q t hA :=
  katoKODblIso _ _ (katoKOE M q A) (katoKOE_isHom M q t hA)

theorem katoKOHIso_hom_apply (x : katoKOHMod M q t hA) (n m : ℕ) :
    ((katoKOHIso M q t hA).hom.hom x : katoKOOurs M q A t).1 n m =
      (katoKOPsiIso M q n (A m)).hom ((x : katoKOH M q A t).1 n m) :=
  rfl

end Objects

end ZInQ.Manuscript.RC.KatoSupport

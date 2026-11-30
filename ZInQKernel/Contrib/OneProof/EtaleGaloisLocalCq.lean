import ZInQKernel.Contrib.OneProof.EtaleGaloisLocalRestriction
import ZInQKernel.Contrib.OneProof.EtaleGaloisCanonicalMap

/-! # The local comparison at `2` and the local square of the canonical map

Notation: `U = Spec ℤ[1/(2M)]`, `g_U = η ∘ ε : Spec ℚ₂ ⟶ U` (`katoRUg`), `Ω₂ = katoLCOmega2`,
`G₂ = Gal(Ω₂/ℚ₂)`, `ι : G₂ → Gal(ℚ̄/ℚ)` (`katoLCIota`), `E₂ = etaleSheafEquiv ℚ₂ Ω₂`, `F_N` the sheaf
of a discrete `G_S`-module `N` (`k16SModuleSheaf`).

* `katoRUExt M q F` (`R_U^Ext`): `Sheaf.H F q → Sheaf.H (g_U^* F) q`, the Ext map of the exact inverse
  image `g_U^*` followed by `ℤ ≅ g_U^* ℤ`; natural in `F` (`katoRUExt_natural`).
* `etaleGaloisLocRes M`: restriction of discrete `G_S`-modules along `resKS ∘ ι` (an inflation), and
  `etaleGaloisResDec M N q`: the induced map `H^q(G_S, N) → H^q(G₂, Res N)`.
* `etaleGaloisLocTheta M` (`θ` in Galois form): `E₂(g_U^* F_N) ≅ Res N`, natural in `N`, from
  `g_U^* = ε^* η^*`, the generic counit `η^* η_* ≅ 𝟭` at `U` and `katoGPFieldIso`.
* `etaleGaloisLocCq M N q : H^q(G₂, Res N) → H^q(Spec ℚ₂, g_U^* F_N)`: through `E₂`
  (`etaleCohomologyEquiv`), `θ` and the degree-zero twist `etaleGaloisLocTwist M : ℤ ⟶ ℤ`, an
  isomorphism (`etaleGaloisLocTwist_isIso`); natural in `N` (`etaleGaloisLocCq_natural`), bijective
  for every `N` (`etaleGaloisLocCq_bijective'`, `etaleGaloisLocCqEquiv`).
* **`etaleGaloisCq_loc`**: `R_U^Ext(c_q(e)) = etaleGaloisLocCq(res e)`.
* `EtaleGaloisRUCompat M q F`: the derived-sections restriction `katoRUSheafH` equals `katoRUExt`
  (derivable, not yet proved; proof plan in its docstring).

The twist `ℤ ⟶ ℤ` is the composite of the canonical degree-zero maps (unit of `E₂`, `ℤ ≅ g_U^* ℤ`,
`g_U^*` of the canonical map `ℤ_U ⟶ F_ℤ`, `θ`, `Res ℤ = ℤ`); it is used so that the square holds
exactly, and it is shown to be an isomorphism; its identification with the identity is not used.
That identification is proved separately (`etaleGaloisLocTwist_eq_id` in `EtaleGaloisLocTwist`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Abelian NumberField

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleGenericStalk

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ

variable (M : ℕ) [NeZero M]

/-- `resKS ∘ ι : Gal(Ω₂/ℚ₂) → G_S`. -/
abbrev etaleGaloisLocPi : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* GS (k16S M) :=
  (resKS (k16S M)).comp katoLCIota

omit [NeZero M] in
theorem etaleGaloisLocPi_continuous : Continuous (etaleGaloisLocPi M) :=
  (continuous_resKS (k16S M)).comp katoLCIota_continuous

/-- Restriction of discrete `G_S`-modules to the decomposition group at `2`. -/
abbrev etaleGaloisLocRes :
    DiscreteModCat (GS (k16S M)) ⥤ DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  inflation (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)

/-- **Restriction** `H^q(G_S, N) → H^q(Gal(Ω₂/ℚ₂), N)` along `resKS ∘ ι`. -/
abbrev etaleGaloisResDec (N : DiscreteModCat (GS (k16S M))) (q : ℕ) :
    Ext (trivialZS (GS (k16S M))) N q →+
      Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ((etaleGaloisLocRes M).obj N) q :=
  inflationExt (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M) N q

/-- The generic counit at `U`: `η_* ⋙ η^* ≅ 𝟭`. -/
def etaleGaloisLocCounit :
    etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0} ⋙ etaleInverseImage (katoGTEtaQ M) ≅
      𝟭 (Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) :=
  letI := katoGTAlgebra ℚ M
  haveI := katoGT_isFractionRing ℚ M
  etaleGenericCounitIso (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ

/-- `galoisSheaf ⋙ g_U^* ⋙ E₂ ≅ Res_ι`. -/
def etaleGaloisLocPsi :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙ etaleInverseImage (katoRUg M) ⋙
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor ≅
      galCoindRes katoLCIota katoLCIota_continuous :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (etaleSheafEquiv ℚ katoGTOmega).inverse
      (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
          (etaleInverseImageComp katoGPEps (katoGTEtaQ M)).symm _ ≪≫ Functor.associator _ _ _) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (etaleGaloisLocCounit M) _ ≪≫ Functor.leftUnitor _) ≪≫
    katoGPFieldIso

/-- `Res_ι ∘ inflation = inflation along resKS ∘ ι`. -/
def etaleGaloisLocInflIso :
    k16Infl M ⋙ galCoindRes katoLCIota katoLCIota_continuous ≅ etaleGaloisLocRes M :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **θ in Galois form**: `E₂(g_U^* F_N) ≅ Res N`, natural in `N`. -/
def etaleGaloisLocTheta :
    k16SModuleSheaf M ⋙ etaleInverseImage (katoRUg M) ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor ≅
      etaleGaloisLocRes M :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (k16Infl M) (etaleGaloisLocPsi M) ≪≫
    etaleGaloisLocInflIso M

section Restriction

/-- **`R_U^Ext`**: restriction `H^q(U, F) → H^q(Spec ℚ₂, g_U^* F)` on `Sheaf.H`, as the Ext map of the
exact inverse image `g_U^*` followed by `ℤ_{Spec ℚ₂} ≅ g_U^* ℤ_U`. -/
def katoRUExt (q : ℕ) (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}) :
    Sheaf.H F q →+ Sheaf.H ((etaleInverseImage (katoRUg M)).obj F) q where
  toFun x := (Ext.mk₀ (inverseImageConstIso (katoRUg M)).inv).comp
    (x.mapExactFunctor (etaleInverseImage (katoRUg M))) (zero_add q)
  map_zero' := by simp
  map_add' a b := by simp [Ext.mapExactFunctor_add]

theorem katoRUExt_apply (q : ℕ) (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0})
    (x : Sheaf.H F q) :
    katoRUExt M q F x = (Ext.mk₀ (inverseImageConstIso (katoRUg M)).inv).comp
      (x.mapExactFunctor (etaleInverseImage (katoRUg M))) (zero_add q) :=
  rfl

/-- Naturality of `R_U^Ext` in the sheaf. -/
theorem katoRUExt_natural (q : ℕ) {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}}
    (a : F ⟶ F') (x : Sheaf.H F q) :
    katoRUExt M q F' (Sheaf.H.map a q x) =
      Sheaf.H.map ((etaleInverseImage (katoRUg M)).map a) q (katoRUExt M q F x) := by
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply, katoRUExt_apply, katoRUExt_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega)]

end Restriction

section FieldLevel

/-- `E₂` is additive (local instance). -/
theorem etaleGaloisE2_additive : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.Additive :=
  Equivalence.inverse_additive (etaleSheafEquiv ℚ_[2] katoLCOmega2).symm

attribute [local instance] etaleGaloisE2_additive

/-- `ℤ ≅ E₂⁻¹(ℤ)` on `Spec ℚ₂`, as in `etaleCohomologyEquiv`. -/
abbrev etaleGaloisLocI : constZ (Spec (CommRingCat.of ℚ_[2])) ≅ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :=
  (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.app _ ≪≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.mapIso (etaleSheafEquivConstantIso ℚ_[2] katoLCOmega2)

/-- `ℤ ⟶ E₂(ℤ)`: the degree-zero part of `etaleCohomologyEquiv`. -/
abbrev etaleGaloisLocU : trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) ⟶ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.obj (constZ (Spec (CommRingCat.of ℚ_[2]))) :=
  (etaleSheafEquiv ℚ_[2] katoLCOmega2).symm.toAdjunction.unit.app (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map etaleGaloisLocI.inv

theorem etaleCohomologyEquiv_ratTwo_apply (A : Sheaf (Spec (CommRingCat.of ℚ_[2])).smallEtaleTopology AddCommGrpCat.{0}) (q : ℕ)
    (x : Sheaf.H A q) :
    etaleCohomologyEquiv ℚ_[2] katoLCOmega2 A q x =
      (Ext.mk₀ etaleGaloisLocU).comp (x.mapExactFunctor (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor) (zero_add q) := by
  change (Ext.mk₀ _).comp (((Ext.mk₀ etaleGaloisLocI.inv).comp x (zero_add q)).mapExactFunctor _)
    (zero_add q) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]
  rfl

theorem etaleCohomologyEquiv_ratTwo_natural {A A' : Sheaf (Spec (CommRingCat.of ℚ_[2])).smallEtaleTopology AddCommGrpCat.{0}}
    (a : A ⟶ A') (q : ℕ) (x : Sheaf.H A q) :
    etaleCohomologyEquiv ℚ_[2] katoLCOmega2 A' q (Sheaf.H.map a q x) =
      (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 A q x).comp (Ext.mk₀ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map a)) (add_zero q) := by
  rw [etaleCohomologyEquiv_ratTwo_apply, etaleCohomologyEquiv_ratTwo_apply, Sheaf.H.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega)]

end FieldLevel

section LocalCq

/-- The degree-zero map `ℤ ⟶ E₂(g_U^* F_ℤ)` of the local square. -/
abbrev etaleGaloisLocC :
    trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) ⟶ (k16SModuleSheaf M ⋙ etaleInverseImage (katoRUg M) ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor).obj
      (trivialZS (GS (k16S M))) :=
  etaleGaloisLocU ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((inverseImageConstIso (katoRUg M)).inv ≫
    (etaleInverseImage (katoRUg M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))))

/-- **The degree-zero twist** `ℤ ⟶ ℤ` of the local comparison: `ℤ ⟶ E₂(g_U^* F_ℤ) ≅ Res ℤ = ℤ`.
It is an isomorphism (`etaleGaloisLocTwist_isIso`). -/
def etaleGaloisLocTwist : trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) ⟶ trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  etaleGaloisLocC M ≫ (etaleGaloisLocTheta M).hom.app _ ≫
    (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom

/-- **The local comparison** `H^q(Gal(Ω₂/ℚ₂), Res N) → H^q(Spec ℚ₂, g_U^* F_N)`, through the field
equivalence `E₂` (`etaleCohomologyEquiv`), `θ` (`etaleGaloisLocTheta`) and the twist. -/
def etaleGaloisLocCq (N : DiscreteModCat (GS (k16S M))) (q : ℕ) :
    Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ((etaleGaloisLocRes M).obj N) q →+
      Sheaf.H ((etaleInverseImage (katoRUg M)).obj ((k16SModuleSheaf M).obj N)) q where
  toFun y := (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).symm
    ((Ext.mk₀ (etaleGaloisLocTwist M)).comp
      (y.comp (Ext.mk₀ ((etaleGaloisLocTheta M).inv.app N)) (add_zero q)) (zero_add q))
  map_zero' := by simp
  map_add' a b := by simp

theorem etaleCohomologyEquiv_etaleGaloisLocCq (N : DiscreteModCat (GS (k16S M))) (q : ℕ)
    (y : Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ((etaleGaloisLocRes M).obj N) q) :
    etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q (etaleGaloisLocCq M N q y) =
      (Ext.mk₀ (etaleGaloisLocTwist M)).comp
        (y.comp (Ext.mk₀ ((etaleGaloisLocTheta M).inv.app N)) (add_zero q)) (zero_add q) :=
  AddEquiv.apply_symm_apply _ _

/-- Naturality of the local comparison in the module. -/
theorem etaleGaloisLocCq_natural {N N' : DiscreteModCat (GS (k16S M))} (f : N ⟶ N') (q : ℕ)
    (y : Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ((etaleGaloisLocRes M).obj N) q) :
    etaleGaloisLocCq M N' q (y.comp (Ext.mk₀ ((etaleGaloisLocRes M).map f)) (add_zero q)) =
      Sheaf.H.map ((etaleInverseImage (katoRUg M)).map ((k16SModuleSheaf M).map f)) q
        (etaleGaloisLocCq M N q y) := by
  apply (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).injective
  rw [etaleCohomologyEquiv_ratTwo_natural, etaleCohomologyEquiv_etaleGaloisLocCq,
    etaleCohomologyEquiv_etaleGaloisLocCq, Ext.comp_assoc y _ _ (add_zero q) (add_zero 0) (by omega),
    Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega),
    Ext.comp_assoc y _ _ (add_zero q) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀]
  erw [(etaleGaloisLocTheta M).inv.naturality f]
  rfl

end LocalCq

section Square

attribute [local instance] sModuleSheaf_preservesFiniteLimits sModuleSheaf_additive etaleGaloisE2_additive

variable (hE : EtaleGaloisExactE M)

/-- **The local square `etaleGaloisCq_loc`**: restricting the canonical class `c_q(e)` to the
`ℚ₂`-point (`R_U^Ext`) gives the local comparison of the restriction of `e` to the decomposition
group at `2`. -/
theorem etaleGaloisCq_loc (N : DiscreteModCat (GS (k16S M))) (q : ℕ)
    (e : Ext (trivialZS (GS (k16S M))) N q) :
    katoRUExt M q _ (etaleGaloisCq M hE N q e) =
      etaleGaloisLocCq M N q (etaleGaloisResDec M N q e) := by
  have : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  apply (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).injective
  rw [etaleCohomologyEquiv_etaleGaloisLocCq, etaleCohomologyEquiv_ratTwo_apply, katoRUExt_apply]
  have hc : etaleGaloisCq M hE N q e =
      (Ext.mk₀ (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)))).comp (e.mapExactFunctor (k16SModuleSheaf M)) (zero_add q) :=
    etaleCq_apply _ _ _ _ N q e
  have hL : (Ext.mk₀ etaleGaloisLocU).comp
      (((Ext.mk₀ (inverseImageConstIso (katoRUg M)).inv).comp
        ((etaleGaloisCq M hE N q e).mapExactFunctor (etaleInverseImage (katoRUg M))) (zero_add q)).mapExactFunctor
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor) (zero_add q) =
      (Ext.mk₀ (etaleGaloisLocC M)).comp
        (e.mapExactFunctor (k16SModuleSheaf M ⋙ etaleInverseImage (katoRUg M) ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor))
        (zero_add q) := by
    rw [hc, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
      Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, ← Ext.comp_mapExactFunctor,
      ← Ext.comp_mapExactFunctor]
    simp only [etaleGaloisLocC, Functor.map_comp, Category.assoc]
  rw [hL, inflationExt_apply]
  have hN := Ext.mapExactFunctor_comp_mk₀_natTransApp e (etaleGaloisLocTheta M).hom
  have hψ : etaleGaloisLocTwist M ≫
      (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).inv =
        etaleGaloisLocC M ≫ (etaleGaloisLocTheta M).hom.app _ := by
    simp only [etaleGaloisLocTwist, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  symm
  rw [Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega), Ext.mk₀_comp_mk₀_assoc, hψ,
    ← Ext.mk₀_comp_mk₀_assoc, ← Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega), ← hN,
    Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀,
    Iso.hom_inv_id_app, Ext.comp_mk₀_id]

end Square

section Bijective

attribute [local instance] etaleGaloisE2_additive

/-- Ext groups are invariant under an isomorphism in the second variable. -/
def etaleGaloisExtIsoRight {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{0} 𝒜] {X Y Y' : 𝒜}
    (j : Y ≅ Y') (n : ℕ) : Ext X Y n ≃+ Ext X Y' n where
  toFun e := e.comp (Ext.mk₀ j.hom) (add_zero n)
  invFun e := e.comp (Ext.mk₀ j.inv) (add_zero n)
  left_inv e := by
    simp only
    rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀, j.hom_inv_id,
      Ext.comp_mk₀_id]
  right_inv e := by
    simp only
    rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀, j.inv_hom_id,
      Ext.comp_mk₀_id]
  map_add' a b := by simp

/-- The cqUnit is an isomorphism after restriction to the generic point. -/
theorem etaleGaloisLoc_cqUnit_isIso :
    IsIso ((etaleInverseImage (katoRUg M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)))) := by
  have hY : ∀ Y, IsIso ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app Y) := fun Y =>
    (inferInstance : IsIso ((etaleGaloisLocCounit M).hom.app Y))
  have hc : IsIso ((genericAdjunction (katoGTEtaQ M) katoGTOmega).counit.app
      ((k16Infl M).obj (trivialZS (GS (k16S M))))) := by
    rw [genericAdjunction, Adjunction.comp_counit_app, Equivalence.toAdjunction_counit]
    have h₁ : IsIso ((etaleSheafEquiv ℚ katoGTOmega).functor.map
        ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app
          ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((k16Infl M).obj (trivialZS (GS (k16S M))))))) :=
      @Functor.map_isIso _ _ _ _ _ _ _ _ (hY _)
    have : IsIso ((etaleSheafEquiv ℚ katoGTOmega).counit.app ((k16Infl M).obj (trivialZS (GS (k16S M))))) :=
      (inferInstance : IsIso ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app _))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ this
  have h1 : IsIso ((genericStalk (katoGTEtaQ M) katoGTOmega).map (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)))) := by
    have h := genericStalk_map_cqUnit_counit (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
      (continuous_resKS (k16S M))
    have : IsIso ((genericStalk (katoGTEtaQ M) katoGTOmega).map (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))) ≫
        (genericAdjunction (katoGTEtaQ M) katoGTOmega).counit.app
          ((k16Infl M).obj (trivialZS (GS (k16S M))))) := by
      rw [h]; infer_instance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hc this
  have h1' : IsIso ((etaleSheafEquiv ℚ katoGTOmega).functor.map
      ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))))) := h1
  have h2 : IsIso ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)))) :=
    isIso_of_reflects_iso _ (etaleSheafEquiv ℚ katoGTOmega).functor
  have h3 : IsIso ((etaleInverseImage (katoGTEtaQ M) ⋙ etaleInverseImage katoGPEps).map (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)))) := by
    rw [Functor.comp_map]; infer_instance
  exact (NatIso.isIso_map_iff (etaleInverseImageComp katoGPEps (katoGTEtaQ M)) _).mp h3

/-- The degree-zero twist is an isomorphism. -/
theorem etaleGaloisLocTwist_isIso : IsIso (etaleGaloisLocTwist M) := by
  have := etaleGaloisLoc_cqUnit_isIso M
  have hu : IsIso ((etaleSheafEquiv ℚ_[2] katoLCOmega2).symm.toAdjunction.unit.app (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))) := by
    rw [Equivalence.toAdjunction_unit]; infer_instance
  unfold etaleGaloisLocTwist etaleGaloisLocC etaleGaloisLocU
  infer_instance

/-- The local comparison as an isomorphism. -/
def etaleGaloisLocCqEquiv (N : DiscreteModCat (GS (k16S M))) (q : ℕ) :
    Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ((etaleGaloisLocRes M).obj N) q ≃+
      Sheaf.H ((etaleInverseImage (katoRUg M)).obj ((k16SModuleSheaf M).obj N)) q :=
  haveI := etaleGaloisLocTwist_isIso M
  ((etaleGaloisExtIsoRight ((etaleGaloisLocTheta M).app N).symm q).trans
    (extIsoLeft (asIso (etaleGaloisLocTwist M)).symm q)).trans
      (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).symm

theorem etaleGaloisLocCqEquiv_apply (N : DiscreteModCat (GS (k16S M))) (q : ℕ)
    (y : Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ((etaleGaloisLocRes M).obj N) q) :
    etaleGaloisLocCqEquiv M N q y = etaleGaloisLocCq M N q y :=
  rfl

/-- **Bijectivity of the local comparison** (for every `N`, from the field equivalence). -/
theorem etaleGaloisLocCq_bijective' (N : DiscreteModCat (GS (k16S M))) (q : ℕ) :
    Function.Bijective (etaleGaloisLocCq M N q) :=
  (etaleGaloisLocCqEquiv M N q).bijective

/-- Bijectivity of the local comparison for `N` finite of `2`-power order (no condition needed). -/
theorem etaleGaloisLocCq_bijective {N : DiscreteModCat (GS (k16S M))} (_hN : IsFiniteTwoPower N)
    (q : ℕ) : Function.Bijective (etaleGaloisLocCq M N q) :=
  etaleGaloisLocCq_bijective' M N q

end Bijective

/-- **`EtaleGaloisRUCompat` — DERIVABLE, NOT YET PROVED.** The two restrictions to the `ℚ₂`-point on
`Sheaf.H` agree: `katoRUSheafH` (restriction of derived sections along `g_U`, transported along the
link `katoK16HqU_equiv_sheafH`) and `katoRUExt` (the Ext map of the exact inverse image `g_U^*`).
Proof plan: a second naturality of the link `Ext^q(ℤ, F) ≃ H^q(RΓ(F[0]))`, in the scheme rather than
the sheaf. Through its steps on injective resolutions (derived-category morphisms, homotopy classes,
cocycles of the Hom complex, homology of `Γ(L)`, derived-functor unit), pull-back of a resolution
`F[0] → L` along `g_U` gives a resolution `g_U^* F[0] → g_U^* L` (not injective), which is compared
with a chosen injective one by K-injectivity; the derived restriction is pull-back of sections followed
by the unit (`etaleDerivedPullbackSections_fac`), and `Ext.mapExactFunctor` is the derived functor of
`g_U^*` on morphisms of the derived category. The generic first half of the proof plan, naturality of
the Ext–derived-Hom link along an exact functor, is proved as `extAddEquivOfResolution_mapExactFunctor`
(in `HochschildSerreExtExactFunctor`). -/
def EtaleGaloisRUCompat (q : ℕ) (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}) : Prop :=
  katoRUSheafH M q F = katoRUExt M q F

end ZInQ.Contrib.EtaleGaloisComparison

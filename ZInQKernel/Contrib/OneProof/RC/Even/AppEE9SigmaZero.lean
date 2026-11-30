import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFamModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalCmpBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KatoDyNat
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCentralImage
import ZInQKernel.Contrib.OneProof.K16KatoLocTwist

/-!
# ELLIOT E9, H4: the σ₀ consistency of the family class with the control map

At level `k+1` of the six-term tower (`sixCqLim`), the constituent's control comparison `globalCmpAt` (at the root
`ctrlCharEmb P.D P.s` of P's Gauss sum, through C2's étale–Galois comparison) of the σ₀-specialized family class
`famCentralY` is the KC4a-transported family class (`e9FamTransport` of lane (b)'s `katoFamClassDy`, through the
engine `e9Cmp` at lane (e)'s descents and lane (a)'s `e9CoeffMap`) composed with the Galois-side σ₀ coefficient map
`g : towMDisc Dt k ⟶ towerCq (k16S M) E^h (k+1)`, for any `g` satisfying the generator identity `hgen`
(**`e9H4`**, PROVED).

* Kato side, generic: `katoSpLevel_zero_eq`, `katoSpecialize_eq_route` (the specialization through Kato's Shapiro
  route at any level), `katoNARouteOurs_isoOfTower`, `katoSpSheafMap_galCoind` (the augmentation `galCoindSum` is
  natural), `katoSpecialize_isoOfTower_map`.
* Kato side, at the constituent: `famCentralY_eq_dy` (the dyadic twist commutes with the `ε`-specialization: lane
  (b)'s `katoPsiTwH_natural`), the Kato-side coefficient map `e9SigmaFA k` (`ε`-specialization, the augmentation at
  the trivial character of `Gal(K_{k+1}/ℚ)`, Kato's tower isomorphism), `famCentralY_level`, `e9SigmaFA_single`.
* The control map uses the engine's bridge: `eM_spAddCtrlW`.
* The coefficient square: `e9FamCoind_addHom_ext` (additive maps on the coinduced family coefficient are determined
  on `Pi.single g [t ⊗ y]`), `e9SigmaDescHom` (the morphism of descents from lane (e)'s `e9DescFam F hc (k+1) k` to
  the six-term lane's `e9DescTowerCq (k+1)`, from lane (a)'s `e9CoeffMap_shapiro_gamma` and `hgen`).
* `h4_of_descHom` (the engine naturality `e9Cmp_natural` with the six-term lane's `globalCmpAt_level`) and `e9H4`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open CategoryTheory ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois

section Spec

variable (M : ℕ) [NeZero M] {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (t : ∀ m, A (m + 1) ⟶ A m)
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **The specialization can be read at any level `n`** (PROVED). -/
theorem katoSpLevel_zero_eq (y : katoNAHMod M 1 t hA) (n m : ℕ) :
    katoSpLevel M 0 m ((y : katoKOH M 1 A t).1 0 m) = katoSpLevel M n m ((y : katoKOH M 1 A t).1 n m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih, ← katoSpLevel_tn M t hA n m, ((y : katoKOH M 1 A t).2 n m).1]

/-- **The `m`-th component of the specialization through Kato's Shapiro route at level `n`** (PROVED). -/
theorem katoSpecialize_eq_route (y : katoNAHMod M 1 t hA) (n m : ℕ) :
    (katoSpecialize M t hA y).1 m =
      (katoSpSheafMap M n m).hom ((katoNARouteOurs M 1 t hA y : katoKOOurs M 1 A t).1 n m) := by
  rw [katoSpecialize_apply, katoSpLevel_zero_eq M t hA y n m, katoSpLevel_apply]
  rfl

end Spec

section Tower

variable (M : ℕ) [NeZero M] {A A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  {t : ∀ m, A (m + 1) ⟶ A m} {t' : ∀ m, A' (m + 1) ⟶ A' m}
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0) (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)
  (e : ∀ m, A m ≅ A' m) (he : ∀ m, (e (m + 1)).hom ≫ t' m = t m ≫ (e m).hom)

/-- **The route of a tower isomorphism** (PROVED, `katoKOPsiIso_naturality`). -/
theorem katoNARouteOurs_isoOfTower (y : katoNAHMod M 1 t hA) (n m : ℕ) :
    (katoNARouteOurs M 1 t' hA' ((katoNAHModIsoOfTower M 1 hA hA' e he).hom y) : katoKOOurs M 1 A' t').1 n m =
      ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (e m).hom))).hom
        ((katoNARouteOurs M 1 t hA y : katoKOOurs M 1 A t).1 n m) := by
  rw [katoNARouteOurs_apply, katoNARouteOurs_apply, katoNAHModIsoOfTower_lvl]
  have h := congrArg (fun φ => φ.hom ((y : katoKOH M 1 A t).1 n m))
    (katoKOPsiIso_naturality M 1 n (e m).hom)
  exact h

end Tower

section Sum

variable (M : ℕ) [NeZero M] {A A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- **`katoSpSheafMap` after a coefficient map is the restriction of `galCoindSum ≫ f`** (PROVED). -/
theorem katoSpSheafMap_galCoind (n m : ℕ) (f : A m ⟶ A' m) (z : katoKOOursLevel M 1 A n m) :
    (katoSpSheafMap M (A := A') n m).hom
        (((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map f))).hom z) =
      ((katoK16GlobalNatQ ℚ M 1).app ((katoKOSheaf M).obj (A' m))).hom
        (((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
          ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app (A m) ≫ f))).hom z) := by
  have hnat : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map f ≫
      (galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app (A' m) =
      (galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app (A m) ≫ f :=
    (galCoindSum (katoGBQ n) (katoGBQ_continuous n)).naturality f
  change ((katoK16GlobalNatQ ℚ M 1).app ((katoKOSheaf M).obj (A' m))).hom
      (((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app (A' m)))).hom
        (((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map f))).hom z)) = _
  rw [← hnat, Functor.map_comp, Functor.map_comp]
  rfl

end Sum

section Route

variable (M : ℕ) [NeZero M] {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
  {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
  (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ')
  {A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {t' : ∀ m, A' (m + 1) ⟶ A' m}
  (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)
  (e : ∀ m, katoNATA T' ρ' hc' m ≅ A' m) (he : ∀ m, (e (m + 1)).hom ≫ t' m = katoNATτ T' ρ' hc' m ≫ (e m).hom)

/-- **The specialization of `𝐇¹(φ) y`, transported along a tower isomorphism, through KC4a's diagonal route**
(PROVED): its `(k+1)`-st component is the restriction of `H¹(Y, galCoindTensor (katoGBQ (k+1)) (φ_{k+1}) ≫
galCoindSum ≫ e_{k+1})` of the diagonal route of `y` at `k`. -/
theorem katoSpecialize_isoOfTower_map (y : katoNATH M T ρ hc 1) (k : ℕ) :
    (katoSpecialize M t' hA' ((katoNAHModIsoOfTower M 1 (katoNATA_tors T' ρ' hc') hA' e he).hom
        (katoNATHMap M hc hc' hφ 1 y))).1 (k + 1) =
      ((katoK16GlobalNatQ ℚ M 1).app ((katoKOSheaf M).obj (A' (k + 1)))).hom
        (((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
          ((galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map (katoNATAHom hc hc' hφ (k + 1)) ≫
            (galCoindSum (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).app (katoNATA T' ρ' hc' (k + 1)) ≫
              (e (k + 1)).hom))).hom ((katoNATRouteDiag M T ρ hc y).1 k)) := by
  rw [katoSpecialize_eq_route M t' hA' _ (k + 1) (k + 1), katoNARouteOurs_isoOfTower M _ hA' e he,
    katoSpSheafMap_galCoind M (k + 1) (k + 1) (e (k + 1)).hom]
  have hroute : (katoNARouteOurs M 1 (katoNATτ T' ρ' hc') (katoNATA_tors T' ρ' hc')
      (katoNATHMap M hc hc' hφ 1 y) : katoKOOurs M 1 (katoNATA T' ρ' hc') (katoNATτ T' ρ' hc')).1 (k + 1) (k + 1) =
      ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map (katoNATAHom hc hc' hφ (k + 1))))).hom
        ((katoNATRouteDiag M T ρ hc y).1 k) :=
    katoNATRouteOurs_map M hc hc' hφ y (k + 1) (k + 1)
  rw [hroute]
  simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]

end Route

end ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16KatoTwist
  ZInQ.Contrib.KatoGaloisCoinduction
open scoped TensorProduct

attribute [local instance] famS.instAddCommGroup famS.instAction e9FamDecEq
  TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instDistribMulAction
  PosTowerData.instSMulCommClass TwTensor.instDistribMulAction TwTensor.instSMulCommClass

section Gen

variable {M nb : ℕ} {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : Gal(katoGTOmega/ℚ) →* ℤˣ} {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)}
  (F : E9FamLink D E χ₀ ψ)

/-- `w ↦ [w]` into the coinduced family level (a definition, an additive map). -/
def e9FamSMk (k : ℕ) : famTate nb E →+ AppE.famS F k :=
  AddMonoidHom.mk' (fun w => (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) w : AppE.famS F k))
    (fun a b => katoNATMk_add (famTate nb E) (famRep χ₀ ψ) (k + 1) a b)

/-- **Additive maps on the coinduced family coefficient are determined at single points on `[t ⊗ y]`**
(PROVED). -/
theorem e9FamCoind_addHom_ext (k : ℕ) {Q : Type*} [AddCommGroup Q]
    (φ₁ φ₂ : (katoTowG (k + 1) → AppE.famS F k) →+ Q)
    (h : ∀ (g : katoTowG (k + 1)) (t : ellTate E katoGTOmega) (y : famGR nb),
      φ₁ (Pi.single g (e9FamSMk F k (t ⊗ₜ y))) = φ₂ (Pi.single g (e9FamSMk F k (t ⊗ₜ y)))) :
    φ₁ = φ₂ := by
  apply AddMonoidHom.functions_ext
  intro g v
  obtain ⟨w, rfl⟩ := katoNATMk_surjective (famTate nb E) (famRep χ₀ ψ) (k + 1) v
  change φ₁ (Pi.single g (e9FamSMk F k w)) = φ₂ (Pi.single g (e9FamSMk F k w))
  induction w using TensorProduct.inductionOn with
  | tmul t y => exact h g t y
  | add a b ha hb => rw [map_add, Pi.single_add, map_add, map_add, ha, hb]

end Gen


variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- The constituent's character is the dyadic twist of `ctrlχo` (PROVED, `ctrl_hfac'`), on the Tate module. -/
theorem ctrl_twistRep_dy (P : EllKatoCore K fam x invv invR h1 hloc C eM) (σ : Gal(katoGTOmega/ℚ)) :
    katoRTTwistRep (Ecurve ℓ) (ctrlχ P) σ =
      (((katoDyChar (ctrlψ₂ P) σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep (Ecurve ℓ) (ctrlχo P) σ := by
  ext t
  rw [LinearMap.smul_apply, katoRTTwistRep_apply, katoRTTwistRep_apply, ctrlyD.ctrl_hfac' P σ, Units.val_mul,
    Int.cast_mul, smul_smul, mul_comm]

/-- **The σ₀-specialization of the family class through the dyadic-twisted family class** (PROVED): `famCentralY`
(KC3: twist after the `ε`-specialization) is `katoSpecialize` of the `ε`-specialization of `katoFamClassDy`
(twist before), by lane (b)'s `katoPsiTwH_natural`. -/
theorem famCentralY_eq_dy (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχo P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ) :
    famCentralY P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd =
      katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
        (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
        (ModuleCat.Hom.hom (katoTwTowerIso K.Mk (ctrlχ P) (ctrlχ_isOpen P)).hom
          (katoNATHMap K.Mk (famRep_cont _ hχ ψ hψ) (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P))
            (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂ P)) ψ (ctrlχ P) hodd') 1
            (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ))) := by
  have key := katoPsiTwH_natural (ctrlψ₂ P) (katoDyChar (ctrlψ₂ P)) (katoDyChar_spec (ctrlψ₂ P))
    (famRep (E' := Ecurve ℓ) χo ψ) (famRep (E' := Ecurve ℓ) (χo * katoDyChar (ctrlψ₂ P)) ψ)
    (katoRTTwistRep (Ecurve ℓ) (ctrlχo P)) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))
    (famRep_mul_smul χo (katoDyChar (ctrlψ₂ P)) ψ) (ctrl_twistRep_dy P)
    (famRep_cont χo hχo ψ hψ) (famRep_cont _ hχ ψ hψ)
    (katoRTTwistRep_cont (ctrlχo P)
      (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
    (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P))
    (famSpec_equivariant_of_eq ε χo ψ (ctrlχo P) hodd)
    (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂ P)) ψ (ctrlχ P) hodd') K.Mk 1
    (katoFamClass Z D ψo ψG χo hχo ψ hψ hfo hfG)
  exact congrArg (fun z => katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (ModuleCat.Hom.hom (katoTwTowerIso K.Mk (ctrlχ P) (ctrlχ_isOpen P)).hom z)) key.symm

/-- **The Kato-side σ₀ coefficient map at level `k`** (a definition): on the diagonal coefficient
`famDiagA k = galCoindTensor (katoGBQ (k+1)) (famTate/2^{k+1})`, the `ε`-specialization `famSpec ε` (to the
constituent's twisted Tate module), the augmentation `galCoindSum` (the trivial character of `Gal(K_{k+1}/ℚ)`), and
Kato's tower isomorphism `T/2^{k+1}(χ) ≅ E[2^{k+1}](χ)`. -/
def e9SigmaFA (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ) (k : ℕ) :
    famDiagA (E' := Ecurve ℓ) (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ k ⟶
      concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (k + 1) :=
  (galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map
      (katoNATAHom (famRep_cont _ hχ ψ hψ) (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P))
        (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂ P)) ψ (ctrlχ P) hodd') (k + 1)) ≫
    (galCoindSum (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).app
      (katoNATA (ellTate (Ecurve ℓ) katoGTOmega) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))
        (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P)) (k + 1)) ≫
    (katoNATowerIso (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (katoRTLevelEquiv (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoRTLevelEquiv_equivariant (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P)) (k + 1)).hom

/-- **The Kato side of H4** (PROVED): the `(k+1)`-st component of the σ₀-specialized family class is the
restriction of `H¹(Y, e9SigmaFA k)` of KC4a's diagonal route of `katoFamClassDy` at `k`. -/
theorem famCentralY_level (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχo P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ) (k : ℕ) :
    (famCentralY P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd).1 (k + 1) =
      ((katoK16GlobalNatQ ℚ K.Mk 1).app ((katoKOSheaf K.Mk).obj
        (concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (k + 1)))).hom
        (((katoK16HqY ℚ K.Mk 1).map ((katoKOSheaf K.Mk).map
          (e9SigmaFA P χo ψ hψ ε hχ hodd' k))).hom
          ((famRouteDiag K.Mk (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ
            (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ)).1 k)) := by
  rw [famCentralY_eq_dy P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd hχ hodd']
  unfold katoTwTowerIso
  exact katoSpecialize_isoOfTower_map K.Mk (t' := concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (famRep_cont _ hχ ψ hψ)
    (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P))
    (famSpec_equivariant_of_eq ε (χo * katoDyChar (ctrlψ₂ P)) ψ (ctrlχ P) hodd')
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoNATowerIso (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (katoRTLevelEquiv (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoRTLevelEquiv_equivariant (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P))) _
    (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ) k

/-- **The control map is `eM⁻¹ ∘ globalCmpOf` at the bridge `katoK16HqU_equiv_sheafH`** (PROVED, by definition):
`spAddCtrlW` instantiates the comparison with exactly the bridge of the engine's `globalCmpAt_level`. -/
theorem eM_spAddCtrlW (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) (y : ctrlY P) :
    eM (spAddCtrlW P hMk hE hB y) =
      globalCmpOf ℓ (fam.h x) K.Mk (katoK16HqU_equiv_sheafH K.Mk 1)
        (fun f y => katoK16HqU_equiv_sheafH_natural K.Mk 1 f y) (famS N fam x) hMk P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
        (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 y :=
  eM.apply_symm_apply _

/-- **H4 from a morphism of descents** (PROVED): if the Galois-side coefficient map `e9CoeffMap F k ≫ g` and the
Kato-side map `e9SigmaFA k` form a morphism of descents `f` from lane (e)'s `e9DescFam F hc (k+1) k` to the
six-term descent `e9DescTowerCq (k+1)` (at the control map's root `ctrlCharEmb P.D P.s`), then the control map's
image of the σ₀-specialized family class at level `k+1` is the KC4a-transported family class composed with `g`. -/
theorem h4_of_descHom (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχo P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S K.Mk)) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S K.Mk)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S K.Mk → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (invv' : ∀ v : placesS (k16S K.Mk),
      Ext.{0} (trivialZDisc (GvS (k16S K.Mk) v)) ((pullbackDisc (φvS (k16S K.Mk) v)).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (invR' : Ext.{0} (trivialZDisc (HrealS (k16S K.Mk)))
      ((pullbackDisc (subgroupIncl (HrealS (k16S K.Mk)))).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (h1' : (gsDataS (k16S K.Mk) invv' invR').FiniteCohGS)
    (hB : ∀ N : DiscreteModCat (GS (k16S K.Mk)), EtaleGaloisCqBij K.Mk (etaleGaloisExactE K.Mk) N 1)
    {Dt : PosTowerData (k16S K.Mk) nb} (F : E9FamLink Dt (Ecurve ℓ) (χo * katoDyChar (ctrlψ₂ P)) ψ)
    (k : ℕ) (g : towMDisc Dt k ⟶ towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) (k + 1))
    (f : E9DescHom (e9ModelDesc F hχ hψ k)
      (e9DescTowerCq ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
        (ctrlCharEmb_ne_zero P.hs) (k + 1)) (e9SigmaFA P χo ψ hψ ε hχ hodd' k))
    (hf : f.fN = e9CoeffMap F k ≫ g) :
    (sixCqLim K.Mk (ellE ℓ (fam.h x)) invv' invR' h1'
        (globalCmpAt ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (katoK16HqU_equiv_sheafH K.Mk 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural K.Mk 1 f x) (etaleGaloisExactE K.Mk) (fun _ => hB _)
          invv' invR' h1' (famCentralY P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd))).1 (k + 1) =
      ((e9ExtCont (towMDisc Dt k)).symm
        ((e9FamTransport (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ K.Mk hB (e9ModelDesc F hχ hψ)
          (e9ModelDescHom F hχ hψ) (B := towMDisc Dt) (towMuDisc Dt) (e9CoeffMap F)
          (e9ModelDescHom_coeff F hχ hψ)
          (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ)).1 k)).comp
        (Ext.mk₀ g) (add_zero 1) := by
  refine (globalCmpAt_level ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
    (ctrlCharEmb_ne_zero P.hs) hB invv' invR' h1' (famCentralY P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd)
    (k + 1)).trans ?_
  rw [famCentralY_level P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd hχ hodd' k]
  have hF := e9F₁_natural (M := K.Mk) (e9SigmaFA P χo ψ hψ ε hχ hodd' k)
    ((famRouteDiag K.Mk (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ
      (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ)).1 k)
  refine (congrArg (e9Cmp hB _) hF).trans ?_
  refine (e9Cmp_natural hB f _).trans ?_
  have hR : (e9ExtCont (towMDisc Dt k)).symm
      ((e9FamTransport (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ K.Mk hB (e9ModelDesc F hχ hψ)
        (e9ModelDescHom F hχ hψ) (B := towMDisc Dt) (towMuDisc Dt) (e9CoeffMap F)
        (e9ModelDescHom_coeff F hχ hψ)
        (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ)).1 k) =
      (e9Cmp hB (e9ModelDesc F hχ hψ k) (e9F₁ (famDiagA (E' := Ecurve ℓ) (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ k)
        ((famRouteDiag K.Mk (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ
          (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ)).1 k))).comp
        (Ext.mk₀ (e9CoeffMap F k)) (add_zero 1) := by
    rw [AddEquiv.symm_apply_eq]
    exact e9FamTransport_apply' (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ K.Mk hB _ _ _ _ _ _ k
  rw [hR, hf, Ext.comp_assoc_of_third_deg_zero]
  congr 1
  exact (Ext.mk₀_comp_mk₀ _ _).symm

/-- The Kato-side σ₀ coefficient map on elements (PROVED, by definition). -/
theorem e9SigmaFA_apply (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ) (k : ℕ)
    (f : katoTowG (k + 1) → katoNATLevel (famTate nb (Ecurve ℓ)) (famRep (χo * katoDyChar (ctrlψ₂ P)) ψ) (k + 1)) :
    (e9SigmaFA P χo ψ hψ ε hχ hodd' k).hom.hom.hom f =
      katoRTLevelEquiv (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (k + 1)
        (∑ᶠ z, katoNATLevelHom (famRep (χo * katoDyChar (ctrlψ₂ P)) ψ) (katoRTTwistRep (Ecurve ℓ) (ctrlχ P))
          (famSpec ε) (k + 1) (f z)) :=
  rfl

/-- The Kato-side σ₀ coefficient map at a single point (PROVED). -/
theorem e9SigmaFA_single (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ) (k : ℕ)
    (g : katoTowG (k + 1)) (t : ellTate (Ecurve ℓ) katoGTOmega) (y : famGR nb) :
    (e9SigmaFA P χo ψ hψ ε hχ hodd' k).hom.hom.hom
        (Pi.single g (katoNATMk (famTate nb (Ecurve ℓ)) (famRep (χo * katoDyChar (ctrlψ₂ P)) ψ) (k + 1)
          (t ⊗ₜ y))) =
      katoRTLevelEquiv (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (k + 1)
        (Submodule.Quotient.mk (famEps ε y • t)) := by
  refine (e9SigmaFA_apply P χo ψ hψ ε hχ hodd' k _).trans ?_
  congr 1
  refine (finsum_eq_single _ g (fun z hz => ?_)).trans ?_
  · exact (congrArg (katoNATLevelHom (famRep (χo * katoDyChar (ctrlψ₂ P)) ψ)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (famSpec ε) (k + 1)) (Pi.single_eq_of_ne hz _)).trans (map_zero _)
  · refine (congrArg (katoNATLevelHom (famRep (χo * katoDyChar (ctrlψ₂ P)) ψ)
      (katoRTTwistRep (Ecurve ℓ) (ctrlχ P)) (famSpec ε) (k + 1)) (Pi.single_eq_same g _)).trans ?_
    refine (katoNATLevelHom_mk (famSpec ε) (k + 1) (t ⊗ₜ y)).trans ?_
    rw [famSpec_tmul]
    rfl

/-- **The σ₀ morphism of descents** (a definition, given the generator identity `hgen` of the Galois-side σ₀
coefficient map `g`): from lane (e)'s family descent at `(k+1, k)` to the six-term descent at `k+1` (at P's root),
over the Kato-side map `e9SigmaFA k`, with Galois-side map `e9CoeffMap F k ≫ g`. -/
def e9SigmaDescHom (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ}
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ))) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S K.Mk)) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S K.Mk)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S K.Mk → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    {Dt : PosTowerData (k16S K.Mk) nb} (F : E9FamLink Dt (Ecurve ℓ) (χo * katoDyChar (ctrlψ₂ P)) ψ)
    (k : ℕ) (g : towMDisc Dt k ⟶ towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) (k + 1))
    (hgen : ∀ (g' : katoTowG (k + 1)) (t : ellTate (Ecurve ℓ) katoGTOmega) (y : famGR nb),
      g.hom.hom.hom (TwTensor.tmul (ZMod (2 ^ (k + 1))) (Dt.wt k) (F.φT k t)
          (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
            (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
              (ZInQ.Contrib.KatoDeltaComponent.deltaCPi (k + 1) g')) * e9FamRed nb k y)) =
        coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (k + 1)
          (katoRTLevelEquiv (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (k + 1)
            (Submodule.Quotient.mk (famEps ε y • t)))) :
    E9DescHom (e9ModelDesc F hχ hψ k)
      (e9DescTowerCq ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
        (ctrlCharEmb_ne_zero P.hs) (k + 1)) (e9SigmaFA P χo ψ hψ ε hχ hodd' k) where
  fN := e9CoeffMap F k ≫ g
  comm := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply AddCommGrpCat.hom_ext
    refine e9FamCoind_addHom_ext F k _ _ (fun g' t y => ?_)
    have hS := e9CoeffMap_shapiro_gamma F k g' t y
    have hG := hgen g' t y
    have hK := e9SigmaFA_single P χo ψ hψ ε hχ hodd' k g' t y
    exact (congrArg (coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s)
      (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (k + 1)).symm
        ((congrArg g.hom.hom.hom hS).trans hG)).trans
      (((coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s)
        (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (k + 1)).symm_apply_apply _).trans hK.symm)

/-- **H4: the σ₀ consistency** (PROVED, given the generator identity `hgen` of the Galois-side σ₀ coefficient map
`g`). At level `k+1`, the control map's comparison (`globalCmpAt` at P's root, after `sixCqLim`) of the
σ₀-specialized family class `famCentralY` equals the KC4a-transported family class (`e9FamTransport` of
`katoFamClassDy`, read in `Ext¹`) composed with `g`. -/
theorem e9H4 (P : EllKatoCore K fam x invv invR h1 hloc C eM) {nb : ℕ} (Z : KatoZetaData K.W K.Mk)
    (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (hodd : ∀ σ, (χo * ε.comp ψ) σ = ctrlχo P σ)
    (hχ : IsOpen ((χo * katoDyChar (ctrlψ₂ P)).ker : Set Gal(katoGTOmega/ℚ)))
    (hodd' : ∀ σ, (χo * katoDyChar (ctrlψ₂ P) * ε.comp ψ) σ = ctrlχ P σ)
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S K.Mk)) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S K.Mk)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S K.Mk → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (invv' : ∀ v : placesS (k16S K.Mk),
      Ext.{0} (trivialZDisc (GvS (k16S K.Mk) v)) ((pullbackDisc (φvS (k16S K.Mk) v)).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (invR' : Ext.{0} (trivialZDisc (HrealS (k16S K.Mk)))
      ((pullbackDisc (subgroupIncl (HrealS (k16S K.Mk)))).obj (μS (k16S K.Mk))) 2 →+ Λ₂)
    (h1' : (gsDataS (k16S K.Mk) invv' invR').FiniteCohGS)
    (hB : ∀ N : DiscreteModCat (GS (k16S K.Mk)), EtaleGaloisCqBij K.Mk (etaleGaloisExactE K.Mk) N 1)
    {Dt : PosTowerData (k16S K.Mk) nb} (F : E9FamLink Dt (Ecurve ℓ) (χo * katoDyChar (ctrlψ₂ P)) ψ)
    (k : ℕ) (g : towMDisc Dt k ⟶ towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) (k + 1))
    (hgen : ∀ (g' : katoTowG (k + 1)) (t : ellTate (Ecurve ℓ) katoGTOmega) (y : famGR nb),
      g.hom.hom.hom (TwTensor.tmul (ZMod (2 ^ (k + 1))) (Dt.wt k) (F.φT k t)
          (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
            (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
              (ZInQ.Contrib.KatoDeltaComponent.deltaCPi (k + 1) g')) * e9FamRed nb k y)) =
        coeffLevelEquiv ℓ (fam.h x) (k16S K.Mk) hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (k + 1)
          (katoRTLevelEquiv (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) (k + 1)
            (Submodule.Quotient.mk (famEps ε y • t)))) :
    (sixCqLim K.Mk (ellE ℓ (fam.h x)) invv' invR' h1'
        (globalCmpAt ℓ (fam.h x) K.Mk hM' W hW h2 hgood (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
          (ctrlCharEmb_ne_zero P.hs) (katoK16HqU_equiv_sheafH K.Mk 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural K.Mk 1 f x) (etaleGaloisExactE K.Mk) (fun _ => hB _)
          invv' invR' h1' (famCentralY P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd))).1 (k + 1) =
      ((e9ExtCont (towMDisc Dt k)).symm
        ((e9FamTransport (χo * katoDyChar (ctrlψ₂ P)) hχ ψ hψ K.Mk hB (e9ModelDesc F hχ hψ)
          (e9ModelDescHom F hχ hψ) (B := towMDisc Dt) (towMuDisc Dt) (e9CoeffMap F)
          (e9ModelDescHom_coeff F hχ hψ)
          (katoFamClassDy Z D ψo ψG χo hχo ψ hψ hfo hfG (ctrlψ₂ P) hχ)).1 k)).comp
        (Ext.mk₀ g) (add_zero 1) :=
  h4_of_descHom P Z D ψo ψG χo hχo ψ hψ hfo hfG ε hodd hχ hodd' hM' W hW h2 hgood invv' invR' h1' hB F k g
    (e9SigmaDescHom P χo ψ hψ ε hχ hodd' hM' W hW h2 hgood F k g hgen) rfl

end ZInQ.Manuscript.RC.Even.ExpStar

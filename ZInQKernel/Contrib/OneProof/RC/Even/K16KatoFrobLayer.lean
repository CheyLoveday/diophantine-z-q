import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Layer

/-! # The world's Frobenius operator on a layer is a Galois action

* `katoNAKatoPsi_frobUnit_inv` : on the world's `(n, m)` layer, the `Λ`-action of `(fullFrobUnit ℓ)⁻¹` is the
  action `katoKOActK` of `τ_ℓ = δ_n⁻¹(ℓ mod 2^{n+2}) ∈ Gal(K_n/ℚ)`, i.e. `ζ ↦ ζ^ℓ` (PROVED).
* `katoFrobInvOpLayer_eq` : hence the `(n, k)` layer of `katoFrobInvOp ℓ` is `katoKOActK τ_ℓ` after the coefficient
  multiplication by `(ℓ mod D)⁻¹` (PROVED).
* `katoGBQ_eq_frobTau` : for `g ∈ Gal(Ω/ℚ)` with `κ_m(g) = ℓ` and `2^{n+2} ∣ m`, the restriction of `g` to `K_n` is
  `τ_ℓ` (PROVED).
* `katoKOActK_genArrow` : the restriction `H¹(Y_n, j_* π^* F) ⟶ H¹(U_n, π^* F)` (the first factor of
  `katoWorldResH`) intertwines the world's action `katoKOActK τ` with the cover action
  `etaleGEqAct (katoTowCoverFull n M) τ` (PROVED: Shapiro along `Y_n ⟶ Y` versus `U_n ⟶ U`, naturality of the
  localization arrow, and `etaleGEqAct_eq`).
-/

open AlgebraicGeometry CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.Even

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- The Frobenius element `τ_ℓ = δ_n⁻¹(ℓ mod 2^{n+2})` of `Gal(K_n/ℚ)` (`ζ ↦ ζ^ℓ`). -/
abbrev katoFrobTau (ℓ : ℕ) (hℓ : Odd ℓ) (n : ℕ) : katoTowG n :=
  (deltaCChi n).symm (fullUnitOf ℓ hℓ n)

/-- Reducing the unit `ℓ` modulo a smaller power of `2` gives the unit `ℓ`. -/
theorem katoKOGroupRed_fullUnitOf (ℓ : ℕ) (hℓ : Odd ℓ) {n k : ℕ} (h : n ≤ k) :
    katoKOGroupRed h (fullUnitOf ℓ hℓ k) = fullUnitOf ℓ hℓ n := by
  apply Units.ext
  rw [coe_fullUnitOf]
  change ZMod.castHom _ (ZMod (2 ^ (n + 2))) (fullUnitOf ℓ hℓ k : ZMod (2 ^ (k + 2))) = _
  rw [coe_fullUnitOf, map_natCast]

/-- The `(n, m)` reduction of the inverted `(fullFrobUnit ℓ)⁻¹` is the group element `ℓ`. -/
theorem katoKOTheta_inv_frobUnit_inv (ℓ : ℕ) (hℓ : Odd ℓ) (n m : ℕ) :
    katoKOTheta n m (katoNAInv (((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing)) =
      MonoidAlgebra.single (fullUnitOf ℓ hℓ n) 1 := by
  rw [katoKOTheta_eq n m (max n m) (le_max_left n m) (le_max_right n m)]
  change katoKORed (max n m) n m (le_max_left n m) (le_max_right n m)
      (katoNAInvLevel (max n m) (MonoidAlgebra.single (fullUnitOf ℓ hℓ (max n m))⁻¹ 1)) = _
  rw [katoNAInvLevel_single, inv_inv, katoKORed_single, katoKOGroupRed_fullUnitOf, map_one]

/-- **The `Λ`-action of `(fullFrobUnit ℓ)⁻¹` on a world layer is the Galois action of `τ_ℓ`.** -/
theorem katoNAKatoPsi_frobUnit_inv (M : ℕ) [NeZero M] (q : ℕ)
    {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (hA : ∀ (m : ℕ) (x : (A m).obj.V), 2 ^ m • x = 0) (ℓ : ℕ) (hℓ : Odd ℓ) (n m : ℕ)
    (z : katoKOLevel M q A n m) :
    katoNAKatoPsi M q hA n m (((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) z =
      (katoKOActK M q n (katoFrobTau ℓ hℓ n) ((katoKOSheaf M).obj (A m))).hom z := by
  rw [katoNAKatoPsi_eq]
  change katoKOLevelAct m _ (katoKOKatoG M q A n m)
    (katoKOTheta n m (katoNAInv (((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing))) z = _
  rw [katoKOTheta_inv_frobUnit_inv, katoKOLevelAct_of, katoKOKatoG_apply]

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M]

/-- **The `(n, k)` layer of `katoFrobInvOp ℓ`** is the Galois action of `τ_ℓ` after the coefficient
multiplication by `(ℓ mod D)⁻¹`. -/
theorem katoFrobInvOpLayer_eq (D : ℕ+) (ℓ : ℕ) (hℓ : Odd ℓ) (n k : ℕ)
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k))) :
    katoFrobInvOpLayer T ρ hc M D ℓ hℓ n k y =
      (katoKOActK M 1 n (katoFrobTau ℓ hℓ n) ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k))).hom
        ((katoKOKatoMap M 1 n ((katoKOSheaf M).map
          (katoNATAHom _ _ (katoShapMul_equivariant T ρ D (katoUnitMod D ℓ)⁻¹) k))).hom y) :=
  katoNAKatoPsi_frobUnit_inv M 1 (katoNATA_tors _ _ _) ℓ hℓ n k _

/-- **The restriction to `K_n` of a lift of `σ_ℓ` is `τ_ℓ`**: for `g ∈ Gal(Ω/ℚ)` with `κ_m(g) = ℓ`, `2^{n+2} ∣ m`
and `ℓ` prime to `m`, `g|_{K_n} = τ_ℓ`. -/
theorem katoGBQ_eq_frobTau (ℓ : ℕ) (hℓ : Odd ℓ) (n m : ℕ) [NeZero m] (hm : 2 ^ (n + 2) ∣ m)
    (hcop : ℓ.Coprime m) (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (hg : katoCycD m g = katoUnitMod m ℓ) :
    katoGBQ n g = katoFrobTau ℓ hℓ n := by
  rw [katoFrobTau, MulEquiv.eq_symm_apply]
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) (2 ^ (n + 2)) :=
    IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)
  have h1 : (katoGBQ n g) (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^ (deltaCChi n (katoGBQ n g) : ZMod (2 ^ (n + 2))).val :=
    deltaCChi_spec n (katoGBQ n g)
  have hu : katoUnitMod m ℓ = ZMod.unitOfCoprime ℓ hcop := by
    unfold katoUnitMod
    split_ifs
    rfl
  have h2 : (katoGBQ n g) (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^ ℓ := by
    apply (algebraMap (Kn n) katoGTOmega).injective
    have hpow : (algebraMap (Kn n) katoGTOmega (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) ^ m = 1 := by
      obtain ⟨c, hc⟩ := hm
      rw [hc, pow_mul, ← map_pow, hζ.pow_eq_one, map_one, one_pow]
    rw [show katoGBQ n g = g.restrictNormal (Kn n) from rfl, AlgEquiv.restrictNormal_commutes, map_pow,
      katoCycD_spec m g hpow, hg, hu, ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod ℓ hpow]
  rw [h2, pow_eq_pow_mod ℓ hζ.pow_eq_one] at h1
  have h3 : (deltaCChi n (katoGBQ n g) : ZMod (2 ^ (n + 2))).val = ℓ % 2 ^ (n + 2) :=
    hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (by positivity)) h1.symm
  apply Units.ext
  rw [coe_fullUnitOf, ← ZMod.natCast_zmod_val ((deltaCChi n (katoGBQ n g) : ZMod (2 ^ (n + 2)))), h3,
    ZMod.natCast_mod]

/-- Along an open immersion, `katoGenGlobalArrow` is `etaleK16GlobalArrow`. -/
theorem katoGenGlobalArrow_eq_k16 {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j] (G : EtaleAb X) :
    katoGenGlobalArrow j G = etaleK16GlobalArrow j G :=
  rfl

/-- A diagram chase: conjugating `aY` by `S` and following `gn` equals following `gn` and then `e`, given the
Shapiro square `gn ≫ Sh = S ≫ g`, naturality `aY ≫ g = g ≫ aU` and `e = Sh ≫ aU ≫ Sh⁻¹`. -/
theorem katoFLComm {C : Type*} [Category C] {A B X Y : C} (S : A ≅ B) (aY : B ⟶ B) (gn : A ⟶ X) (g : B ⟶ Y)
    (Sh : X ≅ Y) (aU : Y ⟶ Y) (e : X ⟶ X) (hGA : gn ≫ Sh.hom = S.hom ≫ g) (hN : aY ≫ g = g ≫ aU)
    (hE : e = Sh.hom ≫ aU ≫ Sh.inv) :
    S.hom ≫ aY ≫ S.inv ≫ gn = gn ≫ e := by
  have h1 : S.inv ≫ gn = g ≫ Sh.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hGA, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h1, reassoc_of% hN, hE, reassoc_of% hGA]

/-- The image of `katoFLComm` under a functor. -/
theorem katoFLCommMap {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {A B X : C} (S : A ≅ B)
    (aY : B ⟶ B) (gn : A ⟶ X) (e : X ⟶ X) (key : S.hom ≫ aY ≫ S.inv ≫ gn = gn ≫ e) :
    (G.map S.hom ≫ G.map aY ≫ G.map S.inv) ≫ G.map gn = G.map gn ≫ G.map e := by
  simp only [Category.assoc, ← G.map_comp, key]

/-- **From `Y_n` to `U_n`**: the restriction `H¹(Y_n, j_* π^* F) ⟶ H¹(U_n, π^* F)` intertwines the world's action
`katoKOActK τ` with the action `etaleGEqAct` of the cover `U_n ⟶ U`. -/
theorem katoKOActK_genArrow (n : ℕ) (τ : katoTowG n) (F : EtaleAb (katoTowU M)) :
    katoKOActK M 1 n τ F ≫ (DerivedCategory.homologyFunctor AddCommGrpCat 1).map
        ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map (katoGenGlobalArrow (katoFullOpen (Kn n) M)
          ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat).obj F))) =
      (DerivedCategory.homologyFunctor AddCommGrpCat 1).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map (katoGenGlobalArrow (katoFullOpen (Kn n) M)
            ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat).obj F))) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat 1).map
          ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map (etaleGEqAct (katoTowCoverFull n M) τ F)) := by
  have hGA := etaleR1Shapiro_globalArrow (katoFullOpen ℚ M) (katoFullOpen (Kn n) M) (katoTowPiU n M)
    (katoTowPi n) (katoCyc_hsq n M) (katoTowPiU_exact n M) (katoTowPi_exact n)
    ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat).obj F)
  have hN := etaleK16GlobalArrow_naturality (katoFullOpen ℚ M) (etaleGalSheafAct (katoTowCoverFull n M) τ F)
  have hE := etaleGEqAct_eq (katoTowCoverFull n M) (katoTowPiU_exact n M) τ F
  have key := katoFLComm (katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat).obj F))
    _ (katoGenGlobalArrow (katoFullOpen (Kn n) M) ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat).obj F))
    _ _ _ _ hGA hN hE
  exact katoFLCommMap ((DerivedCategory.Plus.ι (C := AddCommGrpCat)) ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat 1) _ _ _ _ key

end ZInQ.Manuscript.RC.KatoSupport

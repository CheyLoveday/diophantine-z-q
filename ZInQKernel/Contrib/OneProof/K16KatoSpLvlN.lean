import ZInQKernel.Contrib.OneProof.K16KatoSpVec

/-!
# Kato's `z_{D′·2^{n+2}}` localized: the level-`n` CRT class `zlocLvlN`

The level-`n` generalization of `K16KatoLvl0` (`zlocLvlAt`, `n = 0`). For `D′` odd and `N` with
`N = 2^{n+2} · D′`:

* `katoCrtEN N D′ n hN hodd : (ℤ/2^{n+2})ˣ × (ℤ/D′)ˣ ≃* (ℤ/N)ˣ` (CRT); `katoCycD_crtN`:
  `κ_N = E(κ_{2^{n+2}}, κ_{D′})`.
* `katoLvlNJ x = id ⊗ ([g] ↦ [E(c_n x, g)])` and `katoLvlNPhi`: `(T ⊗ ℤ₂[(ℤ/D′)ˣ]/2^k) ⊗ ℤ[G_n] ⟶
  T ⊗ ℤ₂[(ℤ/N)ˣ]/2^k`, `f ↦ Σ_x J_x(f x)` (equivariance PROVED; compatible in `k`).
* `katoLvlNLayer`, `katoLvlNLayer_eq` (layer = `loc₂` of the CRT-transported level-`n` global
  class), `katoLvlNLim`.
* **`KatoZetaDataLoc.zlocLvlN Z D′ hodd n : katoH1locNatL Z.L (Nat.toPNat' (D′ · 2^{n+2}))`**.
  Reading: the existing node reading. `Z.z D′` is Kato's `Λ`-adic zeta element on the
  `D′·2^∞` tower, whose level-`n` component is `z_{D′·2^{n+2}}`. This extends the level-`0`
  route decision (no even-`D` node fields), so it is not a new row.
* `katoLvlNLim_zero` (`= katoLvl0Lim`, same `N`) and `zlocLvlN_zero : HEq (zlocLvlN … 0) (zlocLvlAt …)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section CrtN

variable (N D' n : ℕ) [NeZero N] [NeZero D'] (hN : N = 2 ^ (n + 2) * D') (hodd : Odd D')

include hN

omit [NeZero N] [NeZero D'] in
theorem katoCrtN_dvd2 : 2 ^ (n + 2) ∣ N := hN ▸ dvd_mul_right _ D'

omit [NeZero N] [NeZero D'] in
theorem katoCrtN_dvdD : D' ∣ N := hN ▸ dvd_mul_left D' _

/-- `u ↦ (u mod 2^{n+2}, u mod D′)`. -/
def katoCrtHomN : (ZMod N)ˣ →* (ZMod (2 ^ (n + 2)))ˣ × (ZMod D')ˣ :=
  (ZMod.unitsMap (katoCrtN_dvd2 N D' n hN)).prod (ZMod.unitsMap (katoCrtN_dvdD N D' n hN))

omit [NeZero D'] in
include hodd in
theorem katoCrtHomN_bijective : Function.Bijective (katoCrtHomN N D' n hN) := by
  subst hN
  have hcop : Nat.Coprime (2 ^ (n + 2)) D' := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  let e := (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have he : ∀ u, katoCrtHomN (2 ^ (n + 2) * D') D' n rfl u = e u := fun u => by
    have h1 : (RingHom.fst (ZMod (2 ^ (n + 2))) (ZMod D')).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_right _ D') (ZMod (2 ^ (n + 2))) := RingHom.ext_zmod _ _
    have h2 : (RingHom.snd (ZMod (2 ^ (n + 2))) (ZMod D')).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_left D' _) (ZMod D') := RingHom.ext_zmod _ _
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact (congrArg (fun f : ZMod (2 ^ (n + 2) * D') →+* ZMod (2 ^ (n + 2)) => f u) h1).symm
    · exact (congrArg (fun f : ZMod (2 ^ (n + 2) * D') →+* ZMod D' => f u) h2).symm
  have : (katoCrtHomN (2 ^ (n + 2) * D') D' n rfl : (ZMod (2 ^ (n + 2) * D'))ˣ → _) = e := funext he
  rw [this]
  exact e.bijective

include hodd

/-- **CRT** `(ℤ/2^{n+2})ˣ × (ℤ/D′)ˣ ≃* (ℤ/N)ˣ`. -/
def katoCrtEN : (ZMod (2 ^ (n + 2)))ˣ × (ZMod D')ˣ ≃* (ZMod N)ˣ :=
  (MulEquiv.ofBijective (katoCrtHomN N D' n hN) (katoCrtHomN_bijective N D' n hN hodd)).symm

omit [NeZero D'] in
theorem katoCrtEN_hom (u : (ZMod N)ˣ) : katoCrtEN N D' n hN hodd (katoCrtHomN N D' n hN u) = u :=
  (MulEquiv.ofBijective (katoCrtHomN N D' n hN) (katoCrtHomN_bijective N D' n hN hodd)).symm_apply_apply u

omit [NeZero D'] in
theorem katoCrtHomN_E (p : (ZMod (2 ^ (n + 2)))ˣ × (ZMod D')ˣ) :
    katoCrtHomN N D' n hN (katoCrtEN N D' n hN hodd p) = p :=
  (MulEquiv.ofBijective (katoCrtHomN N D' n hN) (katoCrtHomN_bijective N D' n hN hodd)).apply_symm_apply p

/-- **`κ_N = E(κ_{2^{n+2}}, κ_{D′})`.** -/
theorem katoCycD_crtN (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoCycD N σ = katoCrtEN N D' n hN hodd (katoCycD (2 ^ (n + 2)) σ, katoCycD D' σ) := by
  rw [← katoCrtEN_hom N D' n hN hodd (katoCycD N σ)]
  congr 1
  exact Prod.ext (katoCycD_unitsMap _ σ) (katoCycD_unitsMap _ σ)

end CrtN

section CoeffN

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (N D' n : ℕ) [NeZero N] [NeZero D'] (hN : N = 2 ^ (n + 2) * D') (hodd : Odd D')

include hN hodd

/-- `[g] ↦ [E(c_n x, g)]`. -/
def katoLvlNIota (x : katoTowG n) : katoShapGR D' →ₗ[ℤ_[2]] katoShapGR N :=
  LinearMap.mulLeft ℤ_[2] (MonoidAlgebra.of ℤ_[2] _ (katoCrtEN N D' n hN hodd (deltaCChi n x, 1))) ∘ₗ
    (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2]
      ((katoCrtEN N D' n hN hodd).toMonoidHom.comp (MonoidHom.inr _ _))).toLinearMap

omit [NeZero D'] in
theorem katoLvlNIota_single (x : katoTowG n) (g : (ZMod D')ˣ) (r : ℤ_[2]) :
    katoLvlNIota N D' n hN hodd x (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (katoCrtEN N D' n hN hodd (deltaCChi n x, g)) r := by
  simp only [katoLvlNIota, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, LinearMap.mulLeft_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, MonoidHom.coe_comp,
    Function.comp_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom, ← map_mul,
    Prod.mk_mul_mk, mul_one]

/-- `id ⊗ [g ↦ E(c_n x, g)]`. -/
def katoLvlNJ (x : katoTowG n) : katoShapT T D' →ₗ[ℤ_[2]] katoShapT T N :=
  TensorProduct.map LinearMap.id (katoLvlNIota N D' n hN hodd x)

/-- **Equivariance**: `J_y ∘ ρ_{D′}(σ) = ρ_N(σ) ∘ J_{y q_n(σ)}`. -/
theorem katoLvlNJ_rho (y : katoTowG n) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoLvlNJ T N D' n hN hodd y ∘ₗ katoShapRho T ρ D' σ =
      katoShapRho T ρ N σ ∘ₗ katoLvlNJ T N D' n hN hodd (y * katoGBQ n σ) := by
  refine TensorProduct.ext' fun v w => ?_
  change v |> fun v => _ = _
  simp only [LinearMap.comp_apply]
  change ρ σ v ⊗ₜ katoLvlNIota N D' n hN hodd y (katoShapGRMul D' (katoCycD D' σ)⁻¹ w) =
    ρ σ v ⊗ₜ katoShapGRMul N (katoCycD N σ)⁻¹ (katoLvlNIota N D' n hN hodd (y * katoGBQ n σ) w)
  congr 1
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single g r =>
    change katoLvlNIota N D' n hN hodd y (MonoidAlgebra.of ℤ_[2] _ (katoCycD D' σ)⁻¹ *
        MonoidAlgebra.single g r) = MonoidAlgebra.of ℤ_[2] _ (katoCycD N σ)⁻¹ *
      katoLvlNIota N D' n hN hodd (y * katoGBQ n σ) (MonoidAlgebra.single g r)
    rw [katoLvlNIota_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      katoLvlNIota_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      katoCycD_crtN N D' n hN hodd σ, ← (katoCrtEN N D' n hN hodd).map_inv,
      ← (katoCrtEN N D' n hN hodd).map_mul]
    congr 2
    refine Prod.ext ?_ rfl
    change deltaCChi n y = (katoCycD (2 ^ (n + 2)) σ)⁻¹ * deltaCChi n (y * katoGBQ n σ)
    rw [map_mul, katoCycDn_eq n σ, mul_comm (deltaCChi n y), ← mul_assoc, inv_mul_cancel, one_mul]

/-- `J_x` on `·/2^m`. -/
def katoLvlNJQ (x : katoTowG n) (m : ℕ) :
    katoNATLevel (katoShapT T D') (katoShapRho T ρ D') m →+
      katoNATLevel (katoShapT T N) (katoShapRho T ρ N) m :=
  ((katoNATPow (katoShapT T D') m).mapQ (katoNATPow (katoShapT T N) m)
    (katoLvlNJ T N D' n hN hodd x) (katoNATPow_map_le _ m)).toAddMonoidHom

theorem katoLvlNJQ_mk (x : katoTowG n) (m : ℕ) (t : katoShapT T D') :
    katoLvlNJQ T ρ N D' n hN hodd x m (katoNATMk _ (katoShapRho T ρ D') m t) =
      katoNATMk _ (katoShapRho T ρ N) m (katoLvlNJ T N D' n hN hodd x t) :=
  rfl

theorem katoLvlNJQ_smul (y : katoTowG n) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (m : ℕ)
    (z : katoNATLevel (katoShapT T D') (katoShapRho T ρ D') m) :
    katoLvlNJQ T ρ N D' n hN hodd y m (σ • z) =
      σ • katoLvlNJQ T ρ N D' n hN hodd (y * katoGBQ n σ) m z := by
  obtain ⟨t, rfl⟩ := katoNATMk_surjective _ _ m z
  rw [katoNATLevel_smul_mk, katoLvlNJQ_mk, katoLvlNJQ_mk, katoNATLevel_smul_mk]
  exact congrArg (katoNATMk _ _ m) (LinearMap.congr_fun (katoLvlNJ_rho T ρ N D' n hN hodd y σ) t)

variable (hc : KatoContinuous T ρ)

/-- **The level-`n` CRT coefficient map** `f ↦ Σ_x J_x(f x)`. -/
def katoLvlNPhi (m : ℕ) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj
        (katoNATA (katoShapT T D') (katoShapRho T ρ D') (katoShapCont D' hc) m) ⟶
      katoNATA (katoShapT T N) (katoShapRho T ρ N) (katoShapCont N hc) m :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun f => ∑ x : katoTowG n, katoLvlNJQ T ρ N D' n hN hodd x m (f x))
        (fun f g => by
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => map_add _ _ _))
      comm := fun σ => by
        ext f
        change (∑ x : katoTowG n, katoLvlNJQ T ρ N D' n hN hodd x m (σ • f (x * katoGBQ n σ))) =
          σ • ∑ x : katoTowG n, katoLvlNJQ T ρ N D' n hN hodd x m (f x)
        rw [Finset.smul_sum]
        exact Fintype.sum_equiv (Equiv.mulRight (katoGBQ n σ)) _ _ fun x =>
          katoLvlNJQ_smul T ρ N D' n hN hodd x σ m _ }

theorem katoLvlNPhi_apply (m : ℕ)
    (f : katoTowG n → katoNATLevel (katoShapT T D') (katoShapRho T ρ D') m) :
    (katoLvlNPhi T ρ N D' n hN hodd hc m).hom.hom.hom f =
      ∑ x : katoTowG n, katoLvlNJQ T ρ N D' n hN hodd x m (f x) :=
  rfl

/-- **Compatibility with the transitions in `m`.** -/
theorem katoLvlNPhi_tm (m : ℕ) :
    katoLvlNPhi T ρ N D' n hN hodd hc (m + 1) ≫
        katoNATτ (katoShapT T N) (katoShapRho T ρ N) (katoShapCont N hc) m =
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
          (katoNATτ (katoShapT T D') (katoShapRho T ρ D') (katoShapCont D' hc) m) ≫
        katoLvlNPhi T ρ N D' n hN hodd hc m := by
  ext f
  change katoNATLevelRed _ _ m (∑ x : katoTowG n, katoLvlNJQ T ρ N D' n hN hodd x (m + 1) (f x)) =
    ∑ x : katoTowG n, katoLvlNJQ T ρ N D' n hN hodd x m (katoNATLevelRed _ _ m (f x))
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨t, ht⟩ := katoNATMk_surjective _ _ (m + 1) (f x)
  rw [← ht]
  rfl

end CoeffN

section DataN

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- The level-`n` CRT coefficient maps for `L`. -/
abbrev katoLvlNPhiL (L : KatoLattice W) (D' N : ℕ+) (n : ℕ) (hN : (N : ℕ) = 2 ^ (n + 2) * D')
    (hodd : Odd (D' : ℕ)) (m : ℕ) :=
  katoLvlNPhi L.L (katoL1Rep W L) N D' n hN hodd (katoL1Cont L) m

/-- The layer-`m` local class at level `N` of the level-`n` component of a level-`D′` tower element. -/
def katoLvlNLayer (L : KatoLattice W) (D' N : ℕ+) (n : ℕ) (hN : (N : ℕ) = 2 ^ (n + 2) * D')
    (hodd : Odd (D' : ℕ)) (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) (m : ℕ) :
    katoLocLayer 1 (katoLA L N) m :=
  katoLocDescG 1 (katoLA L D') n m (katoResCoeff n m (katoLvlNPhiL L D' N n hN hodd m))
    ((katoR1LocGen M 1 (katoLt L D') (katoLA_tors L D') z :
      katoKLH 1 (katoR1B (katoLA L D')) (katoR1u (katoLA L D') (katoLt L D'))).1 n m)

/-- **Each layer is `loc₂` of the CRT-transported level-`n` global class.** -/
theorem katoLvlNLayer_eq (L : KatoLattice W) (D' N : ℕ+) (n : ℕ) (hN : (N : ℕ) = 2 ^ (n + 2) * D')
    (hodd : Odd (D' : ℕ)) (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) (m : ℕ) :
    katoLvlNLayer L D' N n hN hodd z m = (katoLocRes2 M 1 (katoLA L N m)).hom
      (katoGlobDescG M 1 n m (katoLvlNPhiL L D' N n hN hodd m)
        ((z : katoKOH M 1 (katoLA L D') (katoLt L D')).1 n m)) :=
  katoLocDescG_level' M 1 n m _ _

theorem katoLvlNLayer_tm (L : KatoLattice W) (D' N : ℕ+) (n : ℕ) (hN : (N : ℕ) = 2 ^ (n + 2) * D')
    (hodd : Odd (D' : ℕ)) (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) (m : ℕ) :
    katoLocLayerT 1 (katoLA L N) (katoLt L N) m (katoLvlNLayer L D' N n hN hodd z (m + 1)) =
      katoLvlNLayer L D' N n hN hodd z m := by
  rw [katoLvlNLayer, katoLocDescG_tm 1 n (katoLvlNPhiL L D' N n hN hodd)
    (katoLvlNPhi_tm L.L (katoL1Rep W L) N D' n hN hodd (katoL1Cont L))]
  exact congrArg _ (((katoR1LocGen M 1 (katoLt L D') (katoLA_tors L D') z :
    katoKLH 1 (katoR1B (katoLA L D')) (katoR1u (katoLA L D') (katoLt L D'))).2 n m).2)

/-- **The localization of Kato's `z_{D′·2^{n+2}}`** in the native `katoH1locNatL L N`. -/
def katoLvlNLim (L : KatoLattice W) (D' N : ℕ+) (n : ℕ) (hN : (N : ℕ) = 2 ^ (n + 2) * D')
    (hodd : Odd (D' : ℕ)) (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) : katoH1locNatL L N :=
  (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] (⟨fun m => katoLvlNLayer L D' N n hN hodd z m,
    fun m => katoLvlNLayer_tm L D' N n hN hodd z m⟩ :
      katoLocLim 1 (katoLA L N) (katoLt L N) (katoLA_tors L N))

theorem katoToPNat_lvlN (D' : ℕ+) (n : ℕ) :
    ((Nat.toPNat' ((D' : ℕ) * 2 ^ (n + 2)) : ℕ+) : ℕ) = 2 ^ (n + 2) * D' := by
  rw [katoToPNat_eq, mul_comm]

/-- **`Z.zlocLvlN D′ hodd n`**: Kato's `z_{D′·2^{n+2}}` localized (the level-`n` component of `Z.z D′`). -/
def KatoZetaDataLoc.zlocLvlN (Z : KatoZetaDataLoc W M Pd) (D' : ℕ+) (hodd : Odd (D' : ℕ)) (n : ℕ) :
    katoH1locNatL Z.L (Nat.toPNat' ((D' : ℕ) * 2 ^ (n + 2))) :=
  katoLvlNLim Z.L D' _ n (katoToPNat_lvlN D' n) hodd (Z.z D')

theorem KatoZetaDataLoc.zlocLvlN_eq (Z : KatoZetaDataLoc W M Pd) (D' : ℕ+) (hodd : Odd (D' : ℕ)) (n : ℕ) :
    Z.zlocLvlN D' hodd n = katoLvlNLim Z.L D' _ n (katoToPNat_lvlN D' n) hodd (Z.z D') :=
  rfl

/-- At `n = 0` the CRT identifications agree. -/
theorem katoCrtEN_zero (N D' : ℕ) [NeZero N] [NeZero D'] (hN : N = 2 ^ (0 + 2) * D') (hN' : N = 4 * D')
    (hodd : Odd D') (p : (ZMod 4)ˣ × (ZMod D')ˣ) :
    katoCrtEN N D' 0 hN hodd p = katoCrtE N D' hN' hodd p := by
  apply (katoCrtHomN_bijective N D' 0 hN hodd).injective
  rw [katoCrtHomN_E]
  exact ((MulEquiv.ofBijective (katoCrtHom N D' hN') (katoCrtHom_bijective N D' hN' hodd)).apply_symm_apply p).symm

theorem katoLvlNPhiL_zero (L : KatoLattice W) (D' N : ℕ+) (hN : (N : ℕ) = 2 ^ (0 + 2) * D')
    (hN' : (N : ℕ) = 4 * D') (hodd : Odd (D' : ℕ)) (m : ℕ) :
    katoLvlNPhiL L D' N 0 hN hodd m = katoLvl0PhiL L D' N hN' hodd m := by
  ext f
  change (∑ x : katoTowG 0, katoLvlNJQ L.L (katoL1Rep W L) N D' 0 hN hodd x m (f x)) =
    ∑ x : katoTowG 0, katoLvl0JQ L.L (katoL1Rep W L) N D' hN' hodd x m (f x)
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨t, ht⟩ := katoNATMk_surjective _ _ m (f x)
  rw [← ht, katoLvlNJQ_mk, katoLvl0JQ_mk]
  congr 1

/-- **At `n = 0`, `katoLvlNLim = katoLvl0Lim`** (same `N`). -/
theorem katoLvlNLim_zero (L : KatoLattice W) (D' N : ℕ+) (hN : (N : ℕ) = 2 ^ (0 + 2) * D')
    (hN' : (N : ℕ) = 4 * D') (hodd : Odd (D' : ℕ)) (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) :
    katoLvlNLim L D' N 0 hN hodd z = katoLvl0Lim L D' N hN' hodd z := by
  rw [katoLvlNLim, katoLvl0Lim]
  congr 2

theorem katoLvlNLim_zero_heq (L : KatoLattice W) (D' N N' : ℕ+) (hNN : N = N')
    (hN : (N : ℕ) = 2 ^ (0 + 2) * D') (hN' : (N' : ℕ) = 4 * D') (hodd : Odd (D' : ℕ))
    (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) :
    HEq (katoLvlNLim L D' N 0 hN hodd z) (katoLvl0Lim L D' N' hN' hodd z) := by
  subst hNN
  exact heq_of_eq (katoLvlNLim_zero L D' N hN hN' hodd z)

/-- **`zlocLvlN … 0` is `zlocLvlAt`** (up to `Nat.toPNat' (D′ · 2^2) = Nat.toPNat' (4 D′)`). -/
theorem KatoZetaDataLoc.zlocLvlN_zero (Z : KatoZetaDataLoc W M Pd) (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    HEq (Z.zlocLvlN D' hodd 0) (Z.zlocLvlAt D' hodd) :=
  katoLvlNLim_zero_heq Z.L D' _ _ (by rw [mul_comm]; rfl) (katoToPNat_lvlN D' 0) (katoToPNat'_four D') hodd (Z.z D')

theorem katoToPNat_four_eq (D' : ℕ+) :
    Nat.toPNat' (4 * (D' : ℕ)) = Nat.toPNat' ((D' : ℕ) * 2 ^ (0 + 2)) := by
  rw [mul_comm]; rfl

/-- **`zlocLvlN … 0 = zlocLvlAt`**, as an equation along `Nat.toPNat' (4 D′) = Nat.toPNat' (D′ · 2^2)`. -/
theorem KatoZetaDataLoc.zlocLvlN_zero_cast (Z : KatoZetaDataLoc W M Pd) (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    Z.zlocLvlN D' hodd 0 =
      cast (congrArg (katoH1locNatL Z.L) (katoToPNat_four_eq D')) (Z.zlocLvlAt D' hodd) :=
  (cast_eq_iff_heq.mpr (Z.zlocLvlN_zero D' hodd).symm).symm

end DataN

end ZInQ.Manuscript.RC.KatoSupport

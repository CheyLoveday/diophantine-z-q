import ZInQKernel.Contrib.OneProof.K16KatoZetaDataLocN
import ZInQKernel.Contrib.OneProof.K16KatoLocTwist
import ZInQKernel.Contrib.OneProof.K16KatoTwistAlg

/-!
# Kato's `z_{4D′}`: the level-`0` component of the odd tower, in `H¹(ℚ(ζ_{4D′}) ⊗ ℚ₂, V(f)(1))`

For odd `D′`, `ℚ(ζ_{D′}) ⊗ ℚ(ζ_4) = ℚ(ζ_{4D′})`, so Kato's `z_{4D′}` (at `S = prime(2D′N)`) is the
level-`0` component of the odd Shapiro tower `Z.z D′` (the node's existing Shapiro reading). Its
localization is transported to the native local object `katoH1locNatL L N` (`N = 4D′`, local Shapiro
for `(ℤ/N)ˣ` over `ℚ₂`) by the PROVED Chinese-remainder identification of coefficients:

* `katoCycD4_eq` (PROVED from the definitions): `κ₄(σ) = c(q₀ σ)` in `(ℤ/4)ˣ = G_0`
  (`c = deltaCChi 0`, `q₀ = katoGBQ 0`); for the decomposition group it holds through the instance's
  own `katoLCQ2_eq_comp`, whatever embedding `katoLCQ2` uses.
* `katoCrtE N D′ …`: the inverse of `u ↦ (u mod 4, u mod D′)`, `(ℤ/4)ˣ × (ℤ/D′)ˣ ≃* (ℤ/N)ˣ`
  (`N = 4D′`, `D′` odd); `katoCycD_crt` (PROVED): `κ_N = E(κ₄, κ_{D′})`.
* `katoLvl0Phi m`: the coefficient map `(L(1) ⊗ ℤ₂[(ℤ/D′)ˣ]/2^m) ⊗ ℤ[G_0] ⟶ L(1) ⊗ ℤ₂[(ℤ/N)ˣ]/2^m`,
  `f ↦ Σ_x (id ⊗ [g ↦ E(c x, g)])(f x)`, Galois-equivariant (`katoLvl0J_rho`), compatible with the
  transitions in `m` (`katoLvl0Phi_tm`).
* `katoZlocLvlLim Z D′ hodd N hN : katoH1locNatL Z.L N`: the compatible family of local classes
  `katoLocDescG 0 m (katoResCoeff (katoLvl0Phi m))` of `Z`'s localized tower — by
  `katoLocDescG_level'` these are `loc₂` of the CRT-transported level-`0` global classes;
  `KatoZetaDataLoc.zlocLvlAt Z D′ hodd : katoH1locNatL Z.L (Nat.toPNat' (4 * D′))`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section Chars

/-- **`κ₄(σ) = deltaCChi 0 (q₀ σ)`** in `(ℤ/4)ˣ = G_0`. -/
theorem katoCycD4_eq (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (katoCycD 4 σ : FullGroup 0) = deltaCChi 0 (katoGBQ 0 σ) := by
  apply Units.ext
  rw [ZInQ.Contrib.K16KatoTwist.katoTw_chi_kappa 0 σ]
  symm
  refine modularCyclotomicCharacter.unique katoGTOmega (katoZetaRoot_spec 4).card_rootsOfUnity _
    (fun t ht => ?_)
  have ht4 : (t : katoGTOmega) ^ 2 ^ 2 = 1 := by
    have h2 := congrArg Units.val ((mem_rootsOfUnity 4 t).mp ht)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
    simpa using h2
  exact cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut _ katoGTOmega σ) (t : katoGTOmega) ht4

/-- **The same on the decomposition group**, for whatever embedding `katoLCQ2` uses. -/
theorem katoCycD4_iota (τ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    (katoCycD 4 (katoLCIota τ) : FullGroup 0) = deltaCChi 0 (katoLCQ2 0 τ) := by
  rw [katoCycD4_eq, katoLCQ2_eq_comp]

end Chars

section Crt

variable (N D' : ℕ) [NeZero N] [NeZero D'] (hN : N = 4 * D') (hodd : Odd D')

include hN

omit [NeZero N] [NeZero D'] in
theorem katoCrt_dvd4 : 4 ∣ N := hN ▸ dvd_mul_right 4 D'

omit [NeZero N] [NeZero D'] in
theorem katoCrt_dvdD : D' ∣ N := hN ▸ dvd_mul_left D' 4

/-- `u ↦ (u mod 4, u mod D′)`. -/
def katoCrtHom : (ZMod N)ˣ →* (ZMod 4)ˣ × (ZMod D')ˣ :=
  (ZMod.unitsMap (katoCrt_dvd4 N D' hN)).prod (ZMod.unitsMap (katoCrt_dvdD N D' hN))

omit [NeZero D'] in
include hodd in
theorem katoCrtHom_bijective : Function.Bijective (katoCrtHom N D' hN) := by
  subst hN
  have hcop : Nat.Coprime 4 D' := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hodd)
  let e := (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have he : ∀ u, katoCrtHom (4 * D') D' rfl u = e u := fun u => by
    have h1 : (RingHom.fst (ZMod 4) (ZMod D')).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_right 4 D') (ZMod 4) := RingHom.ext_zmod _ _
    have h2 : (RingHom.snd (ZMod 4) (ZMod D')).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_left D' 4) (ZMod D') := RingHom.ext_zmod _ _
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact (congrArg (fun f : ZMod (4 * D') →+* ZMod 4 => f u) h1).symm
    · exact (congrArg (fun f : ZMod (4 * D') →+* ZMod D' => f u) h2).symm
  have : (katoCrtHom (4 * D') D' rfl : (ZMod (4 * D'))ˣ → _) = e := funext he
  rw [this]
  exact e.bijective

include hodd

/-- **The Chinese-remainder identification** `(ℤ/4)ˣ × (ℤ/D′)ˣ ≃* (ℤ/N)ˣ`. -/
def katoCrtE : (ZMod 4)ˣ × (ZMod D')ˣ ≃* (ZMod N)ˣ :=
  (MulEquiv.ofBijective (katoCrtHom N D' hN) (katoCrtHom_bijective N D' hN hodd)).symm

omit [NeZero D'] in
theorem katoCrtE_hom (u : (ZMod N)ˣ) : katoCrtE N D' hN hodd (katoCrtHom N D' hN u) = u :=
  (MulEquiv.ofBijective (katoCrtHom N D' hN) (katoCrtHom_bijective N D' hN hodd)).symm_apply_apply u

/-- **`κ_N = E(κ₄, κ_{D′})`** (PROVED from `katoCycD_unitsMap`). -/
theorem katoCycD_crt (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoCycD N σ = katoCrtE N D' hN hodd (katoCycD 4 σ, katoCycD D' σ) := by
  rw [← katoCrtE_hom N D' hN hodd (katoCycD N σ)]
  congr 1
  exact Prod.ext (katoCycD_unitsMap _ σ) (katoCycD_unitsMap _ σ)

end Crt

section Coeff

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (N D' : ℕ) [NeZero N] [NeZero D'] (hN : N = 4 * D') (hodd : Odd D')

include hN hodd

/-- `[g] ↦ [E(c x, g)]`. -/
def katoLvl0Iota (x : katoTowG 0) : katoShapGR D' →ₗ[ℤ_[2]] katoShapGR N :=
  LinearMap.mulLeft ℤ_[2] (MonoidAlgebra.of ℤ_[2] _ (katoCrtE N D' hN hodd (deltaCChi 0 x, 1))) ∘ₗ
    (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2]
      ((katoCrtE N D' hN hodd).toMonoidHom.comp (MonoidHom.inr _ _))).toLinearMap

omit [NeZero D'] in
theorem katoLvl0Iota_single (x : katoTowG 0) (g : (ZMod D')ˣ) (r : ℤ_[2]) :
    katoLvl0Iota N D' hN hodd x (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (katoCrtE N D' hN hodd (deltaCChi 0 x, g)) r := by
  simp only [katoLvl0Iota, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, LinearMap.mulLeft_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, MonoidHom.coe_comp,
    Function.comp_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom, ← map_mul,
    Prod.mk_mul_mk, mul_one]

/-- `id ⊗ [g ↦ E(c x, g)]` on `T ⊗ ℤ₂[(ℤ/D′)ˣ]`. -/
def katoLvl0J (x : katoTowG 0) : katoShapT T D' →ₗ[ℤ_[2]] katoShapT T N :=
  TensorProduct.map LinearMap.id (katoLvl0Iota N D' hN hodd x)

/-- **Equivariance**: `J_y ∘ ρ_{D′}(σ) = ρ_N(σ) ∘ J_{y q₀(σ)}`. -/
theorem katoLvl0J_rho (y : katoTowG 0) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoLvl0J T N D' hN hodd y ∘ₗ katoShapRho T ρ D' σ =
      katoShapRho T ρ N σ ∘ₗ katoLvl0J T N D' hN hodd (y * katoGBQ 0 σ) := by
  refine TensorProduct.ext' fun v w => ?_
  change v |> fun v => _ = _
  simp only [LinearMap.comp_apply]
  change ρ σ v ⊗ₜ katoLvl0Iota N D' hN hodd y (katoShapGRMul D' (katoCycD D' σ)⁻¹ w) =
    ρ σ v ⊗ₜ katoShapGRMul N (katoCycD N σ)⁻¹ (katoLvl0Iota N D' hN hodd (y * katoGBQ 0 σ) w)
  congr 1
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single g r =>
    change katoLvl0Iota N D' hN hodd y (MonoidAlgebra.of ℤ_[2] _ (katoCycD D' σ)⁻¹ *
        MonoidAlgebra.single g r) = MonoidAlgebra.of ℤ_[2] _ (katoCycD N σ)⁻¹ *
      katoLvl0Iota N D' hN hodd (y * katoGBQ 0 σ) (MonoidAlgebra.single g r)
    rw [katoLvl0Iota_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      katoLvl0Iota_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      katoCycD_crt N D' hN hodd σ, ← (katoCrtE N D' hN hodd).map_inv,
      ← (katoCrtE N D' hN hodd).map_mul]
    congr 2
    refine Prod.ext ?_ rfl
    change deltaCChi 0 y = (katoCycD 4 σ)⁻¹ * deltaCChi 0 (y * katoGBQ 0 σ)
    rw [map_mul, show (katoCycD 4 σ : (ZMod 4)ˣ) = deltaCChi 0 (katoGBQ 0 σ) from katoCycD4_eq σ,
      mul_comm (deltaCChi 0 y), ← mul_assoc, inv_mul_cancel, one_mul]

/-- `J_x` on `·/2^m`. -/
def katoLvl0JQ (x : katoTowG 0) (m : ℕ) :
    katoNATLevel (katoShapT T D') (katoShapRho T ρ D') m →+
      katoNATLevel (katoShapT T N) (katoShapRho T ρ N) m :=
  ((katoNATPow (katoShapT T D') m).mapQ (katoNATPow (katoShapT T N) m)
    (katoLvl0J T N D' hN hodd x) (katoNATPow_map_le _ m)).toAddMonoidHom

theorem katoLvl0JQ_mk (x : katoTowG 0) (m : ℕ) (t : katoShapT T D') :
    katoLvl0JQ T ρ N D' hN hodd x m (katoNATMk _ (katoShapRho T ρ D') m t) =
      katoNATMk _ (katoShapRho T ρ N) m (katoLvl0J T N D' hN hodd x t) :=
  rfl

theorem katoLvl0JQ_smul (y : katoTowG 0) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (m : ℕ)
    (z : katoNATLevel (katoShapT T D') (katoShapRho T ρ D') m) :
    katoLvl0JQ T ρ N D' hN hodd y m (σ • z) = σ • katoLvl0JQ T ρ N D' hN hodd (y * katoGBQ 0 σ) m z := by
  obtain ⟨t, rfl⟩ := katoNATMk_surjective _ _ m z
  rw [katoNATLevel_smul_mk, katoLvl0JQ_mk, katoLvl0JQ_mk, katoNATLevel_smul_mk]
  exact congrArg (katoNATMk _ _ m) (LinearMap.congr_fun (katoLvl0J_rho T ρ N D' hN hodd y σ) t)

variable (hc : KatoContinuous T ρ)

/-- **The CRT coefficient map at level `0`**:
`(T ⊗ ℤ₂[(ℤ/D′)ˣ]/2^m) ⊗ ℤ[G_0] ⟶ T ⊗ ℤ₂[(ℤ/N)ˣ]/2^m`, `f ↦ Σ_x J_x(f x)`. -/
def katoLvl0Phi (m : ℕ) :
    (galCoindTensor (katoGBQ 0) (katoGBQ_continuous 0)).obj
        (katoNATA (katoShapT T D') (katoShapRho T ρ D') (katoShapCont D' hc) m) ⟶
      katoNATA (katoShapT T N) (katoShapRho T ρ N) (katoShapCont N hc) m :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun f => ∑ x : katoTowG 0, katoLvl0JQ T ρ N D' hN hodd x m (f x))
        (fun f g => by
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => map_add _ _ _))
      comm := fun σ => by
        ext f
        change (∑ x : katoTowG 0, katoLvl0JQ T ρ N D' hN hodd x m (σ • f (x * katoGBQ 0 σ))) =
          σ • ∑ x : katoTowG 0, katoLvl0JQ T ρ N D' hN hodd x m (f x)
        rw [Finset.smul_sum]
        exact Fintype.sum_equiv (Equiv.mulRight (katoGBQ 0 σ)) _ _ fun x =>
          katoLvl0JQ_smul T ρ N D' hN hodd x σ m _ }

theorem katoLvl0Phi_apply (m : ℕ)
    (f : katoTowG 0 → katoNATLevel (katoShapT T D') (katoShapRho T ρ D') m) :
    (katoLvl0Phi T ρ N D' hN hodd hc m).hom.hom.hom f =
      ∑ x : katoTowG 0, katoLvl0JQ T ρ N D' hN hodd x m (f x) :=
  rfl

/-- **Compatibility with the transitions in `m`.** -/
theorem katoLvl0Phi_tm (m : ℕ) :
    katoLvl0Phi T ρ N D' hN hodd hc (m + 1) ≫
        katoNATτ (katoShapT T N) (katoShapRho T ρ N) (katoShapCont N hc) m =
      (galCoindTensor (katoGBQ 0) (katoGBQ_continuous 0)).map
          (katoNATτ (katoShapT T D') (katoShapRho T ρ D') (katoShapCont D' hc) m) ≫
        katoLvl0Phi T ρ N D' hN hodd hc m := by
  ext f
  change katoNATLevelRed _ _ m (∑ x : katoTowG 0, katoLvl0JQ T ρ N D' hN hodd x (m + 1) (f x)) =
    ∑ x : katoTowG 0, katoLvl0JQ T ρ N D' hN hodd x m (katoNATLevelRed _ _ m (f x))
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨t, ht⟩ := katoNATMk_surjective _ _ (m + 1) (f x)
  rw [← ht]
  rfl

end Coeff

section LocTm

variable (q : ℕ) {A A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  {t : ∀ m, A (m + 1) ⟶ A m} {t' : ∀ m, A' (m + 1) ⟶ A' m}

/-- **Local descent along a family compatible with the transitions is compatible in `m`.** -/
theorem katoLocDescG_tm (n : ℕ)
    (φ : ∀ m, (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ A' m)
    (hφ : ∀ m, φ (m + 1) ≫ t' m = (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (t m) ≫ φ m)
    (m : ℕ) (y : katoKLLevel q (katoR1B A) n (m + 1)) :
    katoLocLayerT q A' t' m (katoLocDescG q A n (m + 1) (katoResCoeff n (m + 1) (φ (m + 1))) y) =
      katoLocDescG q A n m (katoResCoeff n m (φ m)) (katoKLTm q (katoR1B A) (katoR1u A t) n m y) := by
  have h1 := congrArg (fun F => F.hom y) (katoKLPsiIso_naturality q n (katoR1u A t m))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h1
  have hnat := (katoLCResTensorIsoOf (katoLCQ2 n) (katoLCQ2_continuous n) (katoGBQ n)
    (katoGBQ_continuous n) (katoLCQ2_eq_comp n)).hom.naturality (t m)
  have hsq : katoResCoeff n (m + 1) (φ (m + 1)) ≫ katoLCResDecomp.map (t' m) =
      (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (katoR1u A t m) ≫
        katoResCoeff n m (φ m) := by
    rw [katoResCoeff, katoResCoeff, Category.assoc, ← Functor.map_comp, hφ m, Functor.map_comp,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ katoLCResDecomp.map (φ m)) hnat.symm
  simp only [katoLocDescG, katoLocLayerT, katoKLTm, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply]
  rw [h1]
  have h3 := congrArg (fun F => ((katoKLHq q).map F).hom
    ((katoKLPsiIso q n (katoR1B A (m + 1))).hom y)) hsq
  simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply] at h3
  exact h3

end LocTm

section Data

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- The CRT coefficient maps for the lattice `L`, from level `D′` (with `G_0`) to level `N`. -/
abbrev katoLvl0PhiL (L : KatoLattice W) (D' N : ℕ+) (hN : (N : ℕ) = 4 * D') (hodd : Odd (D' : ℕ))
    (m : ℕ) :=
  katoLvl0Phi L.L (katoL1Rep W L) N D' hN hodd (katoL1Cont L) m

/-- The layer-`m` local class at level `N` of a level-`D′` tower element. -/
def katoLvl0Layer (L : KatoLattice W) (D' N : ℕ+) (hN : (N : ℕ) = 4 * D') (hodd : Odd (D' : ℕ))
    (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) (m : ℕ) :
    katoLocLayer 1 (katoLA L N) m :=
  katoLocDescG 1 (katoLA L D') 0 m (katoResCoeff 0 m (katoLvl0PhiL L D' N hN hodd m))
    ((katoR1LocGen M 1 (katoLt L D') (katoLA_tors L D') z :
      katoKLH 1 (katoR1B (katoLA L D')) (katoR1u (katoLA L D') (katoLt L D'))).1 0 m)

/-- **Each layer is `loc₂` of the CRT-transported level-`0` global class.** -/
theorem katoLvl0Layer_eq (L : KatoLattice W) (D' N : ℕ+) (hN : (N : ℕ) = 4 * D')
    (hodd : Odd (D' : ℕ)) (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) (m : ℕ) :
    katoLvl0Layer L D' N hN hodd z m = (katoLocRes2 M 1 (katoLA L N m)).hom
      (katoGlobDescG M 1 0 m (katoLvl0PhiL L D' N hN hodd m)
        ((z : katoKOH M 1 (katoLA L D') (katoLt L D')).1 0 m)) :=
  katoLocDescG_level' M 1 0 m _ _

theorem katoLvl0Layer_tm (L : KatoLattice W) (D' N : ℕ+) (hN : (N : ℕ) = 4 * D')
    (hodd : Odd (D' : ℕ)) (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) (m : ℕ) :
    katoLocLayerT 1 (katoLA L N) (katoLt L N) m (katoLvl0Layer L D' N hN hodd z (m + 1)) =
      katoLvl0Layer L D' N hN hodd z m := by
  rw [katoLvl0Layer, katoLocDescG_tm 1 0 (katoLvl0PhiL L D' N hN hodd)
    (katoLvl0Phi_tm L.L (katoL1Rep W L) N D' hN hodd (katoL1Cont L))]
  exact congrArg _ (((katoR1LocGen M 1 (katoLt L D') (katoLA_tors L D') z :
    katoKLH 1 (katoR1B (katoLA L D')) (katoR1u (katoLA L D') (katoLt L D'))).2 0 m).2)

/-- **The localization of Kato's `z_{4D′}`** (the level-`0` component of a level-`D′` tower),
in the native `H¹(ℚ(ζ_N) ⊗ ℚ₂, V(f)(1)) = katoH1locNatL L N` (`N = 4D′`). -/
def katoLvl0Lim (L : KatoLattice W) (D' N : ℕ+) (hN : (N : ℕ) = 4 * D') (hodd : Odd (D' : ℕ))
    (z : katoNAHMod M 1 (katoLt L D') (katoLA_tors L D')) : katoH1locNatL L N :=
  (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] (⟨fun m => katoLvl0Layer L D' N hN hodd z m,
    fun m => katoLvl0Layer_tm L D' N hN hodd z m⟩ :
      katoLocLim 1 (katoLA L N) (katoLt L N) (katoLA_tors L N))

/-- `(Nat.toPNat' (4 * D′) : ℕ) = 4 * D′`. -/
theorem katoToPNat'_four (D' : ℕ+) : ((Nat.toPNat' (4 * (D' : ℕ)) : ℕ+) : ℕ) = 4 * D' := by
  rw [Nat.toPNat'_coe]
  split_ifs with h
  · rfl
  · exact absurd (by positivity) h

/-- **`katoZlocLvlLim Z D′ hodd`**: the localization of Kato's `z_{4D′}` for `Z : KatoZetaData`. -/
def katoZlocLvlLim (Z : KatoZetaData W M) (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    katoH1locNatL Z.L (Nat.toPNat' (4 * (D' : ℕ))) :=
  katoLvl0Lim Z.L D' _ (katoToPNat'_four D') hodd (Z.z D')

/-- **`Z.zlocLvlAt D′ hodd`** on the native node, indexed like `zlocAt`/`expStarF`. -/
def KatoZetaDataLoc.zlocLvlAt (Z : KatoZetaDataLoc W M Pd) (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    katoH1locNatL Z.L (Nat.toPNat' (4 * (D' : ℕ))) :=
  katoLvl0Lim Z.L D' _ (katoToPNat'_four D') hodd (Z.z D')

theorem KatoZetaDataLoc.zlocLvlAt_eq (Z : KatoZetaDataLoc W M Pd) (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    Z.zlocLvlAt D' hodd = (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] (⟨fun m => katoLvl0Layer Z.L D' _
      (katoToPNat'_four D') hodd (Z.z D') m, fun m => katoLvl0Layer_tm Z.L D' _
        (katoToPNat'_four D') hodd (Z.z D') m⟩ :
      katoLocLim 1 (katoLA Z.L _) (katoLt Z.L _) (katoLA_tors Z.L _)) :=
  rfl

theorem KatoZetaDataLoc.zlocLvlAt_toZetaDataWith (Z : KatoZetaDataLoc W M Pd) (zl : Z.ZlocCoord)
    (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    katoZlocLvlLim (Z.toZetaDataWith zl) D' hodd = Z.zlocLvlAt D' hodd :=
  rfl

end Data

end ZInQ.Manuscript.RC.KatoSupport

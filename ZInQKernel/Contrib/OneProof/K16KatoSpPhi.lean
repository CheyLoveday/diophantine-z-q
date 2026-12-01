import ZInQKernel.Contrib.OneProof.K16KatoSpAct

/-!
# The level-`n` untwisting map `Φ_n`

For `F : KatoChiFac χ` and `n ≥ 1`, write `m = D · 2^{n+2}`, `P = Nat.toPNat' m`, and
`χ_P(a) = ψ(a mod D) · ψ₂(a mod 8)` on `(ℤ/P)ˣ`, so that `χ = χ_P ∘ κ_P` (`katoSpChi_spec`).

* `katoTateProj L : T₂E' → L(1)`, `t ↦ 2^{c'} e(1 ⊗ t)`; equivariant, and `ι ∘ katoTateProj = 2^{cE+c'}`
  (`katoTateIncl_tateProj`).
* **`katoSpPhi … k`**: `(T₂E'(χ)/2^k) ⊗ ℤ[G_n] ⟶ L(1) ⊗ ℤ₂[(ℤ/P)ˣ] / 2^k`,
  `f ↦ Σ_a χ_P(a) · (κ'(f(x_a)) ⊗ [a])`, `x_a = c_n⁻¹(a mod 2^{n+2})`: a morphism of discrete
  modules (equivariance PROVED), compatible with the transitions (`katoSpPhi_tm`).
* **`katoSpPhi_translate`** (PROVED): `Φ_n ∘ T_{σ_γ⁻¹} = ψ₂(γ mod 8) · [c_γ] ∘ Φ_n`, where
  `T_δ f = f(δ ·)` (`galCoindTensorTranslate`) and `c_γ = katoUnitsCast m (katoCrtUnit … γ)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

/-- `κ_{2^{n+2}} = c_n ∘ q_n`. -/
theorem katoCycDn_eq (n : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (katoCycD (2 ^ (n + 2)) σ : FullGroup n) = deltaCChi n (katoGBQ n σ) := by
  apply Units.ext
  rw [ZInQ.Contrib.K16KatoTwist.katoTw_chi_kappa n σ]
  symm
  refine modularCyclotomicCharacter.unique katoGTOmega
    (katoZetaRoot_spec (2 ^ (n + 2))).card_rootsOfUnity _ (fun t ht => ?_)
  have htn : (t : katoGTOmega) ^ 2 ^ (n + 2) = 1 := by
    have h2 := congrArg Units.val ((mem_rootsOfUnity (2 ^ (n + 2)) t).mp ht)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
    exact h2
  exact cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut _ katoGTOmega σ) (t : katoGTOmega) htn

section Proj

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} (L : KatoLattice W)

/-- `T₂E' → L(1)`, `t ↦ 2^{c'} e(1 ⊗ t)`. -/
def katoTateProj : ellTate E' katoGTOmega →ₗ[ℤ_[2]] L.L :=
  LinearMap.codRestrict L.L (((2 : ℤ_[2]) ^ katoLatIdx' L) • katoTateMap W)
    (fun t => katoLatIdx'_spec L _ ⟨t, rfl⟩)

theorem katoTateIncl_injective : Function.Injective (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L)) := by
  intro v w h
  have h1 := congrArg (katoTateMap W) h
  rw [katoTateMap_katoTateIncl, katoTateMap_katoTateIncl] at h1
  have key : ∀ x : W.V, (2 : ℤ_[2]) ^ katoLatIdx L • x = ((2 : ℚ_[2]) ^ katoLatIdx L) • x := fun x =>
    (algebraMap_smul ℚ_[2] ((2 : ℤ_[2]) ^ katoLatIdx L) x).symm.trans (by rw [map_pow, map_ofNat])
  rw [key, key] at h1
  exact Subtype.ext (smul_right_injective W.V (pow_ne_zero _ two_ne_zero) h1)

/-- `ι ∘ katoTateProj = 2^{cE + c'}`. -/
theorem katoTateIncl_tateProj (t : ellTate E' katoGTOmega) :
    katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L) (katoTateProj L t) =
      ((2 : ℤ_[2]) ^ (katoLatIdx L + katoLatIdx' L)) • t := by
  apply katoTateMap_injective W
  rw [katoTateMap_katoTateIncl, map_smul]
  change (2 : ℤ_[2]) ^ katoLatIdx L • ((2 : ℤ_[2]) ^ katoLatIdx' L • katoTateMap W t) = _
  rw [smul_smul, ← pow_add]

/-- `katoTateProj` is equivariant (`T₂E' → L(1)`). -/
theorem katoTateProj_equivariant (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E' katoGTOmega) :
    katoTateProj L (ellTateRep E' katoGTOmega σ t) = katoL1Rep W L σ (katoTateProj L t) := by
  apply katoTateIncl_injective L
  rw [katoTateIncl_equivariant, katoTateIncl_tateProj, katoTateIncl_tateProj, map_smul]

end Proj

section Phi

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} (L : KatoLattice W)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ} (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (F : KatoChiFac χ) (n : ℕ) (hn : 1 ≤ n)

/-- `m = D · 2^{n+2}`. -/
abbrev katoSpM : ℕ := (F.D : ℕ) * 2 ^ (n + 2)

/-- `P = Nat.toPNat' m`. -/
abbrev katoSpP : ℕ+ := Nat.toPNat' (katoSpM F n)

theorem katoSpP_eq : ((katoSpP F n : ℕ+) : ℕ) = katoSpM F n := katoToPNat_eq _

theorem katoSpP_dvd2 : 2 ^ (n + 2) ∣ ((katoSpP F n : ℕ+) : ℕ) := by
  rw [katoSpP_eq]; exact Dvd.intro_left _ rfl

theorem katoSpP_dvdD : (F.D : ℕ) ∣ ((katoSpP F n : ℕ+) : ℕ) := by
  rw [katoSpP_eq]; exact Dvd.intro _ rfl

include hn in
theorem katoSpP_dvd8 : 8 ∣ ((katoSpP F n : ℕ+) : ℕ) :=
  (show 8 ∣ 2 ^ (n + 2) from by
    rw [show 8 = 2 ^ 3 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)).trans (katoSpP_dvd2 F n)

/-- `χ_P(a) = ψ(a mod D) · ψ₂(a mod 8)`. -/
def katoSpChi : (ZMod (katoSpP F n : ℕ))ˣ →* ℤˣ :=
  F.ψ.comp (ZMod.unitsMap (katoSpP_dvdD F n)) * F.ψ₂.comp (ZMod.unitsMap (katoSpP_dvd8 F n hn))

/-- **`χ = χ_P ∘ κ_P`.** -/
theorem katoSpChi_spec (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    χ σ = katoSpChi F n hn (katoCycD (katoSpP F n : ℕ) σ) := by
  rw [F.hfac σ, katoSpChi, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    katoCycD_unitsMap, katoCycD_unitsMap, katoDyChar, MonoidHom.comp_apply]
  rfl

/-- `x_a = c_n⁻¹(a mod 2^{n+2})`. -/
def katoSpX (a : (ZMod (katoSpP F n : ℕ))ˣ) : katoTowG n :=
  (deltaCChi n).symm (ZMod.unitsMap (katoSpP_dvd2 F n) a)

theorem katoSpX_mul (a : (ZMod (katoSpP F n : ℕ))ˣ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoSpX F n a * katoGBQ n σ = katoSpX F n (a * katoCycD (katoSpP F n : ℕ) σ) := by
  apply (deltaCChi n).injective
  rw [katoSpX, katoSpX, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_mul,
    katoCycD_unitsMap, katoCycDn_eq]

theorem katoSpX_translate (a : (ZMod (katoSpP F n : ℕ))ˣ) (δ : katoTowG n) (c : (ZMod (katoSpP F n : ℕ))ˣ)
    (hc : ZMod.unitsMap (katoSpP_dvd2 F n) c = deltaCChi n δ) :
    δ * katoSpX F n a = katoSpX F n (c * a) := by
  apply (deltaCChi n).injective
  rw [katoSpX, katoSpX, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_mul, hc]

/-- `t ↦ κ'(t) ⊗ [a]`. -/
def katoSpLam (a : (ZMod (katoSpP F n : ℕ))ˣ) :
    ellTate E' katoGTOmega →ₗ[ℤ_[2]] katoShapT L.L (katoSpP F n : ℕ) :=
  (TensorProduct.mk ℤ_[2] L.L (katoShapGR (katoSpP F n : ℕ))).flip
    (MonoidAlgebra.single a 1) ∘ₗ katoTateProj L

theorem katoSpLam_apply (a : (ZMod (katoSpP F n : ℕ))ˣ) (t : ellTate E' katoGTOmega) :
    katoSpLam L F n a t = katoTateProj L t ⊗ₜ MonoidAlgebra.single a 1 :=
  rfl

/-- **The key identity**: `λ_a(ρ_χ(σ) t) = χ(σ) · ρ_P(σ)(λ_{a κ_P(σ)} t)`. -/
theorem katoSpLam_rho (a : (ZMod (katoSpP F n : ℕ))ˣ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (t : ellTate E' katoGTOmega) :
    katoSpLam L F n a (katoRTTwistRep E' χ σ t) =
      ((χ σ : ℤˣ) : ℤ) • katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ) σ
        (katoSpLam L F n (a * katoCycD (katoSpP F n : ℕ) σ) t) := by
  rw [katoSpLam_apply, katoSpLam_apply, katoRTTwistRep_apply, map_smul, katoShapRho_tmul,
    ← katoTateProj_equivariant, katoShapGRMul_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, one_mul, mul_comm a, ← mul_assoc, inv_mul_cancel, one_mul,
    ← TensorProduct.smul_tmul']
  exact Int.cast_smul_eq_zsmul ℤ_[2] (M := katoShapT L.L (katoSpP F n : ℕ)) _ _

/-- `λ_a` on `·/2^k`. -/
def katoSpQ (a : (ZMod (katoSpP F n : ℕ))ˣ) (k : ℕ) :
    katoNATLevel (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) k →+
      katoNATLevel (katoShapT L.L (katoSpP F n : ℕ)) (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ)) k :=
  ((katoNATPow (ellTate E' katoGTOmega) k).mapQ (katoNATPow (katoShapT L.L (katoSpP F n : ℕ)) k)
    (katoSpLam L F n a) (katoNATPow_map_le _ k)).toAddMonoidHom

theorem katoSpQ_mk (a : (ZMod (katoSpP F n : ℕ))ˣ) (k : ℕ) (t : ellTate E' katoGTOmega) :
    katoSpQ L F n a k (katoNATMk _ (katoRTTwistRep E' χ) k t) =
      katoNATMk _ (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ)) k (katoSpLam L F n a t) :=
  rfl

theorem katoSpQ_smul (a : (ZMod (katoSpP F n : ℕ))ˣ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (k : ℕ)
    (z : katoNATLevel (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) k) :
    katoSpQ L F n a k (σ • z) =
      ((χ σ : ℤˣ) : ℤ) • (σ • katoSpQ L F n (a * katoCycD (katoSpP F n : ℕ) σ) k z) := by
  obtain ⟨t, rfl⟩ := katoNATMk_surjective _ _ k z
  rw [katoNATLevel_smul_mk, katoSpQ_mk, katoSpQ_mk, katoNATLevel_smul_mk, katoSpLam_rho]
  exact map_zsmul ((katoNATPow (katoShapT L.L (katoSpP F n : ℕ)) k).mkQ) _ _

variable {L} in
/-- **`Φ_n` on `·/2^k`** (from the `T₂E'(χ)` tower). -/
def katoSpPhi (k : ℕ) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj
        (katoNATA (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) k) ⟶
      katoLA L (katoSpP F n) k :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun f => ∑ a : (ZMod (katoSpP F n : ℕ))ˣ,
          ((katoSpChi F n hn a : ℤˣ) : ℤ) • katoSpQ L F n a k (f (katoSpX F n a)))
        (fun f g => by
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ =>
            (congrArg (((katoSpChi F n hn a : ℤˣ) : ℤ) • ·) ((katoSpQ L F n a k).map_add _ _)).trans
              (smul_add _ _ _)))
      comm := fun σ => by
        ext f
        change (∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) •
            katoSpQ L F n a k (σ • f (katoSpX F n a * katoGBQ n σ))) =
          σ • ∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) •
            katoSpQ L F n a k (f (katoSpX F n a))
        rw [Finset.smul_sum]
        refine Fintype.sum_equiv (Equiv.mulRight (katoCycD (katoSpP F n : ℕ) σ)) _ _ fun a => ?_
        have h := katoSpQ_smul L F n a σ k (f (katoSpX F n (a * katoCycD (katoSpP F n : ℕ) σ)))
        rw [katoSpChi_spec F n hn σ] at h
        rw [katoSpX_mul, Equiv.coe_mulRight]
        erw [h]
        rw [smul_smul, ← Units.val_mul, ← map_mul]
        exact smul_comm _ _ _ }

variable {L} in
theorem katoSpPhi_apply (k : ℕ)
    (f : katoTowG n → katoNATLevel (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) k) :
    (katoSpPhi hχ F n hn k (L := L)).hom.hom.hom f =
      ∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) • katoSpQ L F n a k (f (katoSpX F n a)) :=
  rfl

variable {L} in
/-- **Compatibility with the transitions in `k`.** -/
theorem katoSpPhi_tm (k : ℕ) :
    katoSpPhi hχ F n hn (k + 1) (L := L) ≫ katoLt L (katoSpP F n) k =
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
          (katoNATτ (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) k) ≫
        katoSpPhi hχ F n hn k := by
  ext f
  change katoNATLevelRed _ _ k (∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) •
      katoSpQ L F n a (k + 1) (f (katoSpX F n a))) =
    ∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) •
      katoSpQ L F n a k (katoNATLevelRed _ _ k (f (katoSpX F n a)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul]
  obtain ⟨t, ht⟩ := katoNATMk_surjective _ _ (k + 1) (f (katoSpX F n a))
  rw [← ht]
  rfl

/-- `[c] ∘ λ_b = λ_{c b}` on `·/2^k`. -/
theorem katoSpQ_mul (c b : (ZMod (katoSpP F n : ℕ))ˣ) (k : ℕ)
    (z : katoNATLevel (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) k) :
    (katoLAMul L (katoSpP F n) c k).hom.hom.hom (katoSpQ L F n b k z) = katoSpQ L F n (c * b) k z := by
  obtain ⟨t, rfl⟩ := katoNATMk_surjective _ _ k z
  change katoNATMk _ (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ)) k
      (katoShapMulG L.L (katoSpP F n : ℕ) c (katoSpLam L F n b t)) =
    katoNATMk _ (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ)) k (katoSpLam L F n (c * b) t)
  rw [katoSpLam_apply, katoSpLam_apply, katoShapMulG_tmul, katoShapGRMul_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, one_mul]

/-- `χ_P(c_γ) = ψ₂(γ mod 8)`. -/
theorem katoSpChi_crt (γ : FullGroup n) :
    katoSpChi F n hn (katoUnitsCast (katoSpM F n) (katoCrtUnit F.D F.hodd n γ)) =
      F.ψ₂ (katoKOGroupRed hn γ) := by
  rw [katoSpChi, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    katoUnitsCast_unitsMap _ (Dvd.intro _ rfl) (katoSpP_dvdD F n), katoCrtUnit_odd, map_one, one_mul]
  congr 1
  have h8m : 8 ∣ katoSpM F n := (show 8 ∣ 2 ^ (n + 2) from by
    rw [show 8 = 2 ^ 3 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)).trans (Dvd.intro_left _ rfl)
  rw [katoUnitsCast_unitsMap _ h8m (katoSpP_dvd8 F n hn)]
  apply Units.ext
  conv_rhs => rw [← katoCrtUnit_two F.D F.hodd n γ]
  change ZMod.castHom h8m (ZMod 8) ((katoCrtUnit F.D F.hodd n γ : (ZMod (katoSpM F n))ˣ) : ZMod (katoSpM F n)) =
    ZMod.castHom (katoKO_dvd_group hn) (ZMod (2 ^ (1 + 2)))
      (ZMod.castHom (Dvd.intro_left _ rfl : 2 ^ (n + 2) ∣ katoSpM F n) (ZMod (2 ^ (n + 2)))
        ((katoCrtUnit F.D F.hodd n γ : (ZMod (katoSpM F n))ˣ) : ZMod (katoSpM F n)))
  rw [← RingHom.comp_apply]
  exact RingHom.congr_fun (RingHom.ext_zmod _ _) _

variable {L} in
/-- **`Φ_n ∘ T_{σ_γ⁻¹} = ψ₂(γ mod 8) · [c_γ] ∘ Φ_n`.** -/
theorem katoSpPhi_translate (γ : FullGroup n) (k : ℕ) :
    (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) ((deltaCChi n).symm γ)⁻¹).app
        (katoNATA (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) k) ≫
      katoSpPhi hχ F n hn k (L := L) =
    katoSpPhi hχ F n hn k ≫
      (((F.ψ₂ (katoKOGroupRed hn γ) : ℤˣ) : ℤ) •
        katoLAMul L (katoSpP F n) (katoUnitsCast (katoSpM F n) (katoCrtUnit F.D F.hodd n γ)) k) := by
  set c := katoUnitsCast (katoSpM F n) (katoCrtUnit F.D F.hodd n γ)
  have hc : ZMod.unitsMap (katoSpP_dvd2 F n) c⁻¹ = deltaCChi n ((deltaCChi n).symm γ)⁻¹ := by
    rw [map_inv, map_inv, MulEquiv.apply_symm_apply,
      katoUnitsCast_unitsMap _ (Dvd.intro_left _ rfl) (katoSpP_dvd2 F n), katoCrtUnit_two]
  ext f
  change (∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) •
      katoSpQ L F n a k (f (((deltaCChi n).symm γ)⁻¹ * katoSpX F n a))) =
    ((F.ψ₂ (katoKOGroupRed hn γ) : ℤˣ) : ℤ) • (katoLAMul L (katoSpP F n) c k).hom.hom.hom
      (∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) • katoSpQ L F n a k (f (katoSpX F n a)))
  erw [map_sum]
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun a => ?_
  rw [katoSpX_translate F n a _ c⁻¹ hc, Equiv.coe_mulLeft]
  erw [map_zsmul]
  beta_reduce
  erw [katoSpQ_mul]
  rw [mul_inv_cancel_left]
  erw [smul_smul]
  rw [← katoSpChi_crt F n hn γ, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  rfl

end Phi

end ZInQ.Manuscript.RC.KatoSupport

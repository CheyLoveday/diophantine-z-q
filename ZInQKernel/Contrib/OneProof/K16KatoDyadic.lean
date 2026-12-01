import ZInQKernel.Contrib.OneProof.K16KatoPsiH
import ZInQKernel.Contrib.OneProof.K16KatoZDE1
import ZInQKernel.Contrib.OneProof.K16KatoE1Ell

/-! # The dyadic part of `χ_x`: characters through `(ℤ/8)ˣ` and the twist `τ_ψ` on Euler factors

* `katoCycD8_eq`: `κ_8(σ) = deltaCChi 1 (q_1 σ)` (both are `κ(σ) mod 8`), so a character
  `ψ₂ ∘ κ_8` is lane (a)'s `ψ` with `ψb = ψ₂` (`katoDyChar`, `katoDyChar_spec`).
* `katoDyPsi`, `katoZDDyNat`, `katoZDE1_dyNat`, `katoZDDyMj`, `katoZDE1_dyMj`, `katoZDE1_dyHE1`:
  (E.1) and the receiver's `hE1` for `χ = χ_odd · ψ₂ ∘ κ_8` through lane (a)'s `katoPsiTwH`.
* `katoPsiTau_algebraMap`, `katoPsiTau_fullFrobUnit_inv`: `τ_ψ` fixes `ℤ₂` and sends
  `[q]⁻¹ ↦ ψ₂(q mod 8) [q]⁻¹`; `katoPsiTau_eulerFull`:
  `τ_ψ(katoEulerFull a c q) = katoEulerFull a (c ψ₂(q)) q`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.K16KatoTwist

section Chars

/-- **`κ_8(σ) = deltaCChi 1 (q_1 σ)`** in `(ℤ/8)ˣ = G_1`. -/
theorem katoCycD8_eq (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (katoCycD 8 σ : FullGroup 1) = deltaCChi 1 (katoGBQ 1 σ) := by
  apply Units.ext
  rw [katoTw_chi_kappa 1 σ]
  symm
  refine modularCyclotomicCharacter.unique katoGTOmega (katoZetaRoot_spec 8).card_rootsOfUnity _
    (fun t ht => ?_)
  have ht8 : (t : katoGTOmega) ^ 2 ^ 3 = 1 := by
    have h2 := congrArg Units.val ((mem_rootsOfUnity 8 t).mp ht)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
    simpa using h2
  exact cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut _ katoGTOmega σ) (t : katoGTOmega) ht8

/-- The dyadic character `σ ↦ ψ₂(κ(σ) mod 8)`. -/
def katoDyChar (ψ₂ : FullGroup 1 →* ℤˣ) : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ :=
  ψ₂.comp (katoCycD 8)

theorem katoDyChar_spec (ψ₂ : FullGroup 1 →* ℤˣ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoDyChar ψ₂ σ = ψ₂ (deltaCChi 1 (katoGBQ 1 σ)) := by
  rw [katoDyChar, MonoidHom.comp_apply, ← katoCycD8_eq]

theorem isOpen_ker_katoDyChar (ψ₂ : FullGroup 1 →* ℤˣ) :
    IsOpen ((katoDyChar ψ₂).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  Subgroup.isOpen_mono (fun σ hσ => by
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [katoDyChar, MonoidHom.comp_apply, hσ, map_one]) (isOpen_ker_katoCycD 8)

end Chars

section Tau

variable (ψb : FullGroup 1 →* ℤˣ)

theorem katoPsiTau_algebraMap (a : ℤ_[2]) :
    katoPsiTau ψb (algebraMap ℤ_[2] fullIwasawaRing a) = algebraMap ℤ_[2] fullIwasawaRing a := by
  apply Subtype.ext
  funext k
  change seqRingLimProj fullTransition k (katoPsiTau ψb (algebraMap ℤ_[2] fullIwasawaRing a)) =
    seqRingLimProj fullTransition k (algebraMap ℤ_[2] fullIwasawaRing a)
  rw [katoPsiTau_proj]
  change katoTwistBy (katoPsiNu ψb k k) (((algebraMap ℤ_[2] fullIwasawaRing a : fullIwasawaRing) :
      ∀ n, fullLevel n) k) = ((algebraMap ℤ_[2] fullIwasawaRing a : fullIwasawaRing) : ∀ n, fullLevel n) k
  rw [algebraMap_fullIwasawaRing_apply_coe, katoTwistBy_single, map_one, mul_one]

theorem katoGroupRed_fullUnitOf (q : ℕ) (hq : Odd q) (k : ℕ) (hk : 1 ≤ k) :
    katoKOGroupRed hk (fullUnitOf q hq k) = fullUnitOf q hq 1 := by
  apply Units.ext
  change ZMod.castHom _ (ZMod (2 ^ (1 + 2))) ((fullUnitOf q hq k : FullGroup k) : ZMod (2 ^ (k + 2))) = _
  rw [coe_fullUnitOf, coe_fullUnitOf, map_natCast]

/-- **`τ_ψ([q]⁻¹) = ψ₂(q mod 8) [q]⁻¹`.** -/
theorem katoPsiTau_fullFrobUnit_inv (q : ℕ) (hq : Odd q) :
    katoPsiTau ψb (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) =
      algebraMap ℤ_[2] fullIwasawaRing (((ψb (fullUnitOf q hq 1) : ℤˣ) : ℤ) : ℤ_[2]) *
        (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) := by
  apply Subtype.ext
  funext k
  change seqRingLimProj fullTransition k (katoPsiTau ψb _) =
    seqRingLimProj fullTransition k (algebraMap ℤ_[2] fullIwasawaRing _ *
      (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing))
  rw [katoPsiTau_proj, map_mul]
  change katoTwistBy (katoPsiNu ψb k k) (MonoidAlgebra.single (fullUnitOf q hq k)⁻¹ 1) =
    ((algebraMap ℤ_[2] fullIwasawaRing _ : fullIwasawaRing) : ∀ n, fullLevel n) k *
      MonoidAlgebra.single (fullUnitOf q hq k)⁻¹ 1
  rw [algebraMap_fullIwasawaRing_apply_coe, katoTwistBy_single, MonoidAlgebra.single_mul_single,
    one_mul, one_mul, mul_one, katoPsiNu_apply, map_intCast]
  rcases k with _ | k
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by norm_num)
    congr 1
    exact Subsingleton.elim _ _
  · rw [katoPsiC_inv, katoPsiC_succ, katoGroupRed_fullUnitOf]

/-- **`τ_ψ` on the Euler factor**: `c ↦ c ψ₂(q mod 8)`. -/
theorem katoPsiTau_eulerFull (a : ℤ) (c : ℤ_[2]) (q : ℕ) (hq : Odd q) :
    katoPsiTau ψb (katoEulerFull a c q hq) =
      katoEulerFull a (c * (((ψb (fullUnitOf q hq 1) : ℤˣ) : ℤ) : ℤ_[2])) q hq := by
  set s := algebraMap ℤ_[2] fullIwasawaRing (((ψb (fullUnitOf q hq 1) : ℤˣ) : ℤ) : ℤ_[2])
  have hs : s * s = 1 := by
    rw [← map_mul, ← Int.cast_mul, katoPsi_units_mul_self, Int.cast_one, map_one]
  rw [katoEulerFull, katoEulerFull, (katoPsiTau ψb).map_add, (katoPsiTau ψb).map_sub,
    (katoPsiTau ψb).map_one, (katoPsiTau ψb).map_mul, (katoPsiTau ψb).map_mul,
    (katoPsiTau ψb).map_pow, katoPsiTau_algebraMap, katoPsiTau_algebraMap,
    katoPsiTau_fullFrobUnit_inv]
  have e1 : algebraMap ℤ_[2] fullIwasawaRing ((a : ℤ_[2]) * (c * (((ψb (fullUnitOf q hq 1) : ℤˣ) :
      ℤ) : ℤ_[2])) * qinvZ2 q hq) =
      algebraMap ℤ_[2] fullIwasawaRing ((a : ℤ_[2]) * c * qinvZ2 q hq) * s := by
    rw [← map_mul]
    congr 1
    ring
  rw [e1]
  linear_combination (algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 q hq) *
    (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) ^ 2) * hs

theorem katoPsiTau_eulerFullD (a : ℤ) (c : ℤ_[2]) (q : ℕ) (hq : Odd q) :
    katoPsiTau ψb (katoEulerFullD a c q) =
      katoEulerFullD a (c * (((ψb (fullUnitOf q hq 1) : ℤˣ) : ℤ) : ℤ_[2])) q := by
  simp only [katoEulerFullD, hq, ↓reduceDIte]
  exact katoPsiTau_eulerFull ψb a c q hq

end Tau


section DyE1

/-- `ψ₂(q mod 8) ∈ ℤ₂` (`1` for even `q`). -/
def katoPsi8At (ψb : FullGroup 1 →* ℤˣ) (q : ℕ) : ℤ_[2] :=
  if hq : Odd q then (((ψb (fullUnitOf q hq 1) : ℤˣ) : ℤ) : ℤ_[2]) else 1

theorem katoPsiTau_eulerFullD' (ψb : FullGroup 1 →* ℤˣ) (a : ℤ) (c : ℤ_[2]) (q : ℕ) :
    katoPsiTau ψb (katoEulerFullD a c q) = katoEulerFullD a (c * katoPsi8At ψb q) q := by
  by_cases hq : Odd q
  · rw [katoPsiTau_eulerFullD ψb a c q hq]
    simp only [katoPsi8At, hq, ↓reduceDIte]
  · simp only [katoEulerFullD, hq, ↓reduceDIte, map_one]

theorem katoPsiTau_eulerProdList (ψb : FullGroup 1 →* ℤˣ) (a : ℕ → ℤ) (c : ℕ → ℤ_[2])
    (L : List ℕ) :
    katoPsiTau ψb (L.map fun ℓ => katoEulerFullD (a ℓ) (c ℓ) ℓ).prod =
      (L.map fun ℓ => katoEulerFullD (a ℓ) (c ℓ * katoPsi8At ψb ℓ) ℓ).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ℓ _
  exact katoPsiTau_eulerFullD' ψb (a ℓ) (c ℓ) ℓ

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

omit [E'.IsElliptic] in
include hfac in
theorem katoDy_hρ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoRTTwistRep E' χ σ = (((katoDyChar ψ₂ σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep E' χo σ := by
  ext t
  rw [LinearMap.smul_apply, katoRTTwistRep_apply, katoRTTwistRep_apply, smul_smul, hfac σ,
    Units.val_mul, Int.cast_mul, mul_comm]

/-- **Lane (a)'s dyadic twist** `𝐇¹(T(χ_odd)) → 𝐇¹(T(χ))`, `τ_{ψ₂}`-semilinear
(`χ = χ_odd · ψ₂ ∘ κ_8`). -/
abbrev katoDyPsi :=
  katoPsiTwH M 1 ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (ellTate E' katoGTOmega)
    (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo ψ₂ χ hfac)
    (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ)

/-- **The class with dyadic twist** in `katoNAH M E' χ hχ 1`, `χ = χ_odd · ψ₂ ∘ κ_8`. -/
def katoZDDyNat (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) :
    katoNAH M E' χ hχ 1 :=
  (katoTwTowerIso M χ hχ).hom.hom
    (katoDyPsi (M := M) χo hχo ψ₂ χ hχ hfac (katoZDPhiH Z χo hχo D ψ hψ (Z.z D)))

/-- **(E.1) with the dyadic twist**: the Euler factors acquire `ψ₂(ℓ mod 8)`. -/
theorem katoZDE1_dyNat (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N))
    {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ)) (hcop : Nat.Coprime D' (Z.c * Z.ds))
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) :
    katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ * katoPsi8At ψ₂ ℓ) ℓ).prod •
        katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ := by
  rw [katoZDDyNat, katoZDDyNat, katoZDE1_twisted Z hP hcd h hodd hcop ψ hψ,
    LinearMap.map_smulₛₗ, map_smul]
  congr 1
  exact katoPsiTau_eulerProdList ψ₂ W.a (fun ℓ => katoPsiAt ψ ℓ) _

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {R : Type} [CommRing R] [Algebra cycIwasawaRing R] {Mj : Type} [AddCommGroup Mj]
  [Module R Mj]

/-- `y_{2^∞}` with the dyadic twist, in a cone module `Mj ≃ R ⊗ katoNAH`. -/
def katoZDDyMj (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)
    (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) : Mj :=
  katoConeClass e (katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ)

theorem katoZDDyMj_apply (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)
    (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) :
    e (katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D ψ hψ) = (1 : R) ⊗ₜ[KatoLam] katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ :=
  katoConeClass_apply e _

/-- **(E.1) with the dyadic twist, in `C.Mj`.** -/
theorem katoZDE1_dyMj (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)
    (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N))
    {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ)) (hcop : Nat.Coprime D' (Z.c * Z.ds))
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) :
    katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      algebraMap cycIwasawaRing R ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ * katoPsi8At ψ₂ ℓ) ℓ).prod •
        katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D ψ hψ := by
  rw [katoZDDyMj, katoZDDyMj, katoZDE1_dyNat Z χo hχo ψ₂ χ hχ hfac hP hcd h hodd hcop ψ hψ,
    katoConeClass_smul, map_list_prod, List.map_map]
  congr 3
  apply List.map_congr_left
  intro ℓ _
  exact fullProj_katoEulerFullD _ _ _

/-- **The receiver's `hE1` with the dyadic twist**, given the place matching. -/
theorem katoZDE1_dyHE1 (C : K16ConeData R)
    (e : C.Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)
    (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N)) {d F : ℕ+}
    (h : (d : ℕ) ∣ F) (hodd : Odd (F : ℕ)) (hcop : Nat.Coprime F (Z.c * Z.ds))
    (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ)) (type : C.ι → OddPrimeType)
    (E : C.ι → R) (a : R) (n : ℕ)
    (hmatch : ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q =
      algebraMap cycIwasawaRing R
        (∏ ℓ ∈ katoNewPrimes W d F, katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ * katoPsi8At ψ₂ ℓ) ℓ)) :
    C.f₁ ((a ^ n * ∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad), LinearMap.det (C.φ q)) •
        katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e F (ψ.comp (ZMod.unitsMap h))
          (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ])) =
      C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) •
          katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e d ψ hψ) := by
  rw [katoZDE1_dyMj Z χo hχo ψ₂ χ hχ hfac e hP hcd h hodd hcop ψ hψ, smul_smul, hmatch,
    Finset.prod_map_toList]

end DyE1

end ZInQ.Manuscript.RC.KatoSupport

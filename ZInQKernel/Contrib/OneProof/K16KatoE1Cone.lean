import ZInQKernel.Contrib.OneProof.K16KatoE1
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNatural

/-! # `y_{2^∞}`, `(Z_F)_x` and (E.1) in the cone module `C.Mj`

* `katoTwTowerIso`: `𝐇¹(T(χ))` built from `T₂E'` is `katoNAH M E' χ hχ 1` (C2's tower identification
  `katoNATowerIso` with `katoRTLevelEquiv`), `fullIwasawaRing`-linear.
* `katoYNat Z χ hχ D ψ hψ = Φ_ψ(z_D) ∈ katoNAH M E' χ hχ 1`; `katoE1_nat`: (E.1) there.
* `katoNA_tmul_smul`: in `R ⊗_{KatoLam} katoNAH`, `1 ⊗ (λ m) = fullProj(λ) · (1 ⊗ m)`.
* For any `R`-linear `e : C.Mj ≃ₗ[R] R ⊗_{KatoLam} katoNAH M E' χ hχ 1` (C2's `katoNAConeMj`):
  `katoYMj e … = e⁻¹(1 ⊗ yInf)` with `katoYMj_apply : e (katoYMj e …) = 1 ⊗ yInf`, and
  **`katoE1_Mj`**: `(Z_F)_x = ∏_ℓ katoEulerFactor (a_ℓ) (ψ ℓ) ℓ · y_{2^∞}` in `C.Mj`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

section Tower

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (M : ℕ) [NeZero M]
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **`𝐇¹(T₂E'(χ)) ≅ katoNAH M E' χ hχ 1`** (`fullIwasawaRing`-linear). -/
def katoTwTowerIso :
    (ModuleCat.of fullIwasawaRing
      (katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1)) ≅
      katoNAHMod M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ) :=
  katoNAHModIsoOfTower M 1 (katoNATA_tors _ _ (katoRTTwistRep_cont χ hχ))
    (katoGL_concA_tors E' χ hχ)
    (katoNATowerIso E' χ hχ (ellTate E' Qb) (katoRTTwistRep E' χ) (katoRTLevelEquiv E' χ hχ)
      (katoRTLevelEquiv_equivariant E' χ hχ) (katoRTTwistRep_cont χ hχ))
    (katoNATowerIso_comm E' χ hχ _ _ _ (katoRTLevelEquiv_equivariant E' χ hχ)
      (katoRT_concτA_proj E' χ hχ) (katoRTTwistRep_cont χ hχ))

end Tower

section Nat

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaSystem W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **`Φ_ψ(z_D)` in Kato's `𝐇¹_nat(T(χ))`**: for `D = d` this is `yInf`, for `D = F` it is `(Z_F)_x`
(tex (K8), (K10), 7206–7208). -/
def katoYNat (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoNAH M E' χ hχ 1 :=
  (katoTwTowerIso M χ hχ).hom.hom (katoPhiH Z χ hχ D ψ hψ (Z.z D))

/-- **(E.1) in `katoNAH`.** -/
theorem katoE1_nat (hP : KatoProp812 Z) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hsq : Squarefree (D' : ℕ)) (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoYNat Z χ hχ D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoYNat Z χ hχ D ψ hψ := by
  rw [katoYNat, katoYNat, katoE1_twisted Z hP h hodd hsq hcop ψ hψ, map_smul]

end Nat

section Cone

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {M : ℕ} [NeZero M] {E : WeierstrassCurve ℚ} {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
  (R : Type) [CommRing R] [Algebra cycIwasawaRing R]

/-- **`1 ⊗ (λ m) = fullProj(λ) · (1 ⊗ m)`** in `R ⊗_{KatoLam} katoNAH`. -/
theorem katoNA_tmul_smul (l : fullIwasawaRing) (m : katoNAH M E χ hχ 1) :
    ((1 : R) ⊗ₜ[KatoLam] (l • m) : R ⊗[KatoLam] katoNAH M E χ hχ 1) =
      algebraMap cycIwasawaRing R (fullProj l) • ((1 : R) ⊗ₜ[KatoLam] m) := by
  have hl : l • m = (katoFullEquiv.symm l : KatoLam) • m := by
    change l • m = katoFullEquiv (katoFullEquiv.symm l) • m
    rw [RingEquiv.apply_symm_apply]
  rw [hl, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  congr 2
  · change algebraMap cycIwasawaRing R (fullProj (katoFullEquiv (katoFullEquiv.symm l))) = _
    rw [RingEquiv.apply_symm_apply, smul_eq_mul, mul_one]

variable {R} {Mj : Type} [AddCommGroup Mj] [Module R Mj]
  (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E χ hχ 1)

/-- **The cone class** `e⁻¹(1 ⊗ m)`. -/
def katoConeClass (m : katoNAH M E χ hχ 1) : Mj :=
  e.symm ((1 : R) ⊗ₜ[KatoLam] m)

theorem katoConeClass_apply (m : katoNAH M E χ hχ 1) :
    e (katoConeClass e m) = (1 : R) ⊗ₜ[KatoLam] m :=
  e.apply_symm_apply _

theorem katoConeClass_smul (l : fullIwasawaRing) (m : katoNAH M E χ hχ 1) :
    katoConeClass e (l • m) = algebraMap cycIwasawaRing R (fullProj l) • katoConeClass e m := by
  rw [katoConeClass, katoNA_tmul_smul, map_smul]
  rfl

end Cone

section Mj

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaSystem W M)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
  {R : Type} [CommRing R] [Algebra cycIwasawaRing R] {Mj : Type} [AddCommGroup Mj] [Module R Mj]
  (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)

/-- The cyclotomic Euler factor (`1` for even `ℓ`). -/
def katoEulerFactorD (a : ℤ) (c : ℤ_[2]) (ℓ : ℕ) : cycIwasawaRing :=
  if hℓ : Odd ℓ then katoEulerFactor a c ℓ hℓ else 1

theorem fullProj_katoEulerFullD (a : ℤ) (c : ℤ_[2]) (ℓ : ℕ) :
    fullProj (katoEulerFullD a c ℓ) = katoEulerFactorD a c ℓ := by
  unfold katoEulerFullD katoEulerFactorD
  split_ifs with hℓ
  · exact fullProj_katoEulerFull a c ℓ hℓ
  · exact map_one _

/-- **`y_{2^∞} ∈ C.Mj`** (tex 7206–7208): `e⁻¹(1 ⊗ Φ_ψ(z_D))`. -/
def katoYMj (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) : Mj :=
  katoConeClass e (katoYNat Z χ hχ D ψ hψ)

theorem katoYMj_apply (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    e (katoYMj Z e D ψ hψ) = (1 : R) ⊗ₜ[KatoLam] katoYNat Z χ hχ D ψ hψ :=
  katoConeClass_apply e _

/-- **(E.1) in `C.Mj`**: `(Z_{D'})_x = ∏_{ℓ ∈ prime(D') \ prime(2DN)} E_ℓ(ψ) · y_{2^∞}` with
`E_ℓ(ψ) = katoEulerFactor (a_ℓ) (ψ(ℓ)) ℓ`, from Kato's Prop. 8.12 / (13.1.1) (`KatoProp812`). -/
theorem katoE1_Mj (hP : KatoProp812 Z) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hsq : Squarefree (D' : ℕ)) (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoYMj Z e D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      algebraMap cycIwasawaRing R ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoYMj Z e D ψ hψ := by
  rw [katoYMj, katoYMj, katoE1_nat Z χ hχ hP h hodd hsq hcop ψ hψ, katoConeClass_smul,
    map_list_prod, List.map_map]
  congr 3
  apply List.map_congr_left
  intro ℓ _
  exact fullProj_katoEulerFullD _ _ _

end Mj

end ZInQ.Manuscript.RC.KatoSupport

import ZInQKernel.Contrib.OneProof.K16KatoZetaData
import ZInQKernel.Contrib.OneProof.K16KatoE1Receiver

/-! # (E.1) and the receiver's `hE1` for the data-only node `KatoZetaData`

These are the statements of `K16KatoE1`, `K16KatoE1Cone` and `K16KatoE1Receiver`, re-proved for
`Z : KatoZetaData W M` with `P_b = KatoNorm812 Z` and its premise `cd ⊥ 2N` (`hcd`). The continuity
of `L(1)` and the index `cE` are the native `katoL1Cont` and `katoLatIdx`.

* `katoZDPhiH` and its lemmas; `katoZDE1_twisted` ((E.1) in `𝐇¹(T(χ))`);
* `katoZDYNat`, `katoZDE1_nat` (in `katoNAH`);
* `katoZDYMj`, `katoZDYMj_apply` (`e y = 1 ⊗ yInf`), `katoZDE1_Mj` (in `C.Mj`);
* `katoZDE1_z`, **`katoZDE1_hE1`**: the receiver's `hE1`, given the place matching.

The natural action of `σ_ℓ⁻¹` is `katoFrobInvOp`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

section E1

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **`Φ_ψ : 𝐇¹(T_D) →ₗ[Λ] 𝐇¹(T(χ))`**, `χ = ψ ∘ κ_D`. -/
def katoZDPhiH (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D →ₗ[fullIwasawaRing]
      katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1 :=
  katoNATHMap M (katoShapCont D (katoL1Cont Z.L)) (katoRTTwistRep_cont χ hχ)
    (katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ χ hψ) 1

variable {χ hχ}

/-- `Φ_ψ ∘ 𝐇¹([g]) = ψ(g) Φ_ψ`. -/
theorem katoZDPhiH_mulH (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (g : (ZMod D)ˣ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoZDPhiH Z χ hχ D ψ hψ (katoShapMulH Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D g x) =
      ((ψ g : ℤˣ) : ℤ) • katoZDPhiH Z χ hχ D ψ hψ x := by
  have hφ := katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ χ hψ
  have h1 := katoNATHMap_comp M (katoShapCont D (katoL1Cont Z.L)) (katoShapCont D (katoL1Cont Z.L))
    (katoRTTwistRep_cont χ hχ) (katoShapMul_equivariant Z.L.L (katoL1Rep W Z.L) D g) hφ 1 x
  have h2 := katoNATHMap_congr M (katoShapCont D (katoL1Cont Z.L)) (katoRTTwistRep_cont χ hχ)
    ((katoShapMul_equivariant Z.L.L (katoL1Rep W Z.L) D g).comp hφ) (hφ.units_smul (ψ g))
    (katoPhiLat_comp_mul Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ g) 1
  have h3 := katoNATHMap_units_smul M (katoShapCont D (katoL1Cont Z.L)) (katoRTTwistRep_cont χ hχ) hφ
    (ψ g) 1 x
  change katoNATHMap M _ _ hφ 1 (katoNATHMap M _ _ _ 1 x) = ((ψ g : ℤˣ) : ℤ) • katoNATHMap M _ _ hφ 1 x
  rw [← h1, h2, h3]

/-- `Φ_{ψ ∘ res} = Φ_ψ ∘ 𝐇¹(proj)` for `D ∣ D'`. -/
theorem katoZDPhiH_projH {D D' : ℕ+} (h : (D : ℕ) ∣ D') (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) (hψ' : ∀ σ, χ σ = (ψ.comp (ZMod.unitsMap h)) (katoCycD D' σ))
    (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D') :
    katoZDPhiH Z χ hχ D' (ψ.comp (ZMod.unitsMap h)) hψ' x =
      katoZDPhiH Z χ hχ D ψ hψ (katoShapProjH Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M h x) := by
  have hφ := katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ χ hψ
  have h1 := katoNATHMap_comp M (katoShapCont D' (katoL1Cont Z.L)) (katoShapCont D (katoL1Cont Z.L))
    (katoRTTwistRep_cont χ hχ) (katoShapProj_equivariant Z.L.L (katoL1Rep W Z.L) h) hφ 1 x
  have h2 := katoNATHMap_congr M (katoShapCont D' (katoL1Cont Z.L)) (katoRTTwistRep_cont χ hχ)
    ((katoShapProj_equivariant Z.L.L (katoL1Rep W Z.L) h).comp hφ)
    (katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) (ψ.comp (ZMod.unitsMap h)) χ hψ')
    (katoPhiLat_comp_proj Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) h ψ) 1
  change katoNATHMap M _ _ _ 1 x = katoNATHMap M _ _ hφ 1 (katoNATHMap M _ _ _ 1 x)
  rw [← h1, h2]

/-- **`Φ_ψ ∘ σ_ℓ⁻¹ = ψ(ℓ)[ℓ]⁻¹ Φ_ψ`.** -/
theorem katoZDPhiH_frobInv (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (ℓ : ℕ) (hℓ : Odd ℓ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoZDPhiH Z χ hχ D ψ hψ (katoFrobInvOp Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D ℓ x) =
      ((((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) *
        (((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) : fullIwasawaRing)) • katoZDPhiH Z χ hχ D ψ hψ x := by
  simp only [katoFrobInvOp, hℓ, ↓reduceDIte]
  rw [LinearMap.smul_apply, map_smul, katoZDPhiH_mulH, map_inv,
    Int.units_inv_eq_self, mul_smul, Int.cast_smul_eq_zsmul]

/-- **`Φ_ψ ∘ P_ℓ(ℓ⁻¹σ_ℓ⁻¹) = katoEulerFull a (ψ ℓ) ℓ · Φ_ψ`.** -/
theorem katoZDPhiH_euler (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (a : ℤ) (ℓ : ℕ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoZDPhiH Z χ hχ D ψ hψ (katoEulerOp Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D a ℓ x) =
      katoEulerFullD a (katoPsiAt ψ ℓ) ℓ • katoZDPhiH Z χ hχ D ψ hψ x := by
  by_cases hℓ : Odd ℓ
  · simp only [katoEulerOp, katoEulerFullD, hℓ, ↓reduceDIte]
    set F := katoFrobInvOp Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D ℓ
    set k := (((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing)
    set c := (((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) : fullIwasawaRing)
    have hc : c * c = 1 := int_units_cast_sq _
    have hF : ∀ y, katoZDPhiH Z χ hχ D ψ hψ (F y) = (k * c) • katoZDPhiH Z χ hχ D ψ hψ y :=
      fun y => katoZDPhiH_frobInv Z D ψ hψ ℓ hℓ y
    have hpsi : algebraMap ℤ_[2] fullIwasawaRing (katoPsiAt ψ ℓ) = c := by
      rw [katoPsiAt, map_intCast]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smul_apply, pow_two, Module.End.mul_apply, map_add, map_sub, map_smul, hF,
      smul_smul]
    rw [katoEulerFull, add_smul, sub_smul, one_smul]
    simp only [map_mul, hpsi]
    have e1 : algebraMap ℤ_[2] fullIwasawaRing ((a : ℤ) : ℤ_[2]) *
        algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) * (k * c) =
        algebraMap ℤ_[2] fullIwasawaRing ((a : ℤ) : ℤ_[2]) * c *
          algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) * k := by ring
    have e2 : algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) * (k * c * (k * c)) =
        algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) * k ^ 2 := by
      linear_combination (algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) * k * k) * hc
    rw [e1, e2]
  · simp only [katoEulerOp, katoEulerFullD, hℓ, ↓reduceDIte, Module.End.one_apply, one_smul]

/-- **`Φ_ψ ∘ ∏ P_ℓ = (∏ katoEulerFull) · Φ_ψ`.** -/
theorem katoZDPhiH_eulerProd (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (a : ℕ → ℤ) (S : Finset ℕ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoZDPhiH Z χ hχ D ψ hψ (katoEulerProd Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D a S x) =
      (S.toList.map fun ℓ => katoEulerFullD (a ℓ) (katoPsiAt ψ ℓ) ℓ).prod •
        katoZDPhiH Z χ hχ D ψ hψ x := by
  rw [katoEulerProd]
  induction S.toList generalizing x with
  | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Module.End.one_apply,
      one_smul]
  | cons ℓ l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, katoZDPhiH_euler, ih, smul_smul,
      List.map_cons, List.prod_cons]

/-- **(E.1) in the twisted module, from Kato's norm relation.** For `D ∣ D'` admissible
(`D'` odd, squarefree, prime to `c d_s`) and `χ = ψ ∘ κ_D`:
`Φ_{ψ∘res}(z_{D'}) = (∏_{ℓ ∈ prime(D') \ prime(2DN)} (1 − a_ℓψ(ℓ)ℓ⁻¹[ℓ]⁻¹ + ℓ⁻¹[ℓ]⁻²)) · Φ_ψ(z_D)`. -/
theorem katoZDE1_twisted (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZDPhiH Z χ hχ D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) (Z.z D') =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoZDPhiH Z χ hχ D ψ hψ (Z.z D) := by
  rw [katoZDPhiH_projH Z h ψ hψ, hP hcd D D' h hodd hcop, katoZDPhiH_eulerProd]

end E1


section Nat

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **`Φ_ψ(z_D)` in Kato's `𝐇¹_nat(T(χ))`**: for `D = d` this is `yInf`, for `D = F` it is `(Z_F)_x`
(tex (K8), (K10), 7206–7208). -/
def katoZDYNat (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoNAH M E' χ hχ 1 :=
  (katoTwTowerIso M χ hχ).hom.hom (katoZDPhiH Z χ hχ D ψ hψ (Z.z D))

/-- **(E.1) in `katoNAH`.** -/
theorem katoZDE1_nat (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZDYNat Z χ hχ D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoZDYNat Z χ hχ D ψ hψ := by
  rw [katoZDYNat, katoZDYNat, katoZDE1_twisted Z hP hcd h hodd hcop ψ hψ, map_smul]

end Nat


section Mj

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
  {R : Type} [CommRing R] [Algebra cycIwasawaRing R] {Mj : Type} [AddCommGroup Mj] [Module R Mj]
  (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)

/-- **`y_{2^∞} ∈ C.Mj`** (tex 7206–7208): `e⁻¹(1 ⊗ Φ_ψ(z_D))`. -/
def katoZDYMj (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) : Mj :=
  katoConeClass e (katoZDYNat Z χ hχ D ψ hψ)

theorem katoZDYMj_apply (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    e (katoZDYMj Z e D ψ hψ) = (1 : R) ⊗ₜ[KatoLam] katoZDYNat Z χ hχ D ψ hψ :=
  katoConeClass_apply e _

/-- **(E.1) in `C.Mj`**: `(Z_{D'})_x = ∏_{ℓ ∈ prime(D') \ prime(2DN)} E_ℓ(ψ) · y_{2^∞}` with
`E_ℓ(ψ) = katoEulerFactor (a_ℓ) (ψ(ℓ)) ℓ`, from Kato's Prop. 8.12 / (13.1.1) (`KatoProp812`). -/
theorem katoZDE1_Mj (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZDYMj Z e D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      algebraMap cycIwasawaRing R ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoZDYMj Z e D ψ hψ := by
  rw [katoZDYMj, katoZDYMj, katoZDE1_nat Z χ hχ hP hcd h hodd hcop ψ hψ, katoConeClass_smul,
    map_list_prod, List.map_map]
  congr 3
  apply List.map_congr_left
  intro ℓ _
  exact fullProj_katoEulerFullD _ _ _

end Mj


section Recv

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
  {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (C : K16ConeData R)
  (e : C.Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)

/-- **`z = C.f₁((aⁿ · F_bad) · (Z_F)_x)`** (tex 7253–7256). -/
def katoZDE1_z {d F : ℕ+} (h : (d : ℕ) ∣ F) (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD d σ)) (type : C.ι → OddPrimeType) (a : R) (n : ℕ) : C.Mfull :=
  C.f₁ ((a ^ n * ∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad), LinearMap.det (C.φ q)) •
    katoZDYMj Z e F (ψ.comp (ZMod.unitsMap h))
      (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]))

/-- **The receiver's `hE1`** from (E.1) and the place matching. -/
theorem katoZDE1_hE1 (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N)) {d F : ℕ+} (h : (d : ℕ) ∣ F) (hodd : Odd (F : ℕ))
    (hcop : Nat.Coprime F (Z.c * Z.ds)) (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD d σ)) (type : C.ι → OddPrimeType) (E : C.ι → R) (a : R) (n : ℕ)
    (hmatch : ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q =
      algebraMap cycIwasawaRing R
        (∏ ℓ ∈ katoNewPrimes W d F, katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ)) :
    katoZDE1_z Z C e h ψ hψ type a n =
      C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) •
          katoZDYMj Z e d ψ hψ) := by
  rw [katoZDE1_z, katoZDE1_Mj Z e hP hcd h hodd hcop ψ hψ, smul_smul, hmatch, Finset.prod_map_toList]

end Recv

end ZInQ.Manuscript.RC.KatoSupport

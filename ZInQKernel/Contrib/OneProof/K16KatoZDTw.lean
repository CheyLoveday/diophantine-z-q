import ZInQKernel.Contrib.OneProof.K16KatoZDE1
import ZInQKernel.Contrib.OneProof.K16KatoFrobCyc

/-! # The twisted (K8) classes and their norm relation (Kato's (13.1.1) for `T(χ)`)

For `Z : KatoZetaData W M` and a character `χ = ψ ∘ κ_d` (`ψ : (ℤ/d)ˣ →* ℤˣ`):

* generic Shapiro lemmas: `katoShapProj_comp`, `katoShapProj_mul`, `katoUnitMod_unitsMap`, and on
  `𝐇¹`: `katoShapProjH_comp`, `katoShapProjH_mulH`, `katoShapProjH_frobInv`,
  `katoShapProjH_euler`, `katoShapProjH_eulerProd` (for `ℓ` prime to the upper level);
* the twisted coefficient map `katoTwLat ψ : L(1) ⊗ ℤ₂[(ℤ/D)ˣ] → T₂E'(χ) ⊗ ℤ₂[(ℤ/D)ˣ]`,
  `v ⊗ [a] ↦ ι(v) ⊗ ψ(a)[a]`, equivariant for `σ ⊗ σ̄⁻¹` on both sides (`katoTwLat_equivariant`),
  and `katoTwH` on `𝐇¹`, with `katoTwH_euler`: Kato's `P_ℓ` becomes `P_ℓ` for `T(χ)`
  (`a_ℓ ↦ χ(ℓ) a_ℓ`);
* **`katoZDTwClass Z χ hχ ψ hψ D`** `∈ katoZSHgen (T₂E') (T(χ)) M D` for every `D` (the image of
  `z_{Dd}` projected to level `D`), and **`katoZDTwClass_norm`**: Kato's (13.1.1) for `T(χ)` in the
  form `∀ D ∣ D′, prime(D′) ∩ Σ = ∅ → proj(c_{D′}) = ∏_{ℓ ∈ prime(D′) \ prime(D)} P^χ_ℓ · c_D`,
  derived from `KatoNorm812 Z` (`tr ℓ = χ(ℓ) a_ℓ`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

section ShapLemmas

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))

theorem katoShapProj_comp {D D' D'' : ℕ} (h₁ : D ∣ D') (h₂ : D' ∣ D'') :
    katoShapProj T h₁ ∘ₗ katoShapProj T h₂ = katoShapProj T (h₁.trans h₂) := by
  apply TensorProduct.ext'
  intro v y
  change v ⊗ₜ (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h₁)
      (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h₂) y)) =
    v ⊗ₜ MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap (h₁.trans h₂)) y
  congr 1
  rw [← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp, ZMod.unitsMap_comp]

theorem katoShapProj_mul {D D' : ℕ} (h : D ∣ D') (g : (ZMod D')ˣ) :
    katoShapProj T h ∘ₗ katoShapMul T D' g = katoShapMul T D (ZMod.unitsMap h g) ∘ₗ katoShapProj T h := by
  apply TensorProduct.ext'
  intro v y
  change v ⊗ₜ MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h)
      (katoShapGRMul D' g y) =
    v ⊗ₜ katoShapGRMul D (ZMod.unitsMap h g)
      (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h) y)
  rw [katoShapGRMul_apply, katoShapGRMul_apply, map_mul]
  congr 2
  simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]

theorem katoUnitMod_unitsMap {D D' ℓ : ℕ} (h : D ∣ D') (hc : Nat.Coprime ℓ D') :
    ZMod.unitsMap h (katoUnitMod D' ℓ) = katoUnitMod D ℓ := by
  have hcD : Nat.Coprime ℓ D := Nat.Coprime.coprime_dvd_right h hc
  apply Units.ext
  rw [katoUnitMod_coe hcD, ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
    katoUnitMod_coe hc, ZMod.castHom_apply, ZMod.cast_natCast h]

variable (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M]

theorem katoShapProjH_comp {D D' D'' : ℕ+} (h₁ : (D : ℕ) ∣ D') (h₂ : (D' : ℕ) ∣ D'')
    (x : katoZSHgen T ρ hc M D'') :
    katoShapProjH T ρ hc M h₁ (katoShapProjH T ρ hc M h₂ x) =
      katoShapProjH T ρ hc M (h₁.trans h₂) x := by
  have h := katoNATHMap_comp M (katoShapCont D'' hc) (katoShapCont D' hc) (katoShapCont D hc)
    (katoShapProj_equivariant T ρ h₂) (katoShapProj_equivariant T ρ h₁) 1 x
  unfold katoShapProjH
  rw [← h]
  exact congrArg (fun F => F x) (katoNATHMap_congr M _ _ _ _ (katoShapProj_comp T h₁ h₂) 1)

theorem katoShapProjH_mulH {D D' : ℕ+} (h : (D : ℕ) ∣ D') (g : (ZMod D')ˣ)
    (x : katoZSHgen T ρ hc M D') :
    katoShapProjH T ρ hc M h (katoShapMulH T ρ hc M D' g x) =
      katoShapMulH T ρ hc M D (ZMod.unitsMap h g) (katoShapProjH T ρ hc M h x) := by
  have h1 := katoNATHMap_comp M (katoShapCont D' hc) (katoShapCont D' hc) (katoShapCont D hc)
    (katoShapMul_equivariant T ρ D' g) (katoShapProj_equivariant T ρ h) 1 x
  have h2 := katoNATHMap_comp M (katoShapCont D' hc) (katoShapCont D hc) (katoShapCont D hc)
    (katoShapProj_equivariant T ρ h) (katoShapMul_equivariant T ρ D (ZMod.unitsMap h g)) 1 x
  unfold katoShapProjH katoShapMulH
  rw [← h1, ← h2]
  exact congrArg (fun F => F x) (katoNATHMap_congr M _ _ _ _ (katoShapProj_mul T h g) 1)

theorem katoShapProjH_frobInv {D D' : ℕ+} (h : (D : ℕ) ∣ D') (ℓ : ℕ) (hcℓ : Nat.Coprime ℓ D')
    (x : katoZSHgen T ρ hc M D') :
    katoShapProjH T ρ hc M h (katoFrobInvOp T ρ hc M D' ℓ x) =
      katoFrobInvOp T ρ hc M D ℓ (katoShapProjH T ρ hc M h x) := by
  by_cases hℓ : Odd ℓ
  · simp only [katoFrobInvOp, hℓ, ↓reduceDIte, LinearMap.smul_apply, map_smul]
    rw [katoShapProjH_mulH, map_inv, katoUnitMod_unitsMap h hcℓ]
  · simp only [katoFrobInvOp, hℓ, ↓reduceDIte, LinearMap.zero_apply, map_zero]

theorem katoShapProjH_euler {D D' : ℕ+} (h : (D : ℕ) ∣ D') (a : ℤ) (ℓ : ℕ)
    (hcℓ : Nat.Coprime ℓ D') (x : katoZSHgen T ρ hc M D') :
    katoShapProjH T ρ hc M h (katoEulerOp T ρ hc M D' a ℓ x) =
      katoEulerOp T ρ hc M D a ℓ (katoShapProjH T ρ hc M h x) := by
  by_cases hℓ : Odd ℓ
  · simp only [katoEulerOp, hℓ, ↓reduceDIte, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.one_apply, LinearMap.smul_apply, pow_two, Module.End.mul_apply, map_add,
      map_sub, map_smul, katoShapProjH_frobInv T ρ hc M h ℓ hcℓ]
  · simp only [katoEulerOp, hℓ, ↓reduceDIte, Module.End.one_apply]

theorem katoShapProjH_eulerProd {D D' : ℕ+} (h : (D : ℕ) ∣ D') (a : ℕ → ℤ) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, Nat.Coprime ℓ D') (x : katoZSHgen T ρ hc M D') :
    katoShapProjH T ρ hc M h (katoEulerProd T ρ hc M D' a S x) =
      katoEulerProd T ρ hc M D a S (katoShapProjH T ρ hc M h x) := by
  rw [katoEulerProd, katoEulerProd]
  have hL : ∀ ℓ ∈ S.toList, Nat.Coprime ℓ D' := fun ℓ hℓ => hS ℓ (Finset.mem_toList.mp hℓ)
  suffices H : ∀ L : List ℕ, (∀ ℓ ∈ L, Nat.Coprime ℓ D') → ∀ x,
      katoShapProjH T ρ hc M h ((L.map fun ℓ => katoEulerOp T ρ hc M D' (a ℓ) ℓ).prod x) =
        (L.map fun ℓ => katoEulerOp T ρ hc M D (a ℓ) ℓ).prod (katoShapProjH T ρ hc M h x) from
    H _ hL x
  intro L
  induction L with
  | nil => intro _ x; rfl
  | cons ℓ l ih =>
    intro hl x
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.map_cons, List.prod_cons,
      Module.End.mul_apply, katoShapProjH_euler T ρ hc M h _ ℓ (hl ℓ List.mem_cons_self),
      ih (fun ℓ' hℓ' => hl ℓ' (List.mem_cons_of_mem _ hℓ'))]

end ShapLemmas


section TwLat

/-- `[a] ↦ ψ(a)[a]` on `ℤ₂[(ℤ/D)ˣ]`. -/
def katoPsiTwGR {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) : katoShapGR D →ₐ[ℤ_[2]] katoShapGR D :=
  MonoidAlgebra.lift ℤ_[2] (katoShapGR D) (ZMod D)ˣ
    { toFun := fun g => (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) • MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ g
      map_one' := by rw [map_one, map_one, Units.val_one, Int.cast_one, one_smul]
      map_mul' := fun g h => by
        rw [smul_mul_smul_comm, ← map_mul, ← Int.cast_mul, ← Units.val_mul, ← map_mul] }

theorem katoPsiTwGR_of {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (g : (ZMod D)ˣ) :
    katoPsiTwGR ψ (MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ g) =
      (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) • MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ g := by
  rw [katoPsiTwGR, MonoidAlgebra.lift_of]
  rfl

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} (L : KatoLattice W) (cE : ℕ)
  (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W)

/-- **The twisted coefficient map** `v ⊗ [a] ↦ ι(v) ⊗ ψ(a)[a]`. -/
def katoTwLat {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoShapT L.L D →ₗ[ℤ_[2]] katoShapT (ellTate E' katoGTOmega) D :=
  TensorProduct.map (katoTateIncl L cE idx) (katoPsiTwGR ψ).toLinearMap

theorem katoTwLat_tmul {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (v : L.L) (y : katoShapGR D) :
    katoTwLat L cE idx ψ (v ⊗ₜ y) = katoTateIncl L cE idx v ⊗ₜ[ℤ_[2]] katoPsiTwGR ψ y :=
  rfl

/-- **Equivariance**: `σ ⊗ σ̄⁻¹` on `L(1)_D` to `σ ⊗ σ̄⁻¹` on `T(χ)_D`, `χ = ψ ∘ κ_D`. -/
theorem katoTwLat_equivariant {D : ℕ} [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    KatoEquivariant (katoTwLat L cE idx ψ) (katoShapRho L.L (katoL1Rep W L) D)
      (katoShapRho (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) D) :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | tmul v y =>
      rw [katoShapRho_tmul, katoTwLat_tmul, katoTwLat_tmul, katoShapRho_tmul,
        katoTateIncl_equivariant, katoShapGRMul_apply, katoShapGRMul_apply, map_mul,
        katoPsiTwGR_of, smul_mul_assoc, ← TensorProduct.smul_tmul, katoRTTwistRep_apply, map_inv,
        Int.units_inv_eq_self, ← hψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]⟩

theorem katoTwLat_comp_mul {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (g : (ZMod D)ˣ) :
    katoTwLat L cE idx ψ ∘ₗ katoShapMul L.L D g =
      (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) • (katoShapMul (ellTate E' katoGTOmega) D g ∘ₗ katoTwLat L cE idx ψ) :=
  TensorProduct.ext' fun v y => by
    change katoTateIncl L cE idx v ⊗ₜ[ℤ_[2]] katoPsiTwGR ψ (katoShapGRMul D g y) =
      (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) • (katoTateIncl L cE idx v ⊗ₜ[ℤ_[2]] katoShapGRMul D g (katoPsiTwGR ψ y))
    rw [katoShapGRMul_apply, katoShapGRMul_apply, map_mul, katoPsiTwGR_of, smul_mul_assoc,
      TensorProduct.tmul_smul]

theorem katoTwLat_comp_proj {D D' : ℕ} (h : D ∣ D') (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoShapProj (ellTate E' katoGTOmega) h ∘ₗ katoTwLat L cE idx (ψ.comp (ZMod.unitsMap h)) =
      katoTwLat L cE idx ψ ∘ₗ katoShapProj L.L h :=
  TensorProduct.ext' fun v y => by
    change katoTateIncl L cE idx v ⊗ₜ[ℤ_[2]] MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h)
        (katoPsiTwGR (ψ.comp (ZMod.unitsMap h)) y) =
      katoTateIncl L cE idx v ⊗ₜ[ℤ_[2]] katoPsiTwGR ψ
        (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h) y)
    congr 1
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    congr 1
    ext g
    simp [katoPsiTwGR, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

end TwLat


section TwH

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **`𝐇¹` of the twisted coefficient map**, `𝐇¹(L(1)_D) → 𝐇¹(T(χ)_D)`. -/
def katoTwH (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D →ₗ[fullIwasawaRing]
      katoZSHgen (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M D :=
  katoNATHMap M (katoShapCont D (katoL1Cont Z.L)) (katoShapCont D (katoRTTwistRep_cont χ hχ))
    (katoTwLat_equivariant Z.L Z.cE Z.idx ψ χ hψ) 1

variable {χ hχ}

theorem katoTwH_congr (D : ℕ+) {ψ₁ ψ₂ : (ZMod D)ˣ →* ℤˣ} (h₁ : ∀ σ, χ σ = ψ₁ (katoCycD D σ))
    (h₂ : ∀ σ, χ σ = ψ₂ (katoCycD D σ)) (h : ψ₁ = ψ₂) :
    katoTwH Z χ hχ D ψ₁ h₁ = katoTwH Z χ hχ D ψ₂ h₂ := by
  subst h
  rfl

theorem katoTwH_mulH (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (g : (ZMod D)ˣ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoTwH Z χ hχ D ψ hψ (katoShapMulH Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D g x) =
      ((ψ g : ℤˣ) : ℤ) • katoShapMulH (ellTate E' katoGTOmega) (katoRTTwistRep E' χ)
        (katoRTTwistRep_cont χ hχ) M D g (katoTwH Z χ hχ D ψ hψ x) := by
  have hφ := katoTwLat_equivariant Z.L Z.cE Z.idx ψ χ hψ
  have hm₁ := katoShapMul_equivariant Z.L.L (katoL1Rep W Z.L) D g
  have hm₂ := katoShapMul_equivariant (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) D g
  have h1 := katoNATHMap_comp M (katoShapCont D (katoL1Cont Z.L)) (katoShapCont D (katoL1Cont Z.L))
    (katoShapCont D (katoRTTwistRep_cont χ hχ)) hm₁ hφ 1 x
  have h2 := katoNATHMap_comp M (katoShapCont D (katoL1Cont Z.L))
    (katoShapCont D (katoRTTwistRep_cont χ hχ)) (katoShapCont D (katoRTTwistRep_cont χ hχ)) hφ hm₂ 1 x
  have h3 := katoNATHMap_units_smul M (katoShapCont D (katoL1Cont Z.L))
    (katoShapCont D (katoRTTwistRep_cont χ hχ)) (hφ.comp hm₂) (ψ g) 1 x
  have h4 := katoNATHMap_congr M (katoShapCont D (katoL1Cont Z.L))
    (katoShapCont D (katoRTTwistRep_cont χ hχ)) (hm₁.comp hφ) ((hφ.comp hm₂).units_smul (ψ g))
    (katoTwLat_comp_mul Z.L Z.cE Z.idx ψ g) 1
  unfold katoTwH katoShapMulH
  rw [← h1, ← h2, ← h3, h4]

theorem katoTwH_projH {D D' : ℕ+} (h : (D : ℕ) ∣ D') (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (hψ' : ∀ σ, χ σ = (ψ.comp (ZMod.unitsMap h)) (katoCycD D' σ))
    (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D') :
    katoShapProjH (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M h
        (katoTwH Z χ hχ D' (ψ.comp (ZMod.unitsMap h)) hψ' x) =
      katoTwH Z χ hχ D ψ hψ (katoShapProjH Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M h x) := by
  have hφ := katoTwLat_equivariant Z.L Z.cE Z.idx ψ χ hψ
  have hφ' := katoTwLat_equivariant Z.L Z.cE Z.idx (ψ.comp (ZMod.unitsMap h)) χ hψ'
  have hp₁ := katoShapProj_equivariant Z.L.L (katoL1Rep W Z.L) h
  have hp₂ := katoShapProj_equivariant (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) h
  have h1 := katoNATHMap_comp M (katoShapCont D' (katoL1Cont Z.L))
    (katoShapCont D' (katoRTTwistRep_cont χ hχ)) (katoShapCont D (katoRTTwistRep_cont χ hχ)) hφ' hp₂ 1 x
  have h2 := katoNATHMap_comp M (katoShapCont D' (katoL1Cont Z.L)) (katoShapCont D (katoL1Cont Z.L))
    (katoShapCont D (katoRTTwistRep_cont χ hχ)) hp₁ hφ 1 x
  have h4 := katoNATHMap_congr M (katoShapCont D' (katoL1Cont Z.L))
    (katoShapCont D (katoRTTwistRep_cont χ hχ)) (hφ'.comp hp₂) (hp₁.comp hφ)
    (katoTwLat_comp_proj Z.L Z.cE Z.idx h ψ) 1
  unfold katoTwH katoShapProjH
  rw [← h1, ← h2, h4]

/-- **`Φ^tw ∘ σ_ℓ⁻¹ = ψ(ℓ) σ_ℓ⁻¹ ∘ Φ^tw`.** -/
theorem katoTwH_frobInv (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (ℓ : ℕ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoTwH Z χ hχ D ψ hψ (katoFrobInvOp Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D ℓ x) =
      ((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) • katoFrobInvOp (ellTate E' katoGTOmega)
        (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M D ℓ (katoTwH Z χ hχ D ψ hψ x) := by
  by_cases hℓ : Odd ℓ
  · simp only [katoFrobInvOp, hℓ, ↓reduceDIte, LinearMap.smul_apply, map_smul]
    rw [katoTwH_mulH, map_inv, Int.units_inv_eq_self, smul_comm]
  · simp only [katoFrobInvOp, hℓ, ↓reduceDIte, LinearMap.zero_apply, map_zero, smul_zero]

/-- **`Φ^tw ∘ P_ℓ = P^χ_ℓ ∘ Φ^tw`**: the Euler factor for `a` becomes the one for `ψ(ℓ) a`. -/
theorem katoTwH_euler (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (a : ℤ) (ℓ : ℕ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoTwH Z χ hχ D ψ hψ (katoEulerOp Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D a ℓ x) =
      katoEulerOp (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M D
        (((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) * a) ℓ (katoTwH Z χ hχ D ψ hψ x) := by
  by_cases hℓ : Odd ℓ
  · simp only [katoEulerOp, hℓ, ↓reduceDIte]
    set F := katoFrobInvOp Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D ℓ
    set F' := katoFrobInvOp (ellTate E' katoGTOmega) (katoRTTwistRep E' χ)
      (katoRTTwistRep_cont χ hχ) M D ℓ
    set u := ((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ)
    have hF : ∀ y, katoTwH Z χ hχ D ψ hψ (F y) = (u : fullIwasawaRing) • F' (katoTwH Z χ hχ D ψ hψ y) :=
      fun y => by rw [katoTwH_frobInv, Int.cast_smul_eq_zsmul]
    have hu : (u : fullIwasawaRing) * (u : fullIwasawaRing) = 1 := int_units_cast_sq _
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smul_apply, pow_two, Module.End.mul_apply, map_add, map_sub, map_smul, hF,
      smul_smul]
    have e1 : algebraMap ℤ_[2] fullIwasawaRing ((a : ℤ_[2]) * qinvZ2 ℓ hℓ) * (u : fullIwasawaRing) =
        algebraMap ℤ_[2] fullIwasawaRing (((u * a : ℤ) : ℤ_[2]) * qinvZ2 ℓ hℓ) := by
      rw [map_mul, map_mul, Int.cast_mul, map_mul, map_intCast, map_intCast]
      ring
    have e2 : algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) * ((u : fullIwasawaRing) *
        (u : fullIwasawaRing)) = algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 ℓ hℓ) := by
      rw [hu, mul_one]
    rw [e1, e2]
  · simp only [katoEulerOp, hℓ, ↓reduceDIte, Module.End.one_apply]

/-- **`Φ^tw ∘ ∏ P_ℓ = ∏ P^χ_ℓ ∘ Φ^tw`**, with `tr ℓ = ψ(ℓ) a_ℓ` on `S`. -/
theorem katoTwH_eulerProd (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (a tr : ℕ → ℤ) (S : Finset ℕ)
    (htr : ∀ ℓ ∈ S, tr ℓ = ((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) * a ℓ)
    (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoTwH Z χ hχ D ψ hψ (katoEulerProd Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D a S x) =
      katoEulerProd (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M D
        tr S (katoTwH Z χ hχ D ψ hψ x) := by
  rw [katoEulerProd, katoEulerProd]
  have hL : ∀ ℓ ∈ S.toList, tr ℓ = ((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) * a ℓ :=
    fun ℓ hℓ => htr ℓ (Finset.mem_toList.mp hℓ)
  suffices H : ∀ L : List ℕ, (∀ ℓ ∈ L, tr ℓ = ((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) * a ℓ) → ∀ x,
      katoTwH Z χ hχ D ψ hψ ((L.map fun ℓ =>
          katoEulerOp Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D (a ℓ) ℓ).prod x) =
        (L.map fun ℓ => katoEulerOp (ellTate E' katoGTOmega) (katoRTTwistRep E' χ)
          (katoRTTwistRep_cont χ hχ) M D (tr ℓ) ℓ).prod (katoTwH Z χ hχ D ψ hψ x) from H _ hL x
  intro L
  induction L with
  | nil => intro _ x; rfl
  | cons ℓ l ih =>
    intro hl x
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.map_cons, List.prod_cons,
      Module.End.mul_apply, katoTwH_euler, ih (fun ℓ' hℓ' => hl ℓ' (List.mem_cons_of_mem _ hℓ')),
      hl ℓ List.mem_cons_self]

end TwH


section TwClass

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD d σ))

theorem katoTw_dvd_left (D : ℕ+) : ((D : ℕ)) ∣ ((D * d : ℕ+) : ℕ) := by
  rw [PNat.mul_coe]
  exact dvd_mul_right _ _

theorem katoTw_dvd_right (D : ℕ+) : ((d : ℕ)) ∣ ((D * d : ℕ+) : ℕ) := by
  rw [PNat.mul_coe]
  exact dvd_mul_left _ _

include hψ in
theorem katoTw_hψ (D : ℕ+) :
    ∀ σ, χ σ = (ψ.comp (ZMod.unitsMap (katoTw_dvd_right (d := d) D))) (katoCycD (D * d : ℕ+) σ) :=
  fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap]

/-- **The twisted (K8) class at level `D`**: `z_{Dd}` through the twisted coefficient map, then
projected to level `D` (`d ∣ Dd` the conductor level of `χ = ψ ∘ κ_d`). -/
def katoZDTwClass (D : ℕ+) :
    katoZSHgen (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M D :=
  katoShapProjH (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M
    (katoTw_dvd_left (d := d) D)
    (katoTwH Z χ hχ (D * d) (ψ.comp (ZMod.unitsMap (katoTw_dvd_right D))) (katoTw_hψ χ ψ hψ D)
      (Z.z (D * d)))

/-- **Kato's (13.1.1) for `T(χ)`, Shapiro form**, from `KatoNorm812 Z`: for `D ∣ D′` with
`prime(D′) ∩ Σ = ∅` (`Σ ⊇ prime(2 c d_s N d)`), the coefficient projection sends `c_{D′}` to
`∏_{ℓ ∈ prime(D′) \ prime(D)} P_ℓ^χ(ℓ⁻¹σ_ℓ⁻¹) · c_D`, `P_ℓ^χ` with `tr ℓ = χ(ℓ) a_ℓ`. -/
theorem katoZDTwClass_norm (hP : KatoNorm812 Z) (hcd : Nat.Coprime (Z.c * Z.ds) (2 * W.N))
    (hN0 : W.N ≠ 0) (hdodd : Odd (d : ℕ)) (hdcop : Nat.Coprime d (Z.c * Z.ds)) (Sg : Finset ℕ)
    (hSg : ∀ p, p.Prime → p ∣ 2 * (Z.c * Z.ds) * W.N * d → p ∈ Sg) (tr : ℕ → ℤ)
    (htr : ∀ ℓ, Nat.Coprime ℓ d → tr ℓ = ((ψ (katoUnitMod d ℓ) : ℤˣ) : ℤ) * W.a ℓ) :
    ∀ (D D' : ℕ+) (h : (D : ℕ) ∣ D'), (∀ p ∈ (D' : ℕ).primeFactors, p ∉ Sg) →
      katoShapProjH (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M h
          (katoZDTwClass Z χ hχ ψ hψ D') =
        katoEulerProd (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M D
          tr ((D' : ℕ).primeFactors \ (D : ℕ).primeFactors) (katoZDTwClass Z χ hχ ψ hψ D) := by
  intro D D' h hD'
  have hdd : ((D * d : ℕ+) : ℕ) ∣ ((D' * d : ℕ+) : ℕ) := by
    rw [PNat.mul_coe, PNat.mul_coe]
    exact mul_dvd_mul_right h _
  -- primes of `D′` avoid `Σ`
  have hnot : ∀ p, p.Prime → p ∣ (D' : ℕ) → ¬ p ∣ 2 * (Z.c * Z.ds) * W.N * d := fun p hp hpD hpd =>
    hD' p (Nat.mem_primeFactors.mpr ⟨hp, hpD, D'.ne_zero⟩) (hSg p hp hpd)
  have hD'odd : Odd (D' : ℕ) := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    intro h2
    exact hnot 2 Nat.prime_two h2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right 2 _) _) _)
  have hodd' : Odd ((D' * d : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]
    exact hD'odd.mul hdodd
  have hcop' : Nat.Coprime ((D' * d : ℕ+) : ℕ) (Z.c * Z.ds) := by
    rw [PNat.mul_coe]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, hdcop⟩
    exact Nat.coprime_of_dvd fun p hp hpD hpc => hnot p hp hpD
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpc 2) _) _)
  -- the Euler primes
  have hS : katoNewPrimes W (D * d : ℕ+) (D' * d : ℕ+) =
      (D' : ℕ).primeFactors \ (D : ℕ).primeFactors := by
    ext p
    simp only [katoNewPrimes, Finset.mem_sdiff, Nat.mem_primeFactors, PNat.mul_coe, ne_eq]
    constructor
    · rintro ⟨⟨hp, hpD'd, -⟩, hn⟩
      have hne : ¬ (2 * (↑D * ↑d) * W.N = 0) := by
        simp [hN0, D.ne_zero, d.ne_zero]
      have hn' : ¬ p ∣ 2 * (↑D * ↑d) * W.N := fun hdvd => hn ⟨hp, hdvd, hne⟩
      rcases (Nat.Prime.dvd_mul hp).mp hpD'd with hpD' | hpd
      · refine ⟨⟨hp, hpD', D'.ne_zero⟩, fun ⟨_, hpD, _⟩ => hn' ?_⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpD _) 2) _
      · exact absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpd _) 2) _) hn'
    · rintro ⟨⟨hp, hpD', -⟩, hn⟩
      refine ⟨⟨hp, dvd_mul_of_dvd_left hpD' _, by simp [D'.ne_zero, d.ne_zero]⟩,
        fun ⟨_, hdvd, _⟩ => ?_⟩
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h2Dd | hN
      · rcases (Nat.Prime.dvd_mul hp).mp h2Dd with h2 | hDd
        · exact hnot p hp hpD' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left h2 _) _) _)
        · rcases (Nat.Prime.dvd_mul hp).mp hDd with hD | hd
          · exact hn ⟨hp, hD, D.ne_zero⟩
          · exact hnot p hp hpD' (dvd_mul_of_dvd_right hd _)
      · exact hnot p hp hpD' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN _) _)
  have hSmem : ∀ ℓ ∈ katoNewPrimes W (D * d : ℕ+) (D' * d : ℕ+),
      Nat.Coprime ℓ ((D * d : ℕ+) : ℕ) := by
    intro ℓ hℓ
    rw [katoNewPrimes, Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors] at hℓ
    obtain ⟨⟨hp, -, -⟩, hn⟩ := hℓ
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd => hn ⟨hp, ?_, ?_⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd 2) _
    · simp [hN0, D.ne_zero, d.ne_zero]
  -- `ψ_{Dd}(ℓ) = ψ(ℓ)` on the Euler primes
  have htr' : ∀ ℓ ∈ katoNewPrimes W (D * d : ℕ+) (D' * d : ℕ+), tr ℓ =
      (((ψ.comp (ZMod.unitsMap (katoTw_dvd_right D))) (katoUnitMod (D * d : ℕ+) ℓ) : ℤˣ) : ℤ) *
        W.a ℓ := by
    intro ℓ hℓ
    have hc := hSmem ℓ hℓ
    rw [MonoidHom.comp_apply, katoUnitMod_unitsMap _ hc]
    exact htr ℓ (Nat.Coprime.coprime_dvd_right (katoTw_dvd_right D) hc)
  -- the chain
  unfold katoZDTwClass
  rw [katoShapProjH_comp, ← katoShapProjH_comp _ _ _ _ (katoTw_dvd_left (d := d) D) hdd]
  have hψψ : ψ.comp (ZMod.unitsMap (katoTw_dvd_right (d := d) D')) =
      (ψ.comp (ZMod.unitsMap (katoTw_dvd_right (d := d) D))).comp (ZMod.unitsMap hdd) := by
    rw [MonoidHom.comp_assoc, ZMod.unitsMap_comp]
  rw [katoTwH_congr Z (D' * d) (katoTw_hψ χ ψ hψ D')
      (fun σ => by rw [← hψψ]; exact katoTw_hψ χ ψ hψ D' σ) hψψ,
    katoTwH_projH Z hdd _ (katoTw_hψ χ ψ hψ D), hP hcd (D * d) (D' * d) hdd hodd' hcop',
    katoTwH_eulerProd Z (D * d) _ (katoTw_hψ χ ψ hψ D) W.a tr _ htr',
    katoShapProjH_eulerProd _ _ _ _ _ tr _ hSmem, hS]

end TwClass

end ZInQ.Manuscript.RC.KatoSupport

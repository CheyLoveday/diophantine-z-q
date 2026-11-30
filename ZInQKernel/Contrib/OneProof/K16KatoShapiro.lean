import ZInQKernel.Contrib.OneProof.K16KatoZetaBase
import ZInQKernel.Contrib.OneProof.K16CycProjBridge
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter

/-! # Shapiro-form coefficients for the levels `D·2ⁿ` of Kato's zeta classes

Kato prints the `p`-power Shapiro identification (Astérisque 295, proof of Thm. 12.4(2), p. 228):
"H^q(ℤ[ζ_{p^n}, 1/p], T) ≃ H^q(ℤ[1/p], T ⊗_{O_λ} O_λ[G_n]) where Gal(ℚ̄/ℚ) acts on the tensor
product as follows : σ ∈ Gal(ℚ̄/ℚ) acts by σ ⊗ σ_n⁻¹ where σ_n denotes the canonical image of σ in
G_n." Levels `D·2ⁿ` (`D` odd) are reached here by the same identification over the `2`-power tower,
with the coefficient lattice `T_D = T ⊗ ℤ₂[(ℤ/D)ˣ]`, `σ ↦ ρ(σ) ⊗ [σ̄_D]⁻¹` (`σ̄_D = κ_D(σ)`, the
mod-`D` cyclotomic character): `lim_n H¹(ℤ[ζ_{D2ⁿ}, 1/2], T) ≅ 𝐇¹(T_D)`. This extension to `D·2ⁿ`
is our transcription (finite pushforward along `ℤ[ζ_D, 1/2] → ℤ[1/2]`).

* `katoCycD D`: the mod-`D` cyclotomic character `Gal(Ω/ℚ) →* (ℤ/D)ˣ` (`modularCyclotomicCharacter`),
  `isOpen_ker_katoCycD`, `katoCycD_unitsMap` (compatibility for `D ∣ D'`), `katoCycD_frob`;
* `katoShapT T D`, `katoShapRho`, `katoShapCont`: the lattice `T ⊗ ℤ₂[(ℤ/D)ˣ]` with its action;
* `katoShapProj D D'`: the coefficient projection for `D ∣ D'` (Shapiro's corestriction);
  `katoShapMul D g`: multiplication by `[g]` on the coefficient (Shapiro's natural action of
  `g ∈ Gal(ℚ(ζ_D)/ℚ)`);
* `fullFrobUnit q`: `σ_q = ([q mod 2^{n+2}])_n ∈ fullIwasawaRingˣ`, `fullProj_fullFrobUnit`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone

section CycD

/-- A primitive `D`-th root of unity in `Ω`. -/
def katoZetaRoot (D : ℕ) [NeZero D] : katoGTOmega :=
  Classical.choose (HasEnoughRootsOfUnity.exists_isPrimitiveRoot katoGTOmega D)

theorem katoZetaRoot_spec (D : ℕ) [NeZero D] : IsPrimitiveRoot (katoZetaRoot D) D :=
  Classical.choose_spec (HasEnoughRootsOfUnity.exists_isPrimitiveRoot katoGTOmega D)

/-- **The mod-`D` cyclotomic character** `κ_D : Gal(Ω/ℚ) →* (ℤ/D)ˣ`, `σ ζ = ζ^{κ_D(σ)}`. -/
def katoCycD (D : ℕ) [NeZero D] : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (ZMod D)ˣ :=
  (modularCyclotomicCharacter katoGTOmega (katoZetaRoot_spec D).card_rootsOfUnity).comp
    (MulSemiringAction.toRingAut (katoGTOmega ≃ₐ[ℚ] katoGTOmega) katoGTOmega)

theorem katoCycD_spec (D : ℕ) [NeZero D] (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) {ζ : katoGTOmega}
    (hζ : ζ ^ D = 1) : σ ζ = ζ ^ ((katoCycD D σ : (ZMod D)ˣ) : ZMod D).val := by
  have hu : IsUnit ζ := IsUnit.of_pow_eq_one hζ (NeZero.ne D)
  have hmem : hu.unit ∈ rootsOfUnity D katoGTOmega := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using hζ)
  have h := modularCyclotomicCharacter.spec katoGTOmega (katoZetaRoot_spec D).card_rootsOfUnity
    (MulSemiringAction.toRingAut (katoGTOmega ≃ₐ[ℚ] katoGTOmega) katoGTOmega σ) hmem
  exact h

theorem katoCycD_eq_one_of_fix (D : ℕ) [NeZero D] (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (hσ : σ (katoZetaRoot D) = katoZetaRoot D) : katoCycD D σ = 1 := by
  by_cases hD : D = 1
  · subst hD
    exact Subsingleton.elim _ _
  have h1 : (1 : ZMod D) = (katoCycD D σ : ZMod D) :=
    modularCyclotomicCharacter.unique katoGTOmega (katoZetaRoot_spec D).card_rootsOfUnity _
      (fun t ht => by
        obtain ⟨i, -, hi⟩ := (katoZetaRoot_spec D).eq_pow_of_pow_eq_one
          (show (t : katoGTOmega) ^ D = 1 by
            have := (mem_rootsOfUnity D t).mp ht
            have h2 := congrArg Units.val this
            rwa [Units.val_pow_eq_pow_val, Units.val_one] at h2)
        change σ (t : katoGTOmega) = _
        rw [← hi, map_pow, hσ, ZMod.val_one'' hD, pow_one])
  exact Units.ext h1.symm

/-- **The kernel of `κ_D` is open.** -/
theorem isOpen_ker_katoCycD (D : ℕ) [NeZero D] :
    IsOpen ((katoCycD D).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) := by
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ (katoZetaRoot D)) ?_
    (stabilizer_isOpen_of_isIntegral (katoZetaRoot D))
  intro σ hσ
  exact katoCycD_eq_one_of_fix D σ hσ

end CycD


section CycDCompat

/-- `t^{c} = t^{(c mod D)}` for a `D`-th root of unity and `c ∈ ℤ/D'`, `D ∣ D'`. -/
theorem pow_val_cast_of_dvd {D D' : ℕ} [NeZero D] [NeZero D'] (h : D ∣ D') {t : katoGTOmega} (ht : t ^ D = 1)
    (c : ZMod D') : t ^ c.val = t ^ (ZMod.castHom h (ZMod D) c).val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ← pow_mod_orderOf]
  have hdvd : orderOf t ∣ D := orderOf_dvd_of_pow_eq_one ht
  rw [← Nat.mod_mod_of_dvd c.val hdvd, pow_mod_orderOf]

/-- **Compatibility of the cyclotomic characters** for `D ∣ D'`. -/
theorem katoCycD_unitsMap {D D' : ℕ} [NeZero D] [NeZero D'] (h : D ∣ D')
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ZMod.unitsMap h (katoCycD D' σ) = katoCycD D σ := by
  apply Units.ext
  refine modularCyclotomicCharacter.unique katoGTOmega (katoZetaRoot_spec D).card_rootsOfUnity _
    (fun t ht => ?_)
  have htD : (t : katoGTOmega) ^ D = 1 := by
    have h2 := congrArg Units.val ((mem_rootsOfUnity D t).mp ht)
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at h2
  have htD' : (t : katoGTOmega) ^ D' = 1 := by
    obtain ⟨k, rfl⟩ := h
    rw [pow_mul, htD, one_pow]
  change σ (t : katoGTOmega) = _
  rw [katoCycD_spec D' σ htD', pow_val_cast_of_dvd h htD]
  rfl

end CycDCompat

section Shap

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))

/-- The coefficient group ring `ℤ₂[(ℤ/D)ˣ]`. -/
abbrev katoShapGR (D : ℕ) : Type := MonoidAlgebra ℤ_[2] (ZMod D)ˣ

/-- The Shapiro coefficient lattice `T_D = T ⊗ ℤ₂[(ℤ/D)ˣ]`. -/
abbrev katoShapT (D : ℕ) : Type := T ⊗[ℤ_[2]] katoShapGR D

/-- Multiplication by `[g]` on `ℤ₂[(ℤ/D)ˣ]`. -/
def katoShapGRMul (D : ℕ) (g : (ZMod D)ˣ) : katoShapGR D →ₗ[ℤ_[2]] katoShapGR D :=
  LinearMap.mulLeft ℤ_[2] (MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ g)

theorem katoShapGRMul_apply (D : ℕ) (g : (ZMod D)ˣ) (y : katoShapGR D) :
    katoShapGRMul D g y = MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ g * y :=
  rfl

theorem katoShapGRMul_one (D : ℕ) : katoShapGRMul D 1 = LinearMap.id :=
  LinearMap.ext fun y => by rw [katoShapGRMul_apply, map_one, one_mul, LinearMap.id_apply]

theorem katoShapGRMul_mul (D : ℕ) (g h : (ZMod D)ˣ) :
    katoShapGRMul D (g * h) = katoShapGRMul D g ∘ₗ katoShapGRMul D h :=
  LinearMap.ext fun y => by
    simp only [katoShapGRMul_apply, LinearMap.comp_apply, map_mul, mul_assoc]

theorem katoShapGRMul_comm (D : ℕ) (g h : (ZMod D)ˣ) (y : katoShapGR D) :
    katoShapGRMul D g (katoShapGRMul D h y) = katoShapGRMul D h (katoShapGRMul D g y) := by
  simp only [katoShapGRMul_apply, ← mul_assoc, mul_comm (MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ g)]

/-- **The action on `T_D`**: `σ ↦ ρ(σ) ⊗ [κ_D(σ)]⁻¹` (Kato p. 228: `σ ⊗ σ_n⁻¹`). -/
def katoShapRho (D : ℕ) [NeZero D] :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (katoShapT T D →ₗ[ℤ_[2]] katoShapT T D) where
  toFun σ := TensorProduct.map (ρ σ) (katoShapGRMul D (katoCycD D σ)⁻¹)
  map_one' := TensorProduct.ext' fun x y => by
    change ρ 1 x ⊗ₜ katoShapGRMul D (katoCycD D 1)⁻¹ y = x ⊗ₜ y
    rw [map_one, map_one, inv_one, katoShapGRMul_one]
    rfl
  map_mul' σ τ := TensorProduct.ext' fun x y => by
    change ρ (σ * τ) x ⊗ₜ katoShapGRMul D (katoCycD D (σ * τ))⁻¹ y =
      ρ σ (ρ τ x) ⊗ₜ katoShapGRMul D (katoCycD D σ)⁻¹ (katoShapGRMul D (katoCycD D τ)⁻¹ y)
    rw [map_mul, map_mul, mul_inv, katoShapGRMul_mul]
    rfl

theorem katoShapRho_tmul (D : ℕ) [NeZero D] (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (x : T)
    (y : katoShapGR D) :
    katoShapRho T ρ D σ (x ⊗ₜ y) = ρ σ x ⊗ₜ katoShapGRMul D (katoCycD D σ)⁻¹ y :=
  rfl

variable {T ρ} in
/-- **Continuity of `T_D`** from continuity of `T` and openness of `ker κ_D`. -/
theorem katoShapCont (D : ℕ) [NeZero D] (hc : KatoContinuous T ρ) :
    KatoContinuous (katoShapT T D) (katoShapRho T ρ D) := by
  intro n t
  have key : ∃ H : Subgroup (katoGTOmega ≃ₐ[ℚ] katoGTOmega),
      IsOpen (H : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) ∧
      ∀ σ ∈ H, ∃ u, katoShapRho T ρ D σ t - t = (2 ^ n : ℤ_[2]) • u := by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨(katoCycD D).ker ⊓ MulAction.stabilizer _ (katoNATMk T ρ n x), ?_, ?_⟩
      · rw [Subgroup.coe_inf]
        exact (isOpen_ker_katoCycD D).inter (katoNATLevel_isOpen T ρ hc n _)
      · rintro σ ⟨hk, hs⟩
        have hs' : σ • katoNATMk T ρ n x = katoNATMk T ρ n x := hs
        rw [katoNATLevel_smul_mk, katoNATMk_eq_iff] at hs'
        obtain ⟨u, hu⟩ := hs'
        refine ⟨u ⊗ₜ y, ?_⟩
        rw [katoShapRho_tmul, MonoidHom.mem_ker.mp (show σ ∈ (katoCycD D).ker from hk), inv_one, katoShapGRMul_one,
          LinearMap.id_apply, ← TensorProduct.sub_tmul, hu, TensorProduct.smul_tmul']
    | add a b ha hb =>
      obtain ⟨H₁, h₁, hH₁⟩ := ha
      obtain ⟨H₂, h₂, hH₂⟩ := hb
      refine ⟨H₁ ⊓ H₂, by rw [Subgroup.coe_inf]; exact h₁.inter h₂, fun σ hσ => ?_⟩
      obtain ⟨u₁, hu₁⟩ := hH₁ σ hσ.1
      obtain ⟨u₂, hu₂⟩ := hH₂ σ hσ.2
      refine ⟨u₁ + u₂, ?_⟩
      rw [map_add, smul_add, ← hu₁, ← hu₂]
      abel
  obtain ⟨H, hH, hHS⟩ := key
  have hset : {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      ∃ u, katoShapRho T ρ D σ t - t = (2 ^ n : ℤ_[2]) • u} =
      (MulAction.stabilizer (katoGTOmega ≃ₐ[ℚ] katoGTOmega)
        (katoNATMk (katoShapT T D) (katoShapRho T ρ D) n t) : Set _) := by
    ext σ
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, katoNATLevel_smul_mk, katoNATMk_eq_iff]
    rfl
  rw [hset]
  refine Subgroup.isOpen_mono (H₁ := H) (fun σ hσ => ?_) hH
  rw [MulAction.mem_stabilizer_iff, katoNATLevel_smul_mk, katoNATMk_eq_iff]
  exact hHS σ hσ

/-- **The coefficient projection** `T_{D'} → T_D` for `D ∣ D'` (Shapiro's corestriction). -/
def katoShapProj {D D' : ℕ} (h : D ∣ D') : katoShapT T D' →ₗ[ℤ_[2]] katoShapT T D :=
  TensorProduct.map LinearMap.id
    (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h)).toLinearMap

theorem katoShapProj_tmul {D D' : ℕ} (h : D ∣ D') (x : T) (y : katoShapGR D') :
    katoShapProj T h (x ⊗ₜ y) =
      x ⊗ₜ MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h) y :=
  rfl

theorem katoShapProj_equivariant {D D' : ℕ} [NeZero D] [NeZero D'] (h : D ∣ D') :
    KatoEquivariant (katoShapProj T h) (katoShapRho T ρ D') (katoShapRho T ρ D) :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      have hof : ∀ g : (ZMod D')ˣ, MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h)
          (MonoidAlgebra.of ℤ_[2] _ g) = MonoidAlgebra.of ℤ_[2] _ (ZMod.unitsMap h g) := by
        intro g
        simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
          MonoidAlgebra.mapDomain_single]
      rw [katoShapRho_tmul, katoShapProj_tmul, katoShapProj_tmul, katoShapRho_tmul,
        katoShapGRMul_apply, katoShapGRMul_apply, map_mul, hof, map_inv, katoCycD_unitsMap h σ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]⟩

/-- **Multiplication by `[g]` on the coefficient** (Shapiro's natural action of `g`). -/
def katoShapMul (D : ℕ) (g : (ZMod D)ˣ) : katoShapT T D →ₗ[ℤ_[2]] katoShapT T D :=
  TensorProduct.map LinearMap.id (katoShapGRMul D g)

theorem katoShapMul_equivariant (D : ℕ) [NeZero D] (g : (ZMod D)ˣ) :
    KatoEquivariant (katoShapMul T D g) (katoShapRho T ρ D) (katoShapRho T ρ D) :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      change ρ σ x ⊗ₜ katoShapGRMul D g (katoShapGRMul D (katoCycD D σ)⁻¹ y) =
        ρ σ x ⊗ₜ katoShapGRMul D (katoCycD D σ)⁻¹ (katoShapGRMul D g y)
      rw [katoShapGRMul_comm]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]⟩

end Shap

end ZInQ.Manuscript.RC.KatoSupport

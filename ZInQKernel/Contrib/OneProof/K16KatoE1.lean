import ZInQKernel.Contrib.OneProof.K16KatoZetaAdd
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueDet
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoTateHyp
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRankTate
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNaturalT

/-! # The coefficient map (K10) and Kato's norm relation in the twisted module: (E.1)

For `W : KatoNewformRep E'`, a lattice `L` with `2^{cE} L ⊆ e(T₂E')` (`idx`) and a character
`ψ : (ℤ/D)ˣ →* ℤˣ` with `χ = ψ ∘ κ_D` (the constituent's character factors through `ℚ(ζ_D)`):

* `katoTateIncl`: `ι : L(1) → T₂E'`, `e(1 ⊗ ι v) = 2^{cE} v`, equivariant (`ρ_V = κ⁻¹ρ_{E'}`);
* `katoPhiLat ψ : T_D = L(1) ⊗ ℤ₂[(ℤ/D)ˣ] → T₂E'`, `v ⊗ [a] ↦ ψ(a) ι(v)` (tex (K10) evaluated at the
  constituent, the scalar map `[s] ↦ χ(s)[s̄]` of (E.2)), equivariant for `T(χ)`;
* `katoPhiH ψ : 𝐇¹(T_D) →ₗ[Λ] 𝐇¹(T(χ))`, `Λ = fullIwasawaRing`;
* `katoEulerFull a c q`: `1 − (a c q⁻¹)[q]⁻¹ + q⁻¹[q]⁻²` in `Λ`, with `fullProj (katoEulerFull …) =
  katoEulerFactor a c q` (`fullProj_katoEulerFull`);
* **`katoE1_twisted`**: for `D ∣ D'` (admissible), from `KatoProp812 Z`,
  `Φ_{ψ∘res}(z D') = (∏_{ℓ ∈ prime(D') \ prime(2DN)} katoEulerFull (a_ℓ) (ψ(ℓ)) ℓ) · Φ_ψ(z D)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

section Euler

/-- `fullProj` commutes with the `ℤ₂`-structures. -/
theorem fullProj_algebraMap (a : ℤ_[2]) :
    fullProj (algebraMap ℤ_[2] fullIwasawaRing a) = algebraMap ℤ_[2] cycIwasawaRing a := by
  apply Subtype.ext
  funext n
  rw [fullProj_apply_coe, algebraMap_fullIwasawaRing_apply_coe, fullProjLevel_single, map_one]
  exact (ZInQ.Manuscript.RC.K16Shapiro.algebraMap_cycIwasawaRing_apply_coe a n).symm

/-- **The Euler factor in `fullIwasawaRing`**: `1 − (a c q⁻¹)[q]⁻¹ + q⁻¹[q]⁻²`. -/
def katoEulerFull (a : ℤ) (c : ℤ_[2]) (q : ℕ) (hq : Odd q) : fullIwasawaRing :=
  1 - algebraMap ℤ_[2] fullIwasawaRing (((a : ℤ) : ℤ_[2]) * c * qinvZ2 q hq) *
      (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) +
    algebraMap ℤ_[2] fullIwasawaRing (qinvZ2 q hq) *
      (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) ^ 2

/-- **Its image in `cycIwasawaRing` is `katoEulerFactor`.** -/
theorem fullProj_katoEulerFull (a : ℤ) (c : ℤ_[2]) (q : ℕ) (hq : Odd q) :
    fullProj (katoEulerFull a c q hq) = katoEulerFactor a c q hq := by
  simp only [katoEulerFull, katoEulerFactor, map_add, map_sub, map_one, map_mul, map_pow,
    fullProj_algebraMap, fullProj_fullFrobUnit_inv]

end Euler

section Incl

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable (W : KatoNewformRep E')

/-- `t ↦ e(1 ⊗ t)`, `T₂E' → V`. -/
def katoTateMap : ellTate E' katoGTOmega →ₗ[ℤ_[2]] W.V :=
  (W.e.toLinearMap.restrictScalars ℤ_[2]) ∘ₗ
    (TensorProduct.mk ℤ_[2] ℚ_[2] (ellTate E' katoGTOmega) 1)

omit [E'.IsElliptic] in
theorem katoTateLat_eq : katoTateLat W = LinearMap.range (katoTateMap W) := rfl

/-- `1 ⊗ − : T → ℚ₂ ⊗ T` is injective for a free `ℤ₂`-module. -/
theorem katoTateMap_injective : Function.Injective (katoTateMap W) := by
  have h1 : Function.Injective (TensorProduct.mk ℤ_[2] ℚ_[2] (ellTate E' katoGTOmega) 1) := by
    have hinj : Function.Injective (Algebra.linearMap ℤ_[2] ℚ_[2]) :=
      fun a b h => Subtype.ext (by simpa using h)
    have hr := Module.Flat.rTensor_preserves_injective_linearMap
      (M := ellTate E' katoGTOmega) (Algebra.linearMap ℤ_[2] ℚ_[2]) hinj
    intro x y hxy
    apply (TensorProduct.lid ℤ_[2] (ellTate E' katoGTOmega)).symm.injective
    apply hr
    simpa [TensorProduct.lid_symm_apply] using hxy
  exact W.e.injective.comp h1

variable {W} (L : KatoLattice W) (cE : ℕ) (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W)

/-- **`ι : L(1) → T₂E'`**, `e(1 ⊗ ι v) = 2^{cE} v`. -/
def katoTateIncl : L.L →ₗ[ℤ_[2]] ellTate E' katoGTOmega :=
  (LinearEquiv.ofInjective (katoTateMap W) (katoTateMap_injective W)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range (katoTateMap W))
      (((2 : ℤ_[2]) ^ cE) • L.L.subtype) (fun v => idx v v.2)

theorem katoTateMap_katoTateIncl (v : L.L) :
    katoTateMap W (katoTateIncl L cE idx v) = (2 : ℤ_[2]) ^ cE • (v : W.V) := by
  have h := (LinearEquiv.ofInjective (katoTateMap W) (katoTateMap_injective W)).apply_symm_apply
    ⟨((2 : ℤ_[2]) ^ cE • L.L.subtype) v, idx v v.2⟩
  exact congrArg Subtype.val h

/-- **`ι` is equivariant**: `ι(κ(σ)ρ_L(σ) v) = ρ_{E'}(σ) ι(v)`. -/
theorem katoTateIncl_equivariant (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (v : L.L) :
    katoTateIncl L cE idx (katoL1Rep W L σ v) =
      ellTateRep E' katoGTOmega σ (katoTateIncl L cE idx v) := by
  apply katoTateMap_injective W
  have hs : ∀ (c : ℤ_[2]) (x : W.V), c • x = (c : ℚ_[2]) • x := fun c x =>
    (algebraMap_smul ℚ_[2] c x).symm
  have heq := W.equivariant σ (katoTateIncl L cE idx v)
  have h1 : W.e (1 ⊗ₜ katoTateIncl L cE idx v) = (2 : ℤ_[2]) ^ cE • (v : W.V) :=
    katoTateMap_katoTateIncl L cE idx v
  rw [h1] at heq
  have hk : ((((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2])) : ℚ_[2]) *
      (((((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) : ℚ_[2]) = 1 := by
    rw [← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, PadicInt.coe_one]
  have h2 : W.e (1 ⊗ₜ ellTateRep E' katoGTOmega σ (katoTateIncl L cE idx v)) =
      ((((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2])) : ℚ_[2]) • W.ρ σ ((2 : ℤ_[2]) ^ cE • (v : W.V)) := by
    rw [heq, smul_smul, hk, one_smul]
  change katoTateMap W (katoTateIncl L cE idx (katoL1Rep W L σ v)) =
    W.e (1 ⊗ₜ ellTateRep E' katoGTOmega σ (katoTateIncl L cE idx v))
  rw [katoTateMap_katoTateIncl, h2]
  change (2 : ℤ_[2]) ^ cE • (((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) • W.ρ σ (v : W.V)) = _
  rw [hs, hs, hs, map_smul, smul_smul, smul_smul, mul_comm]

end Incl

section Phi

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} (L : KatoLattice W) (cE : ℕ)
  (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W)

/-- `ψ` as a multiplicative map to `ℤ₂`. -/
def katoPsiZ2 {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) : (ZMod D)ˣ →* ℤ_[2] :=
  (Int.castRingHom ℤ_[2]).toMonoidHom.comp ((Units.coeHom ℤ).comp ψ)

theorem katoPsiZ2_apply {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (g : (ZMod D)ˣ) :
    katoPsiZ2 ψ g = (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) :=
  rfl

/-- `[a] ↦ ψ(a)`, `ℤ₂[(ℤ/D)ˣ] → ℤ₂`. -/
def katoPsiLift {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) : katoShapGR D →ₐ[ℤ_[2]] ℤ_[2] :=
  MonoidAlgebra.lift ℤ_[2] ℤ_[2] (ZMod D)ˣ (katoPsiZ2 ψ)

theorem katoPsiLift_of {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (g : (ZMod D)ˣ) :
    katoPsiLift ψ (MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ g) = (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) := by
  rw [katoPsiLift, MonoidAlgebra.lift_of, katoPsiZ2_apply]

/-- **The coefficient map (K10) at the constituent**: `v ⊗ [a] ↦ ψ(a) ι(v)`. -/
def katoPhiLat {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoShapT L.L D →ₗ[ℤ_[2]] ellTate E' katoGTOmega :=
  katoTateIncl L cE idx ∘ₗ (TensorProduct.rid ℤ_[2] L.L).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (katoPsiLift ψ).toLinearMap

theorem katoPhiLat_tmul {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (v : L.L) (y : katoShapGR D) :
    katoPhiLat L cE idx ψ (v ⊗ₜ y) = katoPsiLift ψ y • katoTateIncl L cE idx v := by
  change katoTateIncl L cE idx (TensorProduct.rid ℤ_[2] L.L (v ⊗ₜ katoPsiLift ψ y)) = _
  rw [TensorProduct.rid_tmul, map_smul]

/-- **Equivariance of `katoPhiLat`** for `T(χ)` when `χ = ψ ∘ κ_D`. -/
theorem katoPhiLat_equivariant {D : ℕ} [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    KatoEquivariant (katoPhiLat L cE idx ψ) (katoShapRho L.L (katoL1Rep W L) D)
      (katoRTTwistRep E' χ) :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | tmul v y =>
      rw [katoShapRho_tmul, katoPhiLat_tmul, katoPhiLat_tmul, katoRTTwistRep_apply,
        katoTateIncl_equivariant, katoShapGRMul_apply, map_mul, katoPsiLift_of, map_smul,
        smul_smul, map_inv, hψ σ, Int.units_inv_eq_self]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]⟩

/-- `φ_ψ ∘ [g] = ψ(g) φ_ψ`. -/
theorem katoPhiLat_comp_mul {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (g : (ZMod D)ˣ) :
    katoPhiLat L cE idx ψ ∘ₗ katoShapMul L.L D g =
      (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) • katoPhiLat L cE idx ψ :=
  TensorProduct.ext' fun v y => by
    change katoPhiLat L cE idx ψ (v ⊗ₜ katoShapGRMul D g y) =
      (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) • katoPhiLat L cE idx ψ (v ⊗ₜ y)
    rw [katoPhiLat_tmul, katoPhiLat_tmul, katoShapGRMul_apply, map_mul, katoPsiLift_of, smul_smul]

/-- `φ_{ψ ∘ res} = φ_ψ ∘ proj` for `D ∣ D'`. -/
theorem katoPhiLat_comp_proj {D D' : ℕ} (h : D ∣ D') (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoPhiLat L cE idx ψ ∘ₗ katoShapProj L.L h =
      katoPhiLat L cE idx (ψ.comp (ZMod.unitsMap h)) :=
  TensorProduct.ext' fun v y => by
    change katoPhiLat L cE idx ψ (v ⊗ₜ _) = katoPhiLat L cE idx (ψ.comp (ZMod.unitsMap h)) (v ⊗ₜ y)
    rw [katoPhiLat_tmul, katoPhiLat_tmul]
    congr 1
    have hh : (katoPsiLift ψ).comp (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h)) =
        katoPsiLift (ψ.comp (ZMod.unitsMap h)) := by
      ext g
      simp [katoPsiLift, katoPsiZ2, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single]
    exact congrArg (fun F : katoShapGR D' →ₐ[ℤ_[2]] ℤ_[2] => F y) hh

end Phi


section E1

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaSystem W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

omit [E'.IsElliptic] in
/-- `T(χ)` is continuous. -/
theorem katoRTTwistRep_cont (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) :
    KatoContinuous (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) :=
  katoContinuous_ellTateTwistRep E' Qb χ hχ

/-- **`Φ_ψ : 𝐇¹(T_D) →ₗ[Λ] 𝐇¹(T(χ))`**, `χ = ψ ∘ κ_D`. -/
def katoPhiH (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZSHgen Z.L.L (katoL1Rep W Z.L) Z.hcL M D →ₗ[fullIwasawaRing]
      katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1 :=
  katoNATHMap M (katoShapCont D Z.hcL) (katoRTTwistRep_cont χ hχ)
    (katoPhiLat_equivariant Z.L Z.cE Z.idx ψ χ hψ) 1

variable {χ hχ}

/-- `Φ_ψ ∘ 𝐇¹([g]) = ψ(g) Φ_ψ`. -/
theorem katoPhiH_mulH (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (g : (ZMod D)ˣ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) Z.hcL M D) :
    katoPhiH Z χ hχ D ψ hψ (katoShapMulH Z.L.L (katoL1Rep W Z.L) Z.hcL M D g x) =
      ((ψ g : ℤˣ) : ℤ) • katoPhiH Z χ hχ D ψ hψ x := by
  have hφ := katoPhiLat_equivariant Z.L Z.cE Z.idx ψ χ hψ
  have h1 := katoNATHMap_comp M (katoShapCont D Z.hcL) (katoShapCont D Z.hcL)
    (katoRTTwistRep_cont χ hχ) (katoShapMul_equivariant Z.L.L (katoL1Rep W Z.L) D g) hφ 1 x
  have h2 := katoNATHMap_congr M (katoShapCont D Z.hcL) (katoRTTwistRep_cont χ hχ)
    ((katoShapMul_equivariant Z.L.L (katoL1Rep W Z.L) D g).comp hφ) (hφ.units_smul (ψ g))
    (katoPhiLat_comp_mul Z.L Z.cE Z.idx ψ g) 1
  have h3 := katoNATHMap_units_smul M (katoShapCont D Z.hcL) (katoRTTwistRep_cont χ hχ) hφ
    (ψ g) 1 x
  change katoNATHMap M _ _ hφ 1 (katoNATHMap M _ _ _ 1 x) = ((ψ g : ℤˣ) : ℤ) • katoNATHMap M _ _ hφ 1 x
  rw [← h1, h2, h3]

/-- `Φ_{ψ ∘ res} = Φ_ψ ∘ 𝐇¹(proj)` for `D ∣ D'`. -/
theorem katoPhiH_projH {D D' : ℕ+} (h : (D : ℕ) ∣ D') (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) (hψ' : ∀ σ, χ σ = (ψ.comp (ZMod.unitsMap h)) (katoCycD D' σ))
    (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) Z.hcL M D') :
    katoPhiH Z χ hχ D' (ψ.comp (ZMod.unitsMap h)) hψ' x =
      katoPhiH Z χ hχ D ψ hψ (katoShapProjH Z.L.L (katoL1Rep W Z.L) Z.hcL M h x) := by
  have hφ := katoPhiLat_equivariant Z.L Z.cE Z.idx ψ χ hψ
  have h1 := katoNATHMap_comp M (katoShapCont D' Z.hcL) (katoShapCont D Z.hcL)
    (katoRTTwistRep_cont χ hχ) (katoShapProj_equivariant Z.L.L (katoL1Rep W Z.L) h) hφ 1 x
  have h2 := katoNATHMap_congr M (katoShapCont D' Z.hcL) (katoRTTwistRep_cont χ hχ)
    ((katoShapProj_equivariant Z.L.L (katoL1Rep W Z.L) h).comp hφ)
    (katoPhiLat_equivariant Z.L Z.cE Z.idx (ψ.comp (ZMod.unitsMap h)) χ hψ')
    (katoPhiLat_comp_proj Z.L Z.cE Z.idx h ψ) 1
  change katoNATHMap M _ _ _ 1 x = katoNATHMap M _ _ hφ 1 (katoNATHMap M _ _ _ 1 x)
  rw [← h1, h2]

/-- `ψ(ℓ)` as an element of `ℤ₂`. -/
def katoPsiAt {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (ℓ : ℕ) : ℤ_[2] :=
  (((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) : ℤ_[2])

/-- The Euler factor in `fullIwasawaRing` (`1` for even `ℓ`). -/
def katoEulerFullD (a : ℤ) (c : ℤ_[2]) (ℓ : ℕ) : fullIwasawaRing :=
  if hℓ : Odd ℓ then katoEulerFull a c ℓ hℓ else 1

theorem int_units_cast_sq (u : ℤˣ) {R : Type} [Ring R] : ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- **`Φ_ψ ∘ σ_ℓ⁻¹ = ψ(ℓ)[ℓ]⁻¹ Φ_ψ`.** -/
theorem katoPhiH_frobInv (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (ℓ : ℕ) (hℓ : Odd ℓ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) Z.hcL M D) :
    katoPhiH Z χ hχ D ψ hψ (katoFrobInvOp Z.L.L (katoL1Rep W Z.L) Z.hcL M D ℓ x) =
      ((((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) *
        (((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) : fullIwasawaRing)) • katoPhiH Z χ hχ D ψ hψ x := by
  simp only [katoFrobInvOp, hℓ, ↓reduceDIte]
  rw [LinearMap.smul_apply, map_smul, katoPhiH_mulH, map_inv,
    Int.units_inv_eq_self, mul_smul, Int.cast_smul_eq_zsmul]

/-- **`Φ_ψ ∘ P_ℓ(ℓ⁻¹σ_ℓ⁻¹) = katoEulerFull a (ψ ℓ) ℓ · Φ_ψ`.** -/
theorem katoPhiH_euler (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (a : ℤ) (ℓ : ℕ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) Z.hcL M D) :
    katoPhiH Z χ hχ D ψ hψ (katoEulerOp Z.L.L (katoL1Rep W Z.L) Z.hcL M D a ℓ x) =
      katoEulerFullD a (katoPsiAt ψ ℓ) ℓ • katoPhiH Z χ hχ D ψ hψ x := by
  by_cases hℓ : Odd ℓ
  · simp only [katoEulerOp, katoEulerFullD, hℓ, ↓reduceDIte]
    set F := katoFrobInvOp Z.L.L (katoL1Rep W Z.L) Z.hcL M D ℓ
    set k := (((fullFrobUnit ℓ hℓ)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing)
    set c := (((ψ (katoUnitMod D ℓ) : ℤˣ) : ℤ) : fullIwasawaRing)
    have hc : c * c = 1 := int_units_cast_sq _
    have hF : ∀ y, katoPhiH Z χ hχ D ψ hψ (F y) = (k * c) • katoPhiH Z χ hχ D ψ hψ y :=
      fun y => katoPhiH_frobInv Z D ψ hψ ℓ hℓ y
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
theorem katoPhiH_eulerProd (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (a : ℕ → ℤ) (S : Finset ℕ) (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) Z.hcL M D) :
    katoPhiH Z χ hχ D ψ hψ (katoEulerProd Z.L.L (katoL1Rep W Z.L) Z.hcL M D a S x) =
      (S.toList.map fun ℓ => katoEulerFullD (a ℓ) (katoPsiAt ψ ℓ) ℓ).prod •
        katoPhiH Z χ hχ D ψ hψ x := by
  rw [katoEulerProd]
  induction S.toList generalizing x with
  | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Module.End.one_apply,
      one_smul]
  | cons ℓ l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, katoPhiH_euler, ih, smul_smul,
      List.map_cons, List.prod_cons]

/-- **(E.1) in the twisted module, from Kato's norm relation.** For `D ∣ D'` admissible
(`D'` odd, squarefree, prime to `c d_s`) and `χ = ψ ∘ κ_D`:
`Φ_{ψ∘res}(z_{D'}) = (∏_{ℓ ∈ prime(D') \ prime(2DN)} (1 − a_ℓψ(ℓ)ℓ⁻¹[ℓ]⁻¹ + ℓ⁻¹[ℓ]⁻²)) · Φ_ψ(z_D)`. -/
theorem katoE1_twisted (hP : KatoProp812 Z) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hsq : Squarefree (D' : ℕ)) (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoPhiH Z χ hχ D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) (Z.z D') =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoPhiH Z χ hχ D ψ hψ (Z.z D) := by
  rw [katoPhiH_projH Z h ψ hψ, hP D D' h hodd hsq hcop, katoPhiH_eulerProd]

end E1

end ZInQ.Manuscript.RC.KatoSupport

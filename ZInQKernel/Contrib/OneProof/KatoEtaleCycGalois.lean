import ZInQKernel.Contrib.OneProof.KatoEtaleCycTower
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisCover

/-! # The cyclotomic `2`-tower as finite étale Galois covers

For `Kn n = ℚ(ζ_{2^{n+2}})` with Galois group `G n = Gal(Kn n / ℚ)`, the group `G n` acts on
`Yn n = Spec 𝓞 (Kn n)[1/2]` over `Spec 𝓞 ℚ[1/2]`, and `∐_{G n} Yn n ≅ Yn n ×_Y Yn n`.

Ring level: with `A = 𝓞 (Kn n)[1/s]`, `R = 𝓞 ℚ[1/s]` (`2 ∣ s`), the map
`A ⊗_R A → ∏_σ A`, `a ⊗ b ↦ (a σ⁻¹(b))_σ`, is `A`-linear; in the `A`-basis `1 ⊗ ζ^j` of the
source it is the Vandermonde matrix of the conjugates `σ⁻¹(ζ)`, whose differences are units of
`A` (each `1 - ξ`, `ξ ≠ 1` a `2`-power root of unity, divides `2`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open NumberField TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

/-- The Galois group `Gal(Kn n / ℚ)`. -/
abbrev katoTowG (n : ℕ) : Type := Kn n ≃ₐ[ℚ] Kn n

/-- `Kn n / ℚ` is Galois. -/
instance katoTowIsGalois (n : ℕ) : IsGalois ℚ (Kn n) :=
  IsCyclotomicExtension.isGalois {2 ^ (n + 2)} ℚ (Kn n)

/-- `Gal(Kn n / ℚ)` is finite. -/
instance katoTowGFinite (n : ℕ) : Finite (katoTowG n) := inferInstance

section Units

/-- In a domain where `2` is a unit, two distinct `2`-power roots of unity differ by a unit. -/
theorem katoTow_isUnit_sub {A : Type*} [CommRing A] [IsDomain A] (h2 : IsUnit (2 : A))
    {m : ℕ} {x y : A} (hx : x ^ (2 ^ m) = 1) (hy : y ^ (2 ^ m) = 1) (hxy : x ≠ y) :
    IsUnit (x - y) := by
  obtain ⟨v, rfl⟩ := IsUnit.of_pow_eq_one hx (by positivity)
  set ξ := y * ↑v⁻¹ with hξ
  have hv : v ^ (2 ^ m) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hx, Units.val_one])
  have hξm : ξ ^ (2 ^ m) = 1 := by
    rw [hξ, mul_pow, hy, one_mul, ← Units.val_pow_eq_pow_val, inv_pow, hv, inv_one,
      Units.val_one]
  have hξ1 : ξ ≠ 1 := by
    intro h
    apply hxy
    rw [hξ] at h
    calc (v : A) = 1 * v := (one_mul _).symm
      _ = y * ↑v⁻¹ * v := by rw [h]
      _ = y := by rw [mul_assoc, Units.inv_mul, mul_one]
  have hex : ∃ i, ξ ^ (2 ^ i) = 1 := ⟨m, hξm⟩
  classical
  set i := Nat.find hex with hi
  have hi0 : i ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hi, h0, pow_zero, pow_one] at this
    exact hξ1 this
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set η := ξ ^ (2 ^ j) with hη
  have hη2 : η * η = 1 := by
    rw [hη, ← pow_add, ← two_mul, ← pow_succ', ← hj, hi]
    exact Nat.find_spec hex
  have hη1 : η ≠ 1 := Nat.find_min hex (by omega : j < i)
  have hηm : η = -1 := (mul_self_eq_one_iff.mp hη2).resolve_left hη1
  have hdvd : 1 - ξ ∣ 2 := by
    have := sub_dvd_pow_sub_pow (1 : A) ξ (2 ^ j)
    rw [one_pow, ← hη, hηm, sub_neg_eq_add] at this
    convert this using 1
    norm_num
  have hu1 : IsUnit (1 - ξ) := isUnit_of_dvd_unit hdvd h2
  have : (v : A) - y = v * (1 - ξ) := by
    rw [hξ, mul_sub, mul_one, mul_comm y, ← mul_assoc, Units.mul_inv, one_mul]
  rw [this]
  exact v.isUnit.mul hu1

end Units

section Act

variable (n : ℕ)

/-- The restriction of `σ ∈ Gal(Kn n / ℚ)` to `𝓞 (Kn n)`. -/
def katoTowIntAut (σ : katoTowG n) : 𝓞 (Kn n) ≃ₐ[𝓞 ℚ] 𝓞 (Kn n) :=
  RingOfIntegers.mapAlgEquiv σ

theorem katoTowIntAut_coe (σ : katoTowG n) (x : 𝓞 (Kn n)) :
    ((katoTowIntAut n σ x : 𝓞 (Kn n)) : Kn n) = σ (x : Kn n) := rfl

theorem katoTowIntAut_mul (σ τ : katoTowG n) (x : 𝓞 (Kn n)) :
    katoTowIntAut n (σ * τ) x = katoTowIntAut n σ (katoTowIntAut n τ x) := rfl

theorem katoTowIntAut_one (x : 𝓞 (Kn n)) : katoTowIntAut n 1 x = x := rfl

variable {n} {s : 𝓞 ℚ} {u : 𝓞 (Kn n)} (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u)
include hu

theorem katoTowIntAut_fix (σ : katoTowG n) : katoTowIntAut n σ u = u := by
  rw [← hu]
  exact (katoTowIntAut n σ).commutes s

theorem katoTow_powers_le (σ : katoTowG n) :
    Submonoid.powers u ≤ (Submonoid.powers u).comap
      ((katoTowIntAut n σ : 𝓞 (Kn n) ≃ₐ[𝓞 ℚ] 𝓞 (Kn n)) : 𝓞 (Kn n) →+* 𝓞 (Kn n)) :=
  Submonoid.powers_le.mpr (by
    rw [Submonoid.mem_comap]
    change katoTowIntAut n σ u ∈ _
    rw [katoTowIntAut_fix hu]
    exact Submonoid.mem_powers u)

/-- The automorphism of `𝓞 (Kn n)[1/u]` induced by `σ`. -/
def katoTowLocAut (σ : katoTowG n) : Localization.Away u →+* Localization.Away u :=
  IsLocalization.map (Localization.Away u)
    ((katoTowIntAut n σ : 𝓞 (Kn n) ≃ₐ[𝓞 ℚ] 𝓞 (Kn n)) : 𝓞 (Kn n) →+* 𝓞 (Kn n))
    (katoTow_powers_le hu σ)

theorem katoTowLocAut_algebraMap (σ : katoTowG n) (x : 𝓞 (Kn n)) :
    katoTowLocAut hu σ (algebraMap (𝓞 (Kn n)) (Localization.Away u) x) =
      algebraMap (𝓞 (Kn n)) (Localization.Away u) (katoTowIntAut n σ x) :=
  IsLocalization.map_eq _ _

theorem katoTowLocAut_mul (σ τ : katoTowG n) :
    katoTowLocAut hu (σ * τ) = (katoTowLocAut hu σ).comp (katoTowLocAut hu τ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers u)
  ext x
  simp only [RingHom.comp_apply, katoTowLocAut_algebraMap, katoTowIntAut_mul]

theorem katoTowLocAut_one : katoTowLocAut hu 1 = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers u)
  ext x
  simp only [RingHom.comp_apply, katoTowLocAut_algebraMap, katoTowIntAut_one, RingHom.id_apply]

variable [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]

theorem katoTowLocAut_comm (σ : katoTowG n) :
    (katoTowLocAut hu σ).comp (algebraMap (Localization.Away s) (Localization.Away u)) =
      algebraMap (Localization.Away s) (Localization.Away u) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext x
  simp only [RingHom.comp_apply]
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 (Kn n)),
    katoTowLocAut_algebraMap, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

/-- `σ⁻¹` as an `𝓞 ℚ[1/s]`-algebra map of `𝓞 (Kn n)[1/u]` (used for the left action). -/
def katoTowLocAlg (σ : katoTowG n) :
    Localization.Away u →ₐ[Localization.Away s] Localization.Away u :=
  { katoTowLocAut hu σ⁻¹ with
    commutes' r := RingHom.congr_fun (katoTowLocAut_comm hu σ⁻¹) r }

/-- The left action of `G n` on `Spec 𝓞 (Kn n)[1/u]`: `σ ↦ Spec (σ⁻¹)`. -/
def katoTowActOf (σ : katoTowG n) :
    Spec (CommRingCat.of (Localization.Away u)) ⟶ Spec (CommRingCat.of (Localization.Away u)) :=
  Spec.map (CommRingCat.ofHom (katoTowLocAut hu σ⁻¹))

theorem katoTowActOf_comp (σ : katoTowG n) :
    katoTowActOf hu σ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (Localization.Away s) (Localization.Away u))) =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away s) (Localization.Away u))) := by
  rw [katoTowActOf, ← Spec.map_comp, ← CommRingCat.ofHom_comp, katoTowLocAut_comm]

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoTowActOf_one : katoTowActOf hu 1 = 𝟙 _ := by
  rw [katoTowActOf, inv_one, katoTowLocAut_one]
  exact Spec.map_id _

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoTowActOf_mul (σ τ : katoTowG n) :
    katoTowActOf hu (σ * τ) = katoTowActOf hu τ ≫ katoTowActOf hu σ := by
  rw [katoTowActOf, katoTowActOf, katoTowActOf, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    mul_inv_rev, katoTowLocAut_mul]

end Act

section Graph

variable {n : ℕ} {s : 𝓞 ℚ} {u : 𝓞 (Kn n)} (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u)
  [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]
include hu

/-- The `σ`-component `a ⊗ b ↦ a σ⁻¹(b)` of the graph map. -/
def katoTowGraphComp (σ : katoTowG n) :
    Localization.Away u ⊗[Localization.Away s] Localization.Away u →ₐ[Localization.Away u]
      Localization.Away u :=
  AlgHom.liftEquiv (Localization.Away s) (Localization.Away u) (Localization.Away u)
    (Localization.Away u) (katoTowLocAlg hu σ)

theorem katoTowGraphComp_tmul (σ : katoTowG n) (a b : Localization.Away u) :
    katoTowGraphComp hu σ (a ⊗ₜ b) = a * katoTowLocAut hu σ⁻¹ b := rfl

/-- The graph map `A ⊗_R A → ∏_σ A`, `a ⊗ b ↦ (a σ⁻¹(b))_σ`. -/
def katoTowGraphRing :
    Localization.Away u ⊗[Localization.Away s] Localization.Away u →ₐ[Localization.Away u]
      (katoTowG n → Localization.Away u) :=
  AlgHom.pi fun σ => katoTowGraphComp hu σ

theorem katoTowGraphRing_tmul (σ : katoTowG n) (a b : Localization.Away u) :
    katoTowGraphRing hu (a ⊗ₜ b) σ = a * katoTowLocAut hu σ⁻¹ b := rfl

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoTow_isLocalization :
    IsLocalization (Algebra.algebraMapSubmonoid (𝓞 (Kn n)) (Submonoid.powers s))
      (Localization.Away u) := by
  have hM : Algebra.algebraMapSubmonoid (𝓞 (Kn n)) (Submonoid.powers s) =
      Submonoid.powers u := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers, hu]
  rw [hM]
  infer_instance

/-- The `𝓞 ℚ[1/s]`-basis `ζ^j` of `𝓞 (Kn n)[1/u]`. -/
def katoTowBasis :
    Module.Basis (Fin (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ
      (Kn n)).integralPowerBasis.dim) (Localization.Away s) (Localization.Away u) :=
  letI := katoTow_isLocalization hu
  (katoCycBasis n).localizationLocalization (Localization.Away s) (Submonoid.powers s)
    (Localization.Away u)

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] hu in
theorem katoCycBasis_apply' (j : Fin (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ
      (Kn n)).integralPowerBasis.dim) :
    katoCycBasis n j = katoCycZeta n ^ (j : ℕ) := by
  rw [katoCycBasis, Module.Basis.mapCoeffs_apply, PowerBasis.basis_eq_pow,
    IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

theorem katoTowBasis_apply (j : Fin (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ
      (Kn n)).integralPowerBasis.dim) :
    katoTowBasis hu j = algebraMap (𝓞 (Kn n)) (Localization.Away u) (katoCycZeta n ^ (j : ℕ)) := by
  let := katoTow_isLocalization hu
  rw [katoTowBasis, Module.Basis.localizationLocalization_apply, katoCycBasis_apply']

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] hu in
theorem katoTow_card :
    Fintype.card (katoTowG n) = (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ
      (Kn n)).integralPowerBasis.dim := by
  rw [IsPrimitiveRoot.integralPowerBasis_dim, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,
    IsCyclotomicExtension.finrank (Kn n) (cyclotomic.irreducible_rat (n := 2 ^ (n + 2)) (by positivity))]

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] hu in
theorem katoCycZeta_pow : katoCycZeta n ^ (2 ^ (n + 2)) = 1 :=
  (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).toInteger_isPrimitiveRoot.pow_eq_one

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] hu in
theorem katoTowIntAut_zeta_injective :
    Function.Injective fun σ : katoTowG n => katoTowIntAut n σ (katoCycZeta n) := by
  intro σ τ h
  have hK : σ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      τ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) :=
    congrArg (fun x : 𝓞 (Kn n) => (x : Kn n)) h
  apply AlgEquiv.coe_toAlgHom_injective
  apply ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen]
  exact hK

theorem katoTowGraphRing_bijective (hu0 : u ≠ 0) (h2 : (2 : 𝓞 (Kn n)) ∣ u) :
    Function.Bijective (katoTowGraphRing hu) := by
  classical
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hu0
  have : IsDomain (Localization.Away u) := IsLocalization.isDomain_localization hle
  have h2A : IsUnit (2 : Localization.Away u) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u
    rw [← map_ofNat (algebraMap (𝓞 (Kn n)) (Localization.Away u)) 2]
    exact isUnit_of_dvd_unit (map_dvd _ h2) this
  have hinj : Function.Injective (algebraMap (𝓞 (Kn n)) (Localization.Away u)) :=
    IsLocalization.injective _ hle
  let e := Fintype.equivFinOfCardEq (katoTow_card (n := n))
  let v : katoTowG n → Localization.Away u := fun σ =>
    algebraMap (𝓞 (Kn n)) (Localization.Away u) (katoTowIntAut n σ⁻¹ (katoCycZeta n))
  have hvpow : ∀ σ, v σ ^ (2 ^ (n + 2)) = 1 := by
    intro σ
    simp only [v]
    rw [← map_pow, ← map_pow, katoCycZeta_pow, map_one, map_one]
  have hvinj : Function.Injective v := by
    intro σ τ h
    exact inv_injective (katoTowIntAut_zeta_injective (hinj h))
  let Mx : Matrix (katoTowG n) (katoTowG n) (Localization.Away u) := fun σ τ => v σ ^ (e τ : ℕ)
  have hdet : IsUnit Mx.det := by
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    have : Mx.submatrix e.symm e.symm = Matrix.vandermonde (v ∘ e.symm) := by
      ext i j
      rw [Matrix.vandermonde_apply]
      change v (e.symm i) ^ ((e (e.symm j) : Fin _) : ℕ) = (v ∘ e.symm) i ^ (j : ℕ)
      rw [Equiv.apply_symm_apply]
      rfl
    rw [this, Matrix.det_vandermonde, IsUnit.prod_iff]
    intro i _
    rw [IsUnit.prod_iff]
    intro j hj
    refine katoTow_isUnit_sub h2A (hvpow _) (hvpow _) ?_
    intro hij
    have := e.symm.injective (hvinj hij)
    rw [Finset.mem_Ioi] at hj
    exact absurd this (ne_of_gt hj)
  have hM : IsUnit Mx := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  let bT := (Algebra.TensorProduct.basis (Localization.Away u) (katoTowBasis hu)).reindex e.symm
  have key : ∀ τ : katoTowG n, katoTowGraphRing hu (bT τ) = Mx.mulVec (Pi.single τ 1) := by
    intro τ
    ext σ
    rw [Matrix.mulVec_single]
    simp only [bT, Module.Basis.reindex_apply, Equiv.symm_symm, Algebra.TensorProduct.basis_apply,
      katoTowGraphRing_tmul, katoTowBasis_apply, one_mul, Mx]
    rw [katoTowLocAut_algebraMap, map_pow, map_pow, MulOpposite.op_one, one_smul]
    rfl
  have hlin : (katoTowGraphRing hu).toLinearMap = Mx.mulVecLin ∘ₗ bT.equivFun.toLinearMap :=
    bT.ext fun τ => by
      have hτ : bT.equivFun (bT τ) = Pi.single τ 1 := by
        rw [← Basis.equivFun_symm_single, LinearEquiv.apply_symm_apply]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hτ,
        Matrix.mulVecLin_apply, AlgHom.toLinearMap_apply, key]
  have hfun : ⇑(katoTowGraphRing hu) = Mx.mulVec ∘ bT.equivFun := by
    funext x
    exact LinearMap.congr_fun hlin x
  rw [hfun]
  exact (show Function.Bijective Mx.mulVec from
    ⟨Matrix.mulVec_injective_of_isUnit hM, Matrix.mulVec_surjective_iff_isUnit.mpr hM⟩).comp
    bT.equivFun.bijective

end Graph

section Scheme

variable {n : ℕ} {s : 𝓞 ℚ} {u : 𝓞 (Kn n)} (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u)
  [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]
include hu

/-- The `σ`-component of the graph map as a ring map. -/
abbrev katoTowGraphCompRing (σ : katoTowG n) :
    Localization.Away u ⊗[Localization.Away s] Localization.Away u →+* Localization.Away u :=
  (Pi.evalRingHom (fun _ : katoTowG n => Localization.Away u) σ).comp
    (katoTowGraphRing hu).toRingHom

theorem katoTowGraphCompRing_left (σ : katoTowG n) :
    (katoTowGraphCompRing hu σ).comp Algebra.TensorProduct.includeLeftRingHom =
      RingHom.id _ := by
  ext a
  change katoTowGraphRing hu (a ⊗ₜ 1) σ = a
  rw [katoTowGraphRing_tmul, map_one, mul_one]

theorem katoTowGraphCompRing_right (σ : katoTowG n) :
    (katoTowGraphCompRing hu σ).comp
      (Algebra.TensorProduct.includeRight : Localization.Away u →ₐ[Localization.Away s]
        Localization.Away u ⊗[Localization.Away s] Localization.Away u).toRingHom =
      katoTowLocAut hu σ⁻¹ := by
  ext b
  change katoTowGraphRing hu (1 ⊗ₜ b) σ = _
  rw [katoTowGraphRing_tmul, one_mul]

theorem katoTowGraph_lift (σ : katoTowG n) :
    pullback.lift (𝟙 _) (katoTowActOf hu σ) (by rw [Category.id_comp, katoTowActOf_comp hu]) =
      Spec.map (CommRingCat.ofHom (katoTowGraphCompRing hu σ)) ≫
        (pullbackSpecIso (Localization.Away s) (Localization.Away u)
          (Localization.Away u)).inv := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, katoTowGraphCompRing_left, CommRingCat.ofHom_id, Spec.map_id]
  · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (katoTowGraphCompRing_right hu σ).symm

theorem katoTowGraph_desc :
    Sigma.desc (fun σ : katoTowG n => pullback.lift (𝟙 _) (katoTowActOf hu σ)
      (by rw [Category.id_comp, katoTowActOf_comp hu])) =
      sigmaSpec (fun _ : katoTowG n => CommRingCat.of (Localization.Away u)) ≫
        Spec.map (CommRingCat.ofHom (katoTowGraphRing hu).toRingHom) ≫
        (pullbackSpecIso (Localization.Away s) (Localization.Away u)
          (Localization.Away u)).inv := by
  apply Sigma.hom_ext
  intro σ
  rw [Sigma.ι_comp_desc, ι_sigmaSpec_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    katoTowGraph_lift]

theorem katoTowGraph_isIso (hu0 : u ≠ 0) (h2 : (2 : 𝓞 (Kn n)) ∣ u) :
    IsIso (Sigma.desc (fun σ : katoTowG n => pullback.lift (𝟙 _) (katoTowActOf hu σ)
      (by rw [Category.id_comp, katoTowActOf_comp hu]))) := by
  rw [katoTowGraph_desc hu]
  have : IsIso (CommRingCat.ofHom (katoTowGraphRing hu).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (katoTowGraphRing_bijective hu hu0 h2)
  infer_instance

/-- The cyclotomic layer `Spec 𝓞 (Kn n)[1/u] → Spec 𝓞 ℚ[1/s]` as a Galois cover with group
`Gal(Kn n / ℚ)`. -/
def katoTowCoverOf (hu0 : u ≠ 0) (h2 : (2 : 𝓞 (Kn n)) ∣ u) :
    EtaleGaloisCover (Spec.map (CommRingCat.ofHom
      (algebraMap (Localization.Away s) (Localization.Away u)))) (katoTowG n) where
  act := katoTowActOf hu
  act_comp := katoTowActOf_comp hu
  act_one := katoTowActOf_one hu
  act_mul := katoTowActOf_mul hu
  graph_isIso := katoTowGraph_isIso hu hu0 h2

end Scheme

section Covers

variable (n : ℕ)

/-- `Y = Spec 𝓞 ℚ[1/2]`. -/
abbrev katoTowY : Scheme := Spec (CommRingCat.of (Localization.Away (2 : 𝓞 ℚ)))

/-- `Yn n = Spec 𝓞 (Kn n)[1/2]`. -/
abbrev katoTowYn : Scheme := Spec (CommRingCat.of (Localization.Away (2 : 𝓞 (Kn n))))

/-- `π n : Yn n ⟶ Y`. -/
abbrev katoTowPi : katoTowYn n ⟶ katoTowY :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n)))))

/-- `U = Spec 𝓞 ℚ[1/(2M)]`. -/
abbrev katoTowU (M : ℕ) : Scheme := Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))))

/-- `Un n M = Spec 𝓞 (Kn n)[1/(2M)]`. -/
abbrev katoTowUn (M : ℕ) : Scheme :=
  Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))))

/-- `πU n M : Un n M ⟶ U M`. -/
abbrev katoTowPiU (M : ℕ) : katoTowUn n M ⟶ katoTowU M :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
    (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))))

/-- The action of `σ ∈ Gal(Kn n / ℚ)` on `Yn n`. -/
def katoTowAct (σ : katoTowG n) : katoTowYn n ⟶ katoTowYn n :=
  katoTowActOf (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2) σ

/-- The action of `σ ∈ Gal(Kn n / ℚ)` on `Un n M`. -/
def katoTowActFull (M : ℕ) (σ : katoTowG n) : katoTowUn n M ⟶ katoTowUn n M :=
  katoTowActOf (katoCyc_twoM_eq n M) σ

/-- **`Yn n → Y` is a finite étale Galois cover with group `Gal(Kn n / ℚ)`.** -/
def katoTowCover : EtaleGaloisCover (katoTowPi n) (katoTowG n) :=
  katoTowCoverOf (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2) two_ne_zero dvd_rfl

theorem katoTowCover_act (σ : katoTowG n) : (katoTowCover n).act σ = katoTowAct n σ := rfl

/-- **`Un n M → U M` is a finite étale Galois cover with group `Gal(Kn n / ℚ)`.** -/
def katoTowCoverFull (M : ℕ) [NeZero M] : EtaleGaloisCover (katoTowPiU n M) (katoTowG n) :=
  katoTowCoverOf (katoCyc_twoM_eq n M)
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))) (dvd_mul_right 2 _)

theorem katoTowCoverFull_act (M : ℕ) [NeZero M] (σ : katoTowG n) :
    (katoTowCoverFull n M).act σ = katoTowActFull n M σ := rfl

end Covers

section TowerField

variable (n : ℕ)

theorem katoTowZetaSq_isPrimitiveRoot :
    IsPrimitiveRoot ((IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (Kn (n + 1))) ^ 2)
      (2 ^ (n + 2)) :=
  (IsCyclotomicExtension.zeta_spec (2 ^ (n + 1 + 2)) ℚ (Kn (n + 1))).pow (by positivity)
    (by ring)

theorem katoTowZetaSq_aeval :
    aeval ((IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (Kn (n + 1))) ^ 2)
      (minpoly ℚ ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).gen) =
      0 := by
  rw [IsPrimitiveRoot.powerBasis_gen, ← cyclotomic_eq_minpoly_rat
    (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)) (by positivity), aeval_def,
    eval₂_eq_eval_map, map_cyclotomic]
  exact (katoTowZetaSq_isPrimitiveRoot n).isRoot_cyclotomic (by positivity)

/-- The tower embedding `Kn n → Kn (n+1)`, `ζ_{2^{n+2}} ↦ ζ_{2^{n+3}}^2`. -/
def katoTowEmb : Kn n →ₐ[ℚ] Kn (n + 1) :=
  ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).lift
    ((IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (Kn (n + 1))) ^ 2) (katoTowZetaSq_aeval n)

theorem katoTowEmb_zeta :
    katoTowEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      (IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (Kn (n + 1))) ^ 2 := by
  have := PowerBasis.lift_gen _ _ (katoTowZetaSq_aeval n)
  rw [IsPrimitiveRoot.powerBasis_gen] at this
  exact this

/-- `Kn (n+1)` as a `Kn n`-algebra via `katoTowEmb`. -/
instance katoTowAlgebraK : Algebra (Kn n) (Kn (n + 1)) := (katoTowEmb n).toRingHom.toAlgebra

theorem katoTowAlgebraK_algebraMap (x : Kn n) :
    algebraMap (Kn n) (Kn (n + 1)) x = katoTowEmb n x := rfl

instance katoTowScalarTowerK : IsScalarTower ℚ (Kn n) (Kn (n + 1)) :=
  IsScalarTower.of_algebraMap_eq fun x => ((katoTowEmb n).commutes x).symm

/-- Restriction `Gal(Kn (n+1) / ℚ) → Gal(Kn n / ℚ)`. -/
def katoTowRes : katoTowG (n + 1) →* katoTowG n := AlgEquiv.restrictNormalHom (Kn n)

theorem katoTowRes_surjective : Function.Surjective (katoTowRes n) :=
  AlgEquiv.restrictNormalHom_surjective (Kn (n + 1))

theorem katoTowRes_commutes (γ : katoTowG (n + 1)) (x : Kn n) :
    katoTowEmb n (katoTowRes n γ x) = γ (katoTowEmb n x) :=
  AlgEquiv.restrictNormal_commutes γ (Kn n) x

theorem katoTowIntAut_res (γ : katoTowG (n + 1)) (x : 𝓞 (Kn n)) :
    katoTowIntAut (n + 1) γ (algebraMap (𝓞 (Kn n)) (𝓞 (Kn (n + 1))) x) =
      algebraMap (𝓞 (Kn n)) (𝓞 (Kn (n + 1))) (katoTowIntAut n (katoTowRes n γ) x) :=
  RingOfIntegers.ext (katoTowRes_commutes n γ x).symm

end TowerField

section TowerLoc

variable {n : ℕ} {s : 𝓞 ℚ} {u : 𝓞 (Kn n)} {u' : 𝓞 (Kn (n + 1))}
  (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u) (hu' : algebraMap (𝓞 ℚ) (𝓞 (Kn (n + 1))) s = u')
include hu hu'

theorem katoTowRel_fix : algebraMap (𝓞 (Kn n)) (𝓞 (Kn (n + 1))) u = u' := by
  rw [← hu, ← hu', ← IsScalarTower.algebraMap_apply]

/-- `𝓞 (Kn n)[1/u] → 𝓞 (Kn (n+1))[1/u']`. -/
def katoTowRelRingOf : Localization.Away u →+* Localization.Away u' :=
  IsLocalization.map (Localization.Away u') (algebraMap (𝓞 (Kn n)) (𝓞 (Kn (n + 1))))
    (show Submonoid.powers u ≤ (Submonoid.powers u').comap
        (algebraMap (𝓞 (Kn n)) (𝓞 (Kn (n + 1)))) from
      Submonoid.powers_le.mpr (by
        rw [Submonoid.mem_comap, katoTowRel_fix hu hu']
        exact Submonoid.mem_powers u'))

theorem katoTowRelRingOf_algebraMap (x : 𝓞 (Kn n)) :
    katoTowRelRingOf hu hu' (algebraMap (𝓞 (Kn n)) (Localization.Away u) x) =
      algebraMap (𝓞 (Kn (n + 1))) (Localization.Away u')
        (algebraMap (𝓞 (Kn n)) (𝓞 (Kn (n + 1))) x) :=
  IsLocalization.map_eq _ _

theorem katoTowRelRingOf_act (γ : katoTowG (n + 1)) :
    (katoTowLocAut hu' γ).comp (katoTowRelRingOf hu hu') =
      (katoTowRelRingOf hu hu').comp (katoTowLocAut hu (katoTowRes n γ)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers u)
  ext x
  simp only [RingHom.comp_apply, katoTowRelRingOf_algebraMap, katoTowLocAut_algebraMap,
    katoTowIntAut_res]

theorem katoTowActOf_rel (γ : katoTowG (n + 1)) :
    katoTowActOf hu' γ ≫ Spec.map (CommRingCat.ofHom (katoTowRelRingOf hu hu')) =
      Spec.map (CommRingCat.ofHom (katoTowRelRingOf hu hu')) ≫
        katoTowActOf hu (katoTowRes n γ) := by
  rw [katoTowActOf, katoTowActOf, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← map_inv, katoTowRelRingOf_act]

theorem katoTowRelRingOf_comm [Algebra (Localization.Away s) (Localization.Away u)]
    [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]
    [Algebra (Localization.Away s) (Localization.Away u')]
    [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u')] :
    (katoTowRelRingOf hu hu').comp (algebraMap (Localization.Away s) (Localization.Away u)) =
      algebraMap (Localization.Away s) (Localization.Away u') := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext x
  simp only [RingHom.comp_apply]
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 (Kn n)),
    katoTowRelRingOf_algebraMap, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end TowerLoc

section TowerMaps

variable (n : ℕ)

/-- `𝓞 (Kn (n+1))[1/2]` as an `𝓞 (Kn n)[1/2]`-algebra. -/
instance katoTowRelAlgebra :
    Algebra (Localization.Away (2 : 𝓞 (Kn n))) (Localization.Away (2 : 𝓞 (Kn (n + 1)))) :=
  (katoTowRelRingOf (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2)
    (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn (n + 1)))) 2)).toAlgebra

/-- `𝓞 (Kn (n+1))[1/(2M)]` as an `𝓞 (Kn n)[1/(2M)]`-algebra. -/
instance katoTowRelAlgebraFull (M : ℕ) :
    Algebra (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
      (Localization.Away ((2 : 𝓞 (Kn (n + 1))) * (M : 𝓞 (Kn (n + 1))))) :=
  (katoTowRelRingOf (katoCyc_twoM_eq n M) (katoCyc_twoM_eq (n + 1) M)).toAlgebra

instance katoTowRelScalarTower :
    IsScalarTower (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n)))
      (Localization.Away (2 : 𝓞 (Kn (n + 1)))) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (RingHom.congr_fun (katoTowRelRingOf_comm (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2)
      (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn (n + 1)))) 2)) x).symm

instance katoTowRelScalarTowerFull (M : ℕ) :
    IsScalarTower (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
      (Localization.Away ((2 : 𝓞 (Kn (n + 1))) * (M : 𝓞 (Kn (n + 1))))) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (RingHom.congr_fun (katoTowRelRingOf_comm (katoCyc_twoM_eq n M)
      (katoCyc_twoM_eq (n + 1) M)) x).symm

instance katoTowRelEtale :
    Algebra.Etale (Localization.Away (2 : 𝓞 (Kn n))) (Localization.Away (2 : 𝓞 (Kn (n + 1)))) :=
  Algebra.Etale.of_restrictScalars (Localization.Away (2 : 𝓞 ℚ)) _ _

instance katoTowRelEtaleFull (M : ℕ) :
    Algebra.Etale (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
      (Localization.Away ((2 : 𝓞 (Kn (n + 1))) * (M : 𝓞 (Kn (n + 1))))) :=
  Algebra.Etale.of_restrictScalars (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) _ _

instance katoTowRelFinite :
    Module.Finite (Localization.Away (2 : 𝓞 (Kn n))) (Localization.Away (2 : 𝓞 (Kn (n + 1)))) :=
  Module.Finite.of_restrictScalars_finite (Localization.Away (2 : 𝓞 ℚ)) _ _

instance katoTowRelFiniteFull (M : ℕ) :
    Module.Finite (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
      (Localization.Away ((2 : 𝓞 (Kn (n + 1))) * (M : 𝓞 (Kn (n + 1))))) :=
  Module.Finite.of_restrictScalars_finite (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) _ _

/-- The tower map `πrel n : Yn (n+1) ⟶ Yn n`. -/
abbrev katoTowRel : katoTowYn (n + 1) ⟶ katoTowYn n :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 (Kn n)))
    (Localization.Away (2 : 𝓞 (Kn (n + 1))))))

/-- The tower map `Un (n+1) M ⟶ Un n M`. -/
abbrev katoTowRelFull (M : ℕ) : katoTowUn (n + 1) M ⟶ katoTowUn n M :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
    (Localization.Away ((2 : 𝓞 (Kn (n + 1))) * (M : 𝓞 (Kn (n + 1)))))))

/-- `πrel n` is étale. -/
instance katoTowRel_etale : Etale (katoTowRel n) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `πrel n` is finite. -/
instance katoTowRel_isFinite : IsFinite (katoTowRel n) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

instance katoTowRelFull_etale (M : ℕ) : Etale (katoTowRelFull n M) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

instance katoTowRelFull_isFinite (M : ℕ) : IsFinite (katoTowRelFull n M) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- `πrel n ≫ π n = π (n+1)`. -/
theorem katoTowRel_comp : katoTowRel n ≫ katoTowPi n = katoTowPi (n + 1) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem katoTowRelFull_comp (M : ℕ) : katoTowRelFull n M ≫ katoTowPiU n M = katoTowPiU (n + 1) M := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- `act_{n+1} γ ≫ πrel n = πrel n ≫ act_n (res γ)`. -/
theorem katoTowAct_rel (γ : katoTowG (n + 1)) :
    katoTowAct (n + 1) γ ≫ katoTowRel n = katoTowRel n ≫ katoTowAct n (katoTowRes n γ) :=
  katoTowActOf_rel (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2)
    (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn (n + 1)))) 2) γ

theorem katoTowActFull_rel (M : ℕ) (γ : katoTowG (n + 1)) :
    katoTowActFull (n + 1) M γ ≫ katoTowRelFull n M =
      katoTowRelFull n M ≫ katoTowActFull n M (katoTowRes n γ) :=
  katoTowActOf_rel (katoCyc_twoM_eq n M) (katoCyc_twoM_eq (n + 1) M) γ

end TowerMaps

section FullOpen

variable (n : ℕ)

/-- The Galois action commutes with the open immersion `Un n M ⟶ Yn n`. -/
theorem katoTowAct_fullOpen (M : ℕ) (σ : katoTowG n) :
    katoFullOpen (Kn n) M ≫ katoTowAct n σ = katoTowActFull n M σ ≫ katoFullOpen (Kn n) M := by
  unfold katoFullOpen katoTowAct katoTowActFull katoTowActOf
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 (Kn n)))
  ext x
  simp only [RingHom.comp_apply, katoTowLocAut_algebraMap, katoFullRingMap_algebraMap]

theorem katoTowRelAlgebra_algebraMap :
    algebraMap (Localization.Away (2 : 𝓞 (Kn n))) (Localization.Away (2 : 𝓞 (Kn (n + 1)))) =
      katoTowRelRingOf (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2)
        (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn (n + 1)))) 2) := rfl

theorem katoTowRelAlgebraFull_algebraMap (M : ℕ) :
    algebraMap (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
      (Localization.Away ((2 : 𝓞 (Kn (n + 1))) * (M : 𝓞 (Kn (n + 1))))) =
      katoTowRelRingOf (katoCyc_twoM_eq n M) (katoCyc_twoM_eq (n + 1) M) := rfl

theorem katoTowRel_fullRing (M : ℕ) :
    (katoFullRingMap (Kn (n + 1)) M).comp (algebraMap (Localization.Away (2 : 𝓞 (Kn n)))
      (Localization.Away (2 : 𝓞 (Kn (n + 1))))) =
      (algebraMap (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
        (Localization.Away ((2 : 𝓞 (Kn (n + 1))) * (M : 𝓞 (Kn (n + 1)))))).comp
        (katoFullRingMap (Kn n) M) := by
  rw [katoTowRelAlgebra_algebraMap, katoTowRelAlgebraFull_algebraMap]
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 (Kn n)))
  ext x
  simp only [RingHom.comp_apply]
  rw [katoTowRelRingOf_algebraMap, katoFullRingMap_algebraMap, katoFullRingMap_algebraMap,
    katoTowRelRingOf_algebraMap]

/-- The tower maps commute with the open immersions. -/
theorem katoTowRel_fullOpen (M : ℕ) :
    katoFullOpen (Kn (n + 1)) M ≫ katoTowRel n = katoTowRelFull n M ≫ katoFullOpen (Kn n) M := by
  unfold katoFullOpen
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (katoTowRel_fullRing n M)

end FullOpen

section CoverTower

variable (n : ℕ)

/-- The Galois covers are compatible along the tower. -/
theorem katoTowCover_act_rel (γ : katoTowG (n + 1)) :
    (katoTowCover (n + 1)).act γ ≫ katoTowRel n =
      katoTowRel n ≫ (katoTowCover n).act (katoTowRes n γ) :=
  katoTowAct_rel n γ

theorem katoTowCoverFull_act_rel (M : ℕ) [NeZero M] (γ : katoTowG (n + 1)) :
    (katoTowCoverFull (n + 1) M).act γ ≫ katoTowRelFull n M =
      katoTowRelFull n M ≫ (katoTowCoverFull n M).act (katoTowRes n γ) :=
  katoTowActFull_rel n M γ

/-- The `(2M)`-level covers are the restrictions of the `2`-level covers. -/
theorem katoTowCover_act_fullOpen (M : ℕ) [NeZero M] (σ : katoTowG n) :
    katoFullOpen (Kn n) M ≫ (katoTowCover n).act σ =
      (katoTowCoverFull n M).act σ ≫ katoFullOpen (Kn n) M :=
  katoTowAct_fullOpen n M σ

end CoverTower

end ZInQ.Manuscript.RC.KatoSupport

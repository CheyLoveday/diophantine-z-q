import ZInQKernel.Contrib.OneProof.KatoEtaleCycTowerTrace
import ZInQKernel.Contrib.OneProof.KatoEtaleCycTowerBiprod
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! # The real subtower `ℚ_n = ℚ(ζ_{2^{n+2}})^+` and corestriction to it

Let `A = 𝓞 (Kn n)[1/s]` over `R = 𝓞 ℚ[1/s]` with `2 ∣ s` (the cases `s = 2` and `s = 2M`),
`ζ = katoCycZeta n`, `ζ⁻¹ = ζ^{N-1}` (`N = 2^{n+2}`) and `θ = ζ + ζ⁻¹`.

**Construction of the real layer.** Put `ψ_0 = X`, `ψ_{k+1} = ψ_k^2 - 2`, so that
`ψ_k(x + x⁻¹) = x^{2^k} + x^{-2^k}`; `ψ_n` is monic of degree `2^n` and `ψ_n(θ) = 0` since
`ζ^{2^{n+1}} = -1`. The real layer is the standard étale algebra
`B_n = R[X]/(ψ_n)` (`katoRealB`), with `ι : B_n → A`, `X ↦ θ` (`katoRealIota`):
* `B_n` is standard étale over `R` because `(X² - 4) ψ_n'² = 4^n (ψ_n² - 4)` makes `ψ_n'`
  invertible modulo `ψ_n` (`katoRealPair`);
* `(p, q) ↦ ι p + ι q · ζ` is a surjective `R`-linear map `B_n² → A` between free modules of
  the same rank `2^{n+1}`, hence bijective; so `ι` is injective and `A` is free over `B_n` with
  basis `1, ζ` (`katoRealTopBasis`), in particular `A ≅ B_n[Y]/(Y² - θY + 1)`;
* `δ ∈ G_n` (`ζ ↦ ζ⁻¹`, `katoRealDelta`) is central of order `2`; `H = ⟨δ⟩`,
  `Γ_n = G_n / H` (`katoRealGamma`, of order `2^n`); `σ ∈ G_n` acts on `B_n` by
  `X ↦ ι⁻¹(σ θ)` (`katoRealTau`, as `σ θ = ζ^a + ζ^{-a}` is a polynomial in `θ`), trivially
  for `σ ∈ H`.

**Galois covers.** The graph maps are bijective by a Vandermonde argument
(`katoRealGraphRing_bijective`): for `Spec B_n → Spec R` with the conjugates `σ⁻¹ θ` (whose
differences `x + x⁻¹ - y - y⁻¹ = x⁻¹ (x - y)(x - y⁻¹)` are units, and units of `A` lying in
`ι B_n` are units of `B_n`), and for `Spec A → Spec B_n` with the conjugates `ζ, ζ⁻¹`.
This gives `katoRealCover n : EtaleGaloisCover (katoRealPi n) (katoRealGamma n)`,
`katoRealCoverTop n : EtaleGaloisCover (katoRealRho n) (katoRealH n)`, the factorisation
`katoReal_comp : katoRealRho n ≫ katoRealPi n = katoTowPi n` and the compatibility
`katoRealCover_act_rho`.

**Corestriction.** `katoReal_coefficient_projection` and `katoReal_coefficient_biprod`: the
trace of `ρ_n` is the coefficient projection `ℤ[G_n] → ℤ[G_n / ⟨δ⟩]`.
The same statements at level `2M` are the `Full` versions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open NumberField TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section GraphGeneric

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {I : Type*}

/-- The graph map `T ⊗_S T → ∏_i T`, `a ⊗ b ↦ (a φ_i(b))_i`. -/
def katoRealGraphRing (φ : I → T →ₐ[S] T) : T ⊗[S] T →ₐ[T] (I → T) :=
  AlgHom.pi fun i => AlgHom.liftEquiv S T T T (φ i)

theorem katoRealGraphRing_tmul (φ : I → T →ₐ[S] T) (i : I) (a b : T) :
    katoRealGraphRing φ (a ⊗ₜ b) i = a * φ i b := rfl

/-- **Vandermonde criterion.** If `T` has an `S`-power basis `w^j` and the conjugates `φ_i(w)`
differ pairwise by units, the graph map is bijective. -/
theorem katoRealGraphRing_bijective [Finite I] {d : ℕ} (e : I ≃ Fin d)
    (b : Module.Basis (Fin d) S T) (w : T) (hb : ∀ j, b j = w ^ (j : ℕ)) (φ : I → T →ₐ[S] T)
    (hu : ∀ i j, i ≠ j → IsUnit (φ i w - φ j w)) :
    Function.Bijective (katoRealGraphRing φ) := by
  classical
  have := Fintype.ofFinite I
  let v : I → T := fun i => φ i w
  let Mx : Matrix I I T := fun i k => v i ^ (e k : ℕ)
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
    rw [Finset.mem_Ioi] at hj
    exact hu _ _ (fun h => absurd (e.symm.injective h) (ne_of_gt hj))
  have hM : IsUnit Mx := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  let bT := (Algebra.TensorProduct.basis T b).reindex e.symm
  have key : ∀ k : I, katoRealGraphRing φ (bT k) = Mx.mulVec (Pi.single k 1) := by
    intro k
    ext i
    rw [Matrix.mulVec_single]
    simp only [bT, Module.Basis.reindex_apply, Equiv.symm_symm, Algebra.TensorProduct.basis_apply,
      katoRealGraphRing_tmul, hb, one_mul, Mx, v, map_pow, MulOpposite.op_one, one_smul]
    rfl
  have hlin : (katoRealGraphRing φ).toLinearMap = Mx.mulVecLin ∘ₗ bT.equivFun.toLinearMap :=
    bT.ext fun k => by
      have hk : bT.equivFun (bT k) = Pi.single k 1 := by
        rw [← Basis.equivFun_symm_single, LinearEquiv.apply_symm_apply]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hk,
        Matrix.mulVecLin_apply, AlgHom.toLinearMap_apply, key]
  have hfun : ⇑(katoRealGraphRing φ) = Mx.mulVec ∘ bT.equivFun := by
    funext x
    exact LinearMap.congr_fun hlin x
  rw [hfun]
  exact (show Function.Bijective Mx.mulVec from
    ⟨Matrix.mulVec_injective_of_isUnit hM, Matrix.mulVec_surjective_iff_isUnit.mpr hM⟩).comp
    bT.equivFun.bijective

end GraphGeneric

section SchemeGeneric

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]

theorem katoRealSpec_act_comp (f : T →ₐ[S] T) :
    Spec.map (CommRingCat.ofHom (f : T →+* T)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)) =
      Spec.map (CommRingCat.ofHom (algebraMap S T)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]

variable {I : Type} (φ : I → T →ₐ[S] T)

/-- The `i`-component of the graph map as a ring map. -/
abbrev katoRealGraphCompRing (i : I) : T ⊗[S] T →+* T :=
  (Pi.evalRingHom (fun _ : I => T) i).comp (katoRealGraphRing φ).toRingHom

theorem katoRealGraphCompRing_left (i : I) :
    (katoRealGraphCompRing φ i).comp Algebra.TensorProduct.includeLeftRingHom = RingHom.id _ := by
  ext a
  change katoRealGraphRing φ (a ⊗ₜ 1) i = a
  rw [katoRealGraphRing_tmul, map_one, mul_one]

theorem katoRealGraphCompRing_right (i : I) :
    (katoRealGraphCompRing φ i).comp
      (Algebra.TensorProduct.includeRight : T →ₐ[S] T ⊗[S] T).toRingHom = (φ i : T →+* T) := by
  ext b
  change katoRealGraphRing φ (1 ⊗ₜ b) i = _
  rw [katoRealGraphRing_tmul, one_mul]
  rfl

theorem katoRealGraph_lift (i : I) :
    pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (φ i : T →+* T)))
      (by rw [Category.id_comp, katoRealSpec_act_comp]) =
      Spec.map (CommRingCat.ofHom (katoRealGraphCompRing φ i)) ≫
        (pullbackSpecIso S T T).inv := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, katoRealGraphCompRing_left, CommRingCat.ofHom_id, Spec.map_id]
  · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (katoRealGraphCompRing_right φ i).symm

theorem katoRealGraph_desc :
    Sigma.desc (fun i : I => pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (φ i : T →+* T)))
      (by rw [Category.id_comp, katoRealSpec_act_comp])) =
      sigmaSpec (fun _ : I => CommRingCat.of T) ≫
        Spec.map (CommRingCat.ofHom (katoRealGraphRing φ).toRingHom) ≫
        (pullbackSpecIso S T T).inv := by
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc, ι_sigmaSpec_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    katoRealGraph_lift]

theorem katoRealGraph_isIso [Finite I] (hbij : Function.Bijective (katoRealGraphRing φ)) :
    IsIso (Sigma.desc (fun i : I => pullback.lift (𝟙 _)
      (Spec.map (CommRingCat.ofHom (φ i : T →+* T)))
      (by rw [Category.id_comp, katoRealSpec_act_comp]))) := by
  rw [katoRealGraph_desc φ]
  have : IsIso (CommRingCat.ofHom (katoRealGraphRing φ).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  infer_instance

/-- A Galois cover of affine schemes from a ring-level action with bijective graph map. -/
def katoRealCoverMk {Γ : Type} [Group Γ] [Finite Γ] (φ : Γ → T →ₐ[S] T)
    (h1 : φ 1 = AlgHom.id S T) (hmul : ∀ γ δ, φ (γ * δ) = (φ δ).comp (φ γ))
    (hbij : Function.Bijective (katoRealGraphRing φ)) :
    EtaleGaloisCover (Spec.map (CommRingCat.ofHom (algebraMap S T))) Γ where
  act γ := Spec.map (CommRingCat.ofHom (φ γ : T →+* T))
  act_comp γ := katoRealSpec_act_comp (φ γ)
  act_one := by
    rw [h1]
    change Spec.map (CommRingCat.ofHom (RingHom.id T)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  act_mul γ δ := by
    rw [hmul, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  graph_isIso := katoRealGraph_isIso φ hbij

theorem katoRealCoverMk_act {Γ : Type} [Group Γ] [Finite Γ] (φ : Γ → T →ₐ[S] T)
    (h1 : φ 1 = AlgHom.id S T) (hmul : ∀ γ δ, φ (γ * δ) = (φ δ).comp (φ γ))
    (hbij : Function.Bijective (katoRealGraphRing φ)) (γ : Γ) :
    (katoRealCoverMk φ h1 hmul hbij).act γ = Spec.map (CommRingCat.ofHom (φ γ : T →+* T)) := rfl

end SchemeGeneric

section Psi

variable (S : Type*) [CommRing S]

/-- `ψ_0 = X`, `ψ_{k+1} = ψ_k^2 - 2`; so `ψ_k(x + x⁻¹) = x^{2^k} + x^{-2^k}`. -/
def katoRealPsi : ℕ → S[X]
  | 0 => X
  | k + 1 => katoRealPsi k ^ 2 - 2

theorem katoRealPsi_succ (k : ℕ) : katoRealPsi S (k + 1) = katoRealPsi S k ^ 2 - 2 := rfl

theorem katoRealPsi_monic_natDegree [Nontrivial S] (k : ℕ) :
    (katoRealPsi S k).Monic ∧ (katoRealPsi S k).natDegree = 2 ^ k := by
  induction k with
  | zero => exact ⟨monic_X, by rw [katoRealPsi, natDegree_X, pow_zero]⟩
  | succ k ih =>
    obtain ⟨hm, hd⟩ := ih
    have hm2 : (katoRealPsi S k ^ 2).Monic := hm.pow 2
    have hd2 : (katoRealPsi S k ^ 2).natDegree = 2 ^ (k + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ, mul_comm]
    have h2 : (2 : S[X]).natDegree < (katoRealPsi S k ^ 2).natDegree := by
      rw [natDegree_ofNat, hd2]
      exact Nat.two_pow_pos _
    rw [katoRealPsi_succ]
    exact ⟨hm2.sub_of_left (degree_lt_degree h2), by
      rw [natDegree_sub_eq_left_of_natDegree_lt h2, hd2]⟩

theorem katoRealPsi_aeval {A : Type*} [CommRing A] [Algebra S A] (x y : A) (hxy : x * y = 1)
    (k : ℕ) : aeval (x + y) (katoRealPsi S k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => rw [katoRealPsi, aeval_X, pow_zero, pow_one, pow_one]
  | succ k ih =>
    rw [katoRealPsi_succ, map_sub, map_pow, ih, map_ofNat]
    have h : (x * y) ^ (2 ^ k) = 1 := by rw [hxy, one_pow]
    have e : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [e, pow_mul, pow_mul]
    linear_combination 2 * h

theorem katoRealPsi_disc (k : ℕ) :
    (X ^ 2 - 4) * derivative (katoRealPsi S k) ^ 2 = 4 ^ k * (katoRealPsi S k ^ 2 - 4) := by
  induction k with
  | zero =>
    rw [katoRealPsi, derivative_X]
    ring
  | succ k ih =>
    rw [katoRealPsi_succ, derivative_sub, derivative_sq, derivative_ofNat, sub_zero,
      show (C 2 : S[X]) = 2 from map_ofNat C 2]
    linear_combination (4 * katoRealPsi S k ^ 2) * ih

end Psi

section Group

variable (n : ℕ)

/-- Complex conjugation `δ ∈ Gal(Kn n / ℚ)`, `ζ ↦ ζ⁻¹`. -/
def katoRealDelta : katoTowG n :=
  IsCyclotomicExtension.fromZetaAut
    (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).inv
    (cyclotomic.irreducible_rat (by positivity))

theorem katoRealDelta_zeta :
    katoRealDelta n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))⁻¹ :=
  IsCyclotomicExtension.fromZetaAut_spec _ _

variable {n} in
theorem katoReal_ext {σ τ : katoTowG n}
    (h : σ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      τ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) : σ = τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen]
  exact h

theorem katoReal_aut_zeta (σ : katoTowG n) : ∃ a : ℕ,
    σ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) =
      IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^ a := by
  obtain ⟨i, -, hi⟩ := (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).eq_pow_of_pow_eq_one
    (show (σ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) ^ (2 ^ (n + 2)) = 1 by
      rw [← map_pow, (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).pow_eq_one, map_one])
  exact ⟨i, hi.symm⟩

/-- `δ` is central. -/
theorem katoRealDelta_comm (σ : katoTowG n) : Commute σ (katoRealDelta n) := by
  show σ * katoRealDelta n = katoRealDelta n * σ
  apply katoReal_ext
  obtain ⟨a, ha⟩ := katoReal_aut_zeta n σ
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, katoRealDelta_zeta, map_inv₀, ha, map_pow,
    katoRealDelta_zeta, inv_pow]

theorem katoRealDelta_mul_self : katoRealDelta n * katoRealDelta n = 1 := by
  apply katoReal_ext
  rw [AlgEquiv.mul_apply, katoRealDelta_zeta, map_inv₀, katoRealDelta_zeta, inv_inv,
    AlgEquiv.one_apply]

theorem katoRealDelta_ne_one : katoRealDelta n ≠ 1 := by
  intro h
  have h1 := katoRealDelta_zeta n
  rw [h, AlgEquiv.one_apply] at h1
  have hz := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)
  have h2 : IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel₀ (hz.ne_zero (by positivity))
  exact hz.pow_ne_one_of_pos_of_lt (by norm_num)
    (Nat.lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    h2

/-- `H = ⟨δ⟩ = {1, δ}`. -/
abbrev katoRealH : Subgroup (katoTowG n) := Subgroup.zpowers (katoRealDelta n)

/-- `H` is normal (indeed central). -/
instance katoRealHNormal : (katoRealH n).Normal :=
  ⟨fun x hx g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [((katoRealDelta_comm n g).zpow_right k).eq, mul_inv_cancel_right]
    exact hx⟩

theorem katoRealH_card : Nat.card (katoRealH n) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq, katoRealDelta_mul_self]) (katoRealDelta_ne_one n)

theorem katoReal_dim :
    (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).integralPowerBasis.dim =
      2 ^ (n + 1) := by
  rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime_pow Nat.prime_two (by omega),
    show n + 2 - 1 = n + 1 by omega]
  norm_num

theorem katoRealG_card : Nat.card (katoTowG n) = 2 ^ (n + 1) := by
  rw [Nat.card_eq_fintype_card, katoTow_card, katoReal_dim]

/-- `Γ_n = G_n / ⟨δ⟩ = Gal(ℚ_n / ℚ)`. -/
abbrev katoRealGamma : Type := katoTowG n ⧸ katoRealH n

/-- `Γ_n` is finite. -/
instance katoRealGammaFinite : Finite (katoRealGamma n) := inferInstance

theorem katoRealGamma_card : Nat.card (katoRealGamma n) = 2 ^ n := by
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup (katoRealH n)
  rw [katoRealG_card, katoRealH_card, pow_succ] at this
  exact (Nat.eq_of_mul_eq_mul_right (by norm_num) this).symm

end Group

section RealElements

variable {n : ℕ} {u : 𝓞 (Kn n)}

variable (u) in
/-- `ζ ∈ 𝓞 (Kn n)[1/u]`. -/
def katoRealZ : Localization.Away u := algebraMap (𝓞 (Kn n)) (Localization.Away u) (katoCycZeta n)

variable (u) in
/-- `ζ⁻¹ = ζ^{N-1}`. -/
def katoRealZ' : Localization.Away u := katoRealZ u ^ (2 ^ (n + 2) - 1)

variable (u) in
/-- `θ = ζ + ζ⁻¹`. -/
def katoRealTheta : Localization.Away u := katoRealZ u + katoRealZ' u

theorem katoRealZ_pow : katoRealZ u ^ (2 ^ (n + 2)) = 1 := by
  rw [katoRealZ, ← map_pow, katoCycZeta_pow, map_one]

theorem katoRealZ_mul : katoRealZ u * katoRealZ' u = 1 := by
  rw [katoRealZ', ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, katoRealZ_pow]

theorem katoRealZ'_pow : katoRealZ' u ^ (2 ^ (n + 2)) = 1 := by
  rw [katoRealZ', ← pow_mul, mul_comm, pow_mul, katoRealZ_pow, one_pow]

theorem katoCycZeta_pow_half : katoCycZeta n ^ (2 ^ (n + 1)) = -1 := by
  have h := (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).toInteger_isPrimitiveRoot
  have h2 : IsPrimitiveRoot (katoCycZeta n ^ (2 ^ (n + 1))) 2 := h.pow (by positivity) (by ring)
  exact h2.eq_neg_one_of_two_right

theorem katoRealPsi_theta {s : 𝓞 ℚ} [Algebra (Localization.Away s) (Localization.Away u)] :
    aeval (katoRealTheta u) (katoRealPsi (Localization.Away s) n) = 0 := by
  rw [katoRealTheta, katoRealPsi_aeval _ _ _ katoRealZ_mul]
  have h1 : katoRealZ u ^ (2 ^ n) * katoRealZ' u ^ (2 ^ n) = 1 := by
    rw [← mul_pow, katoRealZ_mul, one_pow]
  have h2 : (katoRealZ u ^ (2 ^ n)) ^ 2 = -1 := by
    rw [← pow_mul, ← pow_succ, katoRealZ, ← map_pow, katoCycZeta_pow_half, map_neg, map_one]
  linear_combination (-(katoRealZ u ^ (2 ^ n))) * h1 + katoRealZ' u ^ (2 ^ n) * h2

end RealElements

section RealRing

variable {n : ℕ} {s : 𝓞 ℚ} {u : 𝓞 (Kn n)}

variable (n s) in
/-- The real layer `B_n = 𝓞 ℚ[1/s][X]/(ψ_n)`, `X ↦ θ`. -/
abbrev katoRealB : Type := AdjoinRoot (katoRealPsi (Localization.Away s) n)

variable [Algebra (Localization.Away s) (Localization.Away u)]

variable (s u) in
/-- `ι : B_n → 𝓞 (Kn n)[1/u]`, `X ↦ θ = ζ + ζ⁻¹`. -/
def katoRealIota : katoRealB n s →ₐ[Localization.Away s] Localization.Away u :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (katoRealTheta u) katoRealPsi_theta

theorem katoRealIota_root : katoRealIota s u (AdjoinRoot.root _) = katoRealTheta u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `𝓞 (Kn n)[1/u]` as a `B_n`-algebra via `ι`. -/
instance katoRealAlgebraOf : Algebra (katoRealB n s) (Localization.Away u) :=
  (katoRealIota s u).toRingHom.toAlgebra

theorem katoRealAlgebraOf_algebraMap :
    algebraMap (katoRealB n s) (Localization.Away u) = (katoRealIota s u).toRingHom := rfl

instance katoRealScalarTowerOf :
    IsScalarTower (Localization.Away s) (katoRealB n s) (Localization.Away u) :=
  IsScalarTower.of_algebraMap_eq fun r => ((katoRealIota s u).commutes r).symm

theorem katoRealIota_span (k : ℕ) : ∃ p q : katoRealB n s,
    katoRealZ u ^ k = katoRealIota s u p + katoRealIota s u q * katoRealZ u := by
  induction k with
  | zero => exact ⟨1, 0, by rw [pow_zero, map_one, map_zero, zero_mul, add_zero]⟩
  | succ k ih =>
    obtain ⟨p, q, h⟩ := ih
    refine ⟨-q, p + AdjoinRoot.root _ * q, ?_⟩
    rw [map_neg, map_add, map_mul, katoRealIota_root, katoRealTheta]
    linear_combination katoRealZ u * h - katoRealIota s u q * katoRealZ_mul

variable (s u) in
/-- `B_n × B_n → 𝓞 (Kn n)[1/u]`, `(p, q) ↦ p + q ζ`. -/
def katoRealL : (katoRealB n s × katoRealB n s) →ₗ[Localization.Away s] Localization.Away u :=
  LinearMap.coprod (katoRealIota s u).toLinearMap
    ((LinearMap.mulRight (Localization.Away s) (katoRealZ u)) ∘ₗ (katoRealIota s u).toLinearMap)

theorem katoRealL_apply (p q : katoRealB n s) :
    katoRealL s u (p, q) = katoRealIota s u p + katoRealIota s u q * katoRealZ u := rfl

variable [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]
  (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u)
include hu

theorem katoRealL_surjective : Function.Surjective (katoRealL s u) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (katoTowBasis hu).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨p, q, h⟩ := katoRealIota_span (s := s) (u := u) (j : ℕ)
  refine LinearMap.mem_range.mpr ⟨(p, q), ?_⟩
  rw [katoTowBasis_apply, map_pow, katoRealL_apply, ← h]
  rfl

theorem katoRealL_injective (hs0 : s ≠ 0) : Function.Injective (katoRealL s u) := by
  have : IsDomain (Localization.Away s) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  obtain ⟨hm, hd⟩ := katoRealPsi_monic_natDegree (Localization.Away s) n
  let pb := AdjoinRoot.powerBasis' hm
  have hpb : pb.dim = 2 ^ n := hd
  let bBB := pb.basis.prod pb.basis
  let bA := katoTowBasis hu
  have : Module.Finite (Localization.Away s) (Localization.Away u) := Module.Finite.of_basis bA
  have hc : Fintype.card (Fin pb.dim ⊕ Fin pb.dim) = Fintype.card (Fin
      (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).integralPowerBasis.dim) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, katoReal_dim, hpb, pow_succ]
    ring
  let E := bBB.equiv bA (Fintype.equivOfCardEq hc)
  exact OrzechProperty.injective_of_surjective_of_injective E.toLinearMap (katoRealL s u)
    E.injective (katoRealL_surjective hu)

theorem katoRealIota_injective (hs0 : s ≠ 0) : Function.Injective (katoRealIota s u) :=
  fun a b h => congrArg Prod.fst (katoRealL_injective hu hs0
    (show katoRealL s u (a, 0) = katoRealL s u (b, 0) by
      rw [katoRealL_apply, katoRealL_apply, h]))

theorem katoRealIota_isUnit (hs0 : s ≠ 0) {b : katoRealB n s}
    (h : IsUnit (katoRealIota s u b)) : IsUnit b := by
  obtain ⟨c, hc⟩ := h.exists_right_inv
  obtain ⟨⟨p, q⟩, hpq⟩ := katoRealL_surjective hu c
  have e : katoRealL s u (b * p, b * q) = katoRealL s u (1, 0) := by
    rw [katoRealL_apply, katoRealL_apply, map_mul, map_mul, map_one, map_zero, zero_mul, add_zero,
      ← hc, ← hpq, katoRealL_apply]
    ring
  exact IsUnit.of_mul_eq_one p (congrArg Prod.fst (katoRealL_injective hu hs0 e))

theorem katoRealTop_li (hs0 : s ≠ 0) :
    LinearIndependent (katoRealB n s) (fun j : Fin 2 => katoRealZ u ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, Algebra.smul_def, Algebra.smul_def] at hg
  have h0 : katoRealL s u (g 0, g 1) = katoRealL s u (0, 0) := by
    rw [katoRealL_apply, katoRealL_apply, map_zero, zero_mul, add_zero]
    simpa only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      katoRealAlgebraOf_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hg
  have := katoRealL_injective hu hs0 h0
  intro i
  fin_cases i
  exacts [congrArg Prod.fst this, congrArg Prod.snd this]

theorem katoRealTop_span : ⊤ ≤ Submodule.span (katoRealB n s)
    (Set.range fun j : Fin 2 => katoRealZ u ^ (j : ℕ)) := by
  intro a _
  obtain ⟨⟨p, q⟩, rfl⟩ := katoRealL_surjective hu a
  rw [katoRealL_apply]
  have h0 : katoRealZ u ^ ((0 : Fin 2) : ℕ) ∈ Submodule.span (katoRealB n s)
      (Set.range fun j : Fin 2 => katoRealZ u ^ (j : ℕ)) := Submodule.subset_span ⟨0, rfl⟩
  have h1 : katoRealZ u ^ ((1 : Fin 2) : ℕ) ∈ Submodule.span (katoRealB n s)
      (Set.range fun j : Fin 2 => katoRealZ u ^ (j : ℕ)) := Submodule.subset_span ⟨1, rfl⟩
  have := Submodule.add_mem _ (Submodule.smul_mem _ p h0) (Submodule.smul_mem _ q h1)
  rw [Algebra.smul_def, Algebra.smul_def] at this
  simpa only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
    katoRealAlgebraOf_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this

/-- The `B_n`-basis `1, ζ` of `𝓞 (Kn n)[1/u]`. -/
def katoRealTopBasis (hs0 : s ≠ 0) :
    Module.Basis (Fin 2) (katoRealB n s) (Localization.Away u) :=
  Module.Basis.mk (katoRealTop_li hu hs0) (katoRealTop_span hu)

theorem katoRealTopBasis_apply (hs0 : s ≠ 0) (j : Fin 2) :
    katoRealTopBasis hu hs0 j = katoRealZ u ^ (j : ℕ) :=
  Module.Basis.mk_apply _ _ _

end RealRing

section RealEtale

variable {n : ℕ} {s : 𝓞 ℚ}

theorem katoReal_two_isUnit (h2 : (2 : 𝓞 ℚ) ∣ s) : IsUnit (2 : Localization.Away s) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
  rw [← map_ofNat (algebraMap (𝓞 ℚ) (Localization.Away s)) 2]
  exact isUnit_of_dvd_unit (map_dvd _ h2) this

theorem katoRealB_nontrivial (hs0 : s ≠ 0) : Nontrivial (Localization.Away s) := by
  have : IsDomain (Localization.Away s) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  infer_instance

theorem katoRealPsi_monic (hs0 : s ≠ 0) : (katoRealPsi (Localization.Away s) n).Monic :=
  have := katoRealB_nontrivial hs0
  (katoRealPsi_monic_natDegree _ n).1

variable (n) in
/-- The standard étale pair `(ψ_n, 1)` over `𝓞 ℚ[1/s]`: `ψ_n'` is invertible modulo `ψ_n` since
`(X² - 4) ψ_n'² = 4^n (ψ_n² - 4)` and `2` is a unit. -/
def katoRealPair (hs0 : s ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) : StandardEtalePair (Localization.Away s) where
  f := katoRealPsi (Localization.Away s) n
  monic_f := katoRealPsi_monic hs0
  g := 1
  cond := by
    have h4 : IsUnit (4 : Localization.Away s) := by
      have := (katoReal_two_isUnit h2).mul (katoReal_two_isUnit h2)
      norm_num at this
      exact this
    obtain ⟨w, hw⟩ := (h4.pow (n + 1)).exists_left_inv
    have hw' : C w * 4 ^ (n + 1) = (1 : (Localization.Away s)[X]) := by
      rw [← map_ofNat C 4, ← map_pow, ← map_mul, hw, map_one]
    exact ⟨-(C w * ((X ^ 2 - 4) * derivative (katoRealPsi _ n))),
      C w * 4 ^ n * katoRealPsi _ n, 1,
      by linear_combination (-C w) * katoRealPsi_disc (Localization.Away s) n + hw'⟩

theorem katoRealB_isStandardEtale (hs0 : s ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) :
    Algebra.IsStandardEtale (Localization.Away s) (katoRealB n s) := by
  let P := katoRealPair n hs0 h2
  have hP : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk P.f 1)
    rw [map_one]
    exact isUnit_one
  exact .of_equiv (P.equivAwayAdjoinRoot.trans ((IsLocalization.atUnit (AdjoinRoot P.f)
    (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot.mk P.f P.g) hP).symm.restrictScalars
      (Localization.Away s)))

/-- `B_n` is étale over `𝓞 ℚ[1/s]`. -/
theorem katoRealB_etale (hs0 : s ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) :
    Algebra.Etale (Localization.Away s) (katoRealB n s) :=
  have := katoRealB_isStandardEtale (n := n) hs0 h2
  inferInstance

/-- `B_n` is finite over `𝓞 ℚ[1/s]`. -/
theorem katoRealB_finite (hs0 : s ≠ 0) : Module.Finite (Localization.Away s) (katoRealB n s) :=
  (katoRealPsi_monic hs0).finite_adjoinRoot

variable {u : 𝓞 (Kn n)} [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]
  (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u)
include hu

omit [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] hu in
/-- `𝓞 (Kn n)[1/u]` is étale over `B_n`. -/
theorem katoRealTop_etale [Algebra.Etale (Localization.Away s) (Localization.Away u)]
    (hs0 : s ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) :
    Algebra.Etale (katoRealB n s) (Localization.Away u) :=
  have := katoRealB_etale (n := n) hs0 h2
  Algebra.Etale.of_restrictScalars (Localization.Away s) _ _

/-- `𝓞 (Kn n)[1/u]` is finite (free of rank `2`) over `B_n`. -/
theorem katoRealTop_finite (hs0 : s ≠ 0) :
    Module.Finite (katoRealB n s) (Localization.Away u) :=
  Module.Finite.of_basis (katoRealTopBasis hu hs0)

theorem katoRealB_isDomain (hs0 : s ≠ 0) (hu0 : u ≠ 0) : IsDomain (katoRealB n s) :=
  have : IsDomain (Localization.Away u) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  Function.Injective.isDomain (katoRealIota s u).toRingHom (katoRealIota_injective hu hs0)

end RealEtale

section RealAction

variable {n : ℕ} {s : 𝓞 ℚ} {u : 𝓞 (Kn n)} [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]
  (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u)
include hu

/-- `σ` as an `𝓞 ℚ[1/s]`-algebra map of `𝓞 (Kn n)[1/u]`. -/
def katoRealLocAlg (σ : katoTowG n) :
    Localization.Away u →ₐ[Localization.Away s] Localization.Away u :=
  { katoTowLocAut hu σ with
    commutes' r := RingHom.congr_fun (katoTowLocAut_comm hu σ) r }

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoRealZ_act (σ : katoTowG n) :
    ∃ a : ℕ, katoTowLocAut hu σ (katoRealZ u) = katoRealZ u ^ a := by
  obtain ⟨a, -, ha⟩ := (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ
    (Kn n)).toInteger_isPrimitiveRoot.eq_pow_of_pow_eq_one
    (show katoTowIntAut n σ (katoCycZeta n) ^ (2 ^ (n + 2)) = 1 by
      rw [← map_pow, katoCycZeta_pow, map_one])
  refine ⟨a, ?_⟩
  rw [katoRealZ, katoTowLocAut_algebraMap, ← ha, map_pow]
  rfl

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoRealZ_act_pow (σ : katoTowG n) :
    katoTowLocAut hu σ (katoRealZ u) ^ (2 ^ (n + 2)) = 1 := by
  rw [← map_pow, katoRealZ_pow, map_one]

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoRealZ_delta : katoTowLocAut hu (katoRealDelta n) (katoRealZ u) = katoRealZ' u := by
  have h1 : katoTowIntAut n (katoRealDelta n) (katoCycZeta n) * katoCycZeta n = 1 := by
    apply RingOfIntegers.ext
    change katoRealDelta n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) *
      IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) = 1
    rw [katoRealDelta_zeta]
    exact inv_mul_cancel₀ ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).ne_zero
      (by positivity))
  have h1' : katoTowLocAut hu (katoRealDelta n) (katoRealZ u) * katoRealZ u = 1 := by
    rw [katoRealZ, katoTowLocAut_algebraMap, ← map_mul, h1, map_one]
  linear_combination katoRealZ' u * h1' - katoTowLocAut hu (katoRealDelta n) (katoRealZ u) *
    katoRealZ_mul

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoRealZ'_delta : katoTowLocAut hu (katoRealDelta n) (katoRealZ' u) = katoRealZ u := by
  have h3 := congrArg (katoTowLocAut hu (katoRealDelta n)) (katoRealZ_mul (u := u))
  rw [map_mul, map_one, katoRealZ_delta hu] at h3
  linear_combination katoRealZ u * h3 - katoTowLocAut hu (katoRealDelta n) (katoRealZ' u) *
    katoRealZ_mul

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoRealTheta_delta :
    katoTowLocAut hu (katoRealDelta n) (katoRealTheta u) = katoRealTheta u := by
  rw [katoRealTheta, map_add, katoRealZ_delta hu, katoRealZ'_delta hu]
  exact add_comm _ _

omit [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] hu in
theorem katoRealIota_t (k : ℕ) :
    (∃ b : katoRealB n s, katoRealIota s u b = katoRealZ u ^ k + katoRealZ' u ^ k) ∧
      (∃ b : katoRealB n s, katoRealIota s u b = katoRealZ u ^ (k + 1) + katoRealZ' u ^ (k + 1)) := by
  induction k with
  | zero =>
    refine ⟨⟨2, ?_⟩, ⟨AdjoinRoot.root _, ?_⟩⟩
    · rw [map_ofNat, pow_zero, pow_zero]
      norm_num
    · rw [katoRealIota_root, katoRealTheta, zero_add, pow_one, pow_one]
  | succ k ih =>
    obtain ⟨⟨b₀, h₀⟩, ⟨b₁, h₁⟩⟩ := ih
    refine ⟨⟨b₁, h₁⟩, ⟨AdjoinRoot.root _ * b₁ - b₀, ?_⟩⟩
    rw [map_sub, map_mul, katoRealIota_root, h₀, h₁, katoRealTheta]
    linear_combination (katoRealZ u ^ k + katoRealZ' u ^ k) * katoRealZ_mul

omit [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoRealTheta_mem (σ : katoTowG n) :
    ∃ b : katoRealB n s, katoRealIota s u b = katoTowLocAut hu σ (katoRealTheta u) := by
  obtain ⟨a, ha⟩ := katoRealZ_act hu σ
  obtain ⟨⟨b, hb⟩, -⟩ := katoRealIota_t (s := s) (u := u) a
  refine ⟨b, ?_⟩
  rw [hb, katoRealTheta, map_add, katoRealZ', map_pow, ha, ← pow_mul, mul_comm, pow_mul]

/-- The action of `σ ∈ G_n` on `B_n`: `X ↦ σ(θ)` (pulled back along the injective `ι`). -/
def katoRealTau (hs0 : s ≠ 0) (σ : katoTowG n) : katoRealB n s →ₐ[Localization.Away s] katoRealB n s :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (katoRealTheta_mem hu σ).choose (by
    apply katoRealIota_injective hu hs0
    change katoRealIota s u (aeval (katoRealTheta_mem hu σ).choose _) = _
    rw [← Polynomial.aeval_algHom_apply, (katoRealTheta_mem hu σ).choose_spec, map_zero]
    change aeval (katoRealLocAlg hu σ (katoRealTheta u)) _ = 0
    rw [Polynomial.aeval_algHom_apply, katoRealPsi_theta, map_zero])

theorem katoRealTau_spec (hs0 : s ≠ 0) (σ : katoTowG n) (b : katoRealB n s) :
    katoRealIota s u (katoRealTau hu hs0 σ b) = katoTowLocAut hu σ (katoRealIota s u b) := by
  have : (katoRealIota s u).comp (katoRealTau hu hs0 σ) =
      (katoRealLocAlg hu σ).comp (katoRealIota s u) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, katoRealTau, AdjoinRoot.liftAlgHom_root,
      (katoRealTheta_mem hu σ).choose_spec, katoRealIota_root]
    rfl
  exact AlgHom.congr_fun this b

/-- `σ ↦ τ_σ` as a group homomorphism `G_n → Aut(B_n)`. -/
def katoRealTauHom (hs0 : s ≠ 0) :
    katoTowG n →* (katoRealB n s →ₐ[Localization.Away s] katoRealB n s) where
  toFun := katoRealTau hu hs0
  map_one' := AlgHom.ext fun b => katoRealIota_injective hu hs0 (by
    rw [katoRealTau_spec, katoTowLocAut_one, RingHom.id_apply, AlgHom.one_apply])
  map_mul' σ τ := AlgHom.ext fun b => katoRealIota_injective hu hs0 (by
    rw [katoRealTau_spec, katoTowLocAut_mul, RingHom.comp_apply, AlgHom.mul_apply,
      katoRealTau_spec, katoRealTau_spec])

theorem katoRealDelta_iota (b : katoRealB n s) :
    katoTowLocAut hu (katoRealDelta n) (katoRealIota s u b) = katoRealIota s u b := by
  have : (katoRealLocAlg hu (katoRealDelta n)).comp (katoRealIota s u) = katoRealIota s u := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, katoRealIota_root]
    exact katoRealTheta_delta hu
  exact AlgHom.congr_fun this b

theorem katoRealTau_delta (hs0 : s ≠ 0) : katoRealTau hu hs0 (katoRealDelta n) = 1 :=
  AlgHom.ext fun b => katoRealIota_injective hu hs0 (by
    rw [katoRealTau_spec, AlgHom.one_apply]
    exact katoRealDelta_iota hu b)

theorem katoRealH_le_ker (hs0 : s ≠ 0) : katoRealH n ≤ (katoRealTauHom hu hs0).ker :=
  Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr (katoRealTau_delta hu hs0))

theorem katoRealTau_of_mem (hs0 : s ≠ 0) {σ : katoTowG n} (hσ : σ ∈ katoRealH n) :
    katoRealTau hu hs0 σ = 1 :=
  MonoidHom.mem_ker.mp (katoRealH_le_ker hu hs0 hσ)

/-- The induced action of `Γ_n = G_n / ⟨δ⟩` on `B_n`. -/
def katoRealTauBar (hs0 : s ≠ 0) :
    katoRealGamma n →* (katoRealB n s →ₐ[Localization.Away s] katoRealB n s) :=
  QuotientGroup.lift (katoRealH n) (katoRealTauHom hu hs0) (katoRealH_le_ker hu hs0)

/-- The ring maps of the left action of `Γ_n` on `Spec B_n`: `γ ↦ τ̄(γ⁻¹)`. -/
def katoRealGammaAct (hs0 : s ≠ 0) (γ : katoRealGamma n) :
    katoRealB n s →ₐ[Localization.Away s] katoRealB n s :=
  katoRealTauBar hu hs0 γ⁻¹

theorem katoRealGammaAct_mk (hs0 : s ≠ 0) (σ : katoTowG n) :
    katoRealGammaAct hu hs0 (σ : katoRealGamma n) = katoRealTau hu hs0 σ⁻¹ := by
  rw [katoRealGammaAct, ← QuotientGroup.mk_inv, katoRealTauBar, QuotientGroup.lift_mk]
  rfl

theorem katoRealGammaAct_one (hs0 : s ≠ 0) :
    katoRealGammaAct hu hs0 1 = AlgHom.id (Localization.Away s) (katoRealB n s) := by
  rw [katoRealGammaAct, inv_one, map_one]
  rfl

theorem katoRealGammaAct_mul (hs0 : s ≠ 0) (γ δ : katoRealGamma n) :
    katoRealGammaAct hu hs0 (γ * δ) =
      (katoRealGammaAct hu hs0 δ).comp (katoRealGammaAct hu hs0 γ) := by
  rw [katoRealGammaAct, katoRealGammaAct, katoRealGammaAct, mul_inv_rev, map_mul]
  rfl

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoRealZ_inj (hu0 : u ≠ 0) {ρ ρ' : katoTowG n}
    (h : katoTowLocAut hu ρ (katoRealZ u) = katoTowLocAut hu ρ' (katoRealZ u)) : ρ = ρ' := by
  rw [katoRealZ, katoTowLocAut_algebraMap, katoTowLocAut_algebraMap] at h
  exact katoTowIntAut_zeta_injective
    (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hu0) h)

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
theorem katoReal_two_isUnit_top (h2 : (2 : 𝓞 ℚ) ∣ s) : IsUnit (2 : Localization.Away u) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u
  rw [← map_ofNat (algebraMap (𝓞 (Kn n)) (Localization.Away u)) 2]
  refine isUnit_of_dvd_unit (map_dvd _ ?_) this
  rw [← hu, ← map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2]
  exact map_dvd _ h2

omit [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)] in
/-- Conjugates of `θ` differ by units: `x + x⁻¹ - y - y⁻¹ = x⁻¹ (x - y)(x - y⁻¹)`. -/
theorem katoReal_conj_isUnit (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) {ρ ρ' : katoTowG n}
    (h1 : ρ ≠ ρ') (h1' : ρ ≠ ρ' * katoRealDelta n) :
    IsUnit (katoTowLocAut hu ρ (katoRealTheta u) - katoTowLocAut hu ρ' (katoRealTheta u)) := by
  have : IsDomain (Localization.Away u) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  have h2A := katoReal_two_isUnit_top hu h2
  set x := katoTowLocAut hu ρ (katoRealZ u) with hxdef
  set x' := katoTowLocAut hu ρ (katoRealZ' u) with hx'def
  set y := katoTowLocAut hu ρ' (katoRealZ u) with hydef
  set y' := katoTowLocAut hu ρ' (katoRealZ' u) with hy'def
  have hx : x * x' = 1 := by rw [hxdef, hx'def, ← map_mul, katoRealZ_mul, map_one]
  have hy : y * y' = 1 := by rw [hydef, hy'def, ← map_mul, katoRealZ_mul, map_one]
  have hxN : x ^ (2 ^ (n + 2)) = 1 := katoRealZ_act_pow hu ρ
  have hyN : y ^ (2 ^ (n + 2)) = 1 := katoRealZ_act_pow hu ρ'
  have hy'N : y' ^ (2 ^ (n + 2)) = 1 := by rw [hy'def, ← map_pow, katoRealZ'_pow, map_one]
  have hxy : x ≠ y := fun h => h1 (katoRealZ_inj hu hu0 h)
  have hxy' : x ≠ y' := by
    intro h
    apply h1'
    apply katoRealZ_inj hu hu0
    rw [katoTowLocAut_mul, RingHom.comp_apply, katoRealZ_delta hu]
    exact h
  have e : katoTowLocAut hu ρ (katoRealTheta u) - katoTowLocAut hu ρ' (katoRealTheta u) =
      x' * ((x - y) * (x - y')) := by
    rw [katoRealTheta, map_add, map_add]
    linear_combination (y + y' - x) * hx - x' * hy
  rw [e]
  exact (IsUnit.of_mul_eq_one x (by rw [mul_comm, hx])).mul
    ((katoTow_isUnit_sub h2A hxN hyN hxy).mul (katoTow_isUnit_sub h2A hxN hy'N hxy'))

end RealAction

section RealCovers

variable {n : ℕ} {s : 𝓞 ℚ} {u : 𝓞 (Kn n)} [Algebra (Localization.Away s) (Localization.Away u)]
  [IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u)]
  (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u)
include hu

theorem katoRealGamma_graph_bijective (hs0 : s ≠ 0) (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) :
    Function.Bijective (katoRealGraphRing (katoRealGammaAct hu hs0)) := by
  have := katoRealB_nontrivial hs0
  let pb := AdjoinRoot.powerBasis' (katoRealPsi_monic (n := n) hs0)
  have hpb : pb.dim = 2 ^ n := (katoRealPsi_monic_natDegree (Localization.Away s) n).2
  refine katoRealGraphRing_bijective ((Finite.equivFin _).trans
    (finCongr (by rw [katoRealGamma_card, hpb]))) pb.basis (AdjoinRoot.root _)
    (fun j => pb.basis_eq_pow j) _ ?_
  intro γ γ' hne
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective γ
  obtain ⟨σ', rfl⟩ := QuotientGroup.mk_surjective γ'
  rw [katoRealGammaAct_mk, katoRealGammaAct_mk]
  apply katoRealIota_isUnit hu hs0
  rw [map_sub, katoRealTau_spec, katoRealTau_spec, katoRealIota_root]
  refine katoReal_conj_isUnit hu hu0 h2 (fun h => hne ?_) (fun h => hne ?_)
  · rw [inv_injective h]
  · rw [QuotientGroup.eq, h, mul_assoc, ← (katoRealDelta_comm n σ').eq, inv_mul_cancel_left]
    exact Subgroup.mem_zpowers _

/-- **`B_n` is the `δ`-invariant part.** The image of `ι : B_n → 𝓞 (Kn n)[1/u]` is exactly the
subring fixed by complex conjugation. -/
theorem katoRealIota_range_iff (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s)
    (a : Localization.Away u) :
    (∃ b : katoRealB n s, katoRealIota s u b = a) ↔ katoTowLocAut hu (katoRealDelta n) a = a := by
  have : IsDomain (Localization.Away u) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  constructor
  · rintro ⟨b, rfl⟩
    exact katoRealDelta_iota hu b
  · intro ha
    obtain ⟨⟨p, q⟩, rfl⟩ := katoRealL_surjective hu a
    refine ⟨p, ?_⟩
    rw [katoRealL_apply] at ha ⊢
    rw [map_add, map_mul, katoRealDelta_iota, katoRealDelta_iota, katoRealZ_delta hu] at ha
    have hq : katoRealIota s u q * (katoRealZ u - katoRealZ' u) = 0 := by
      linear_combination -ha
    have hne : katoRealZ u ≠ katoRealZ' u := by
      intro e
      apply katoRealDelta_ne_one n
      apply katoRealZ_inj hu hu0
      rw [katoRealZ_delta hu, katoTowLocAut_one, RingHom.id_apply]
      exact e.symm
    have hunit : IsUnit (katoRealZ u - katoRealZ' u) :=
      katoTow_isUnit_sub (katoReal_two_isUnit_top hu h2) katoRealZ_pow katoRealZ'_pow hne
    rw [hunit.mul_left_eq_zero.mp hq, zero_mul, add_zero]

/-- **The real layer `Spec B_n → Spec 𝓞 ℚ[1/s]` is a Galois cover with group
`Γ_n = G_n / ⟨δ⟩`.** -/
def katoRealCoverOf (hs0 : s ≠ 0) (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) :
    EtaleGaloisCover (Spec.map (CommRingCat.ofHom
      (algebraMap (Localization.Away s) (katoRealB n s)))) (katoRealGamma n) :=
  katoRealCoverMk (katoRealGammaAct hu hs0) (katoRealGammaAct_one hu hs0)
    (katoRealGammaAct_mul hu hs0) (katoRealGamma_graph_bijective hu hs0 hu0 h2)

theorem katoRealCoverOf_act (hs0 : s ≠ 0) (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s)
    (γ : katoRealGamma n) :
    (katoRealCoverOf hu hs0 hu0 h2).act γ = Spec.map (CommRingCat.ofHom
      (katoRealGammaAct hu hs0 γ : katoRealB n s →+* katoRealB n s)) := rfl

/-- The action of `h ∈ H` on `𝓞 (Kn n)[1/u]` as a `B_n`-algebra map (`h⁻¹`, for the left
action). -/
def katoRealTopAct (hs0 : s ≠ 0) (h : katoRealH n) :
    Localization.Away u →ₐ[katoRealB n s] Localization.Away u :=
  { katoTowLocAut hu (h : katoTowG n)⁻¹ with
    commutes' b := by
      change katoTowLocAut hu (h : katoTowG n)⁻¹ (katoRealIota s u b) = katoRealIota s u b
      rw [← katoRealTau_spec hu hs0, katoRealTau_of_mem hu hs0 (inv_mem h.2), AlgHom.one_apply] }

theorem katoRealTopAct_apply (hs0 : s ≠ 0) (h : katoRealH n) (a : Localization.Away u) :
    katoRealTopAct hu hs0 h a = katoTowLocAut hu (h : katoTowG n)⁻¹ a := rfl

theorem katoRealTopAct_one (hs0 : s ≠ 0) :
    katoRealTopAct hu hs0 1 = AlgHom.id (katoRealB n s) (Localization.Away u) :=
  AlgHom.ext fun a => by
    rw [katoRealTopAct_apply, OneMemClass.coe_one, inv_one, katoTowLocAut_one]
    rfl

theorem katoRealTopAct_mul (hs0 : s ≠ 0) (h k : katoRealH n) :
    katoRealTopAct hu hs0 (h * k) = (katoRealTopAct hu hs0 k).comp (katoRealTopAct hu hs0 h) :=
  AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, katoRealTopAct_apply, katoRealTopAct_apply, katoRealTopAct_apply,
      Subgroup.coe_mul, mul_inv_rev, katoTowLocAut_mul, RingHom.comp_apply]

theorem katoRealTop_graph_bijective (hs0 : s ≠ 0) (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) :
    Function.Bijective (katoRealGraphRing (katoRealTopAct hu hs0)) := by
  have : IsDomain (Localization.Away u) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  refine katoRealGraphRing_bijective ((Finite.equivFin _).trans (finCongr (katoRealH_card n)))
    (katoRealTopBasis hu hs0) (katoRealZ u) (katoRealTopBasis_apply hu hs0) _ ?_
  intro h k hne
  rw [katoRealTopAct_apply, katoRealTopAct_apply]
  refine katoTow_isUnit_sub (katoReal_two_isUnit_top hu h2) (katoRealZ_act_pow hu _)
    (katoRealZ_act_pow hu _) (fun e => hne ?_)
  exact Subtype.ext (inv_injective (katoRealZ_inj hu hu0 e))

/-- **The top layer `Spec 𝓞 (Kn n)[1/u] → Spec B_n` is a Galois cover with group
`H = ⟨δ⟩`.** -/
def katoRealCoverTopOf (hs0 : s ≠ 0) (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s) :
    EtaleGaloisCover (Spec.map (CommRingCat.ofHom
      (algebraMap (katoRealB n s) (Localization.Away u)))) (katoRealH n) :=
  katoRealCoverMk (katoRealTopAct hu hs0) (katoRealTopAct_one hu hs0) (katoRealTopAct_mul hu hs0)
    (katoRealTop_graph_bijective hu hs0 hu0 h2)

/-- The `H`-action on the top layer is the restriction of the `G_n`-action. -/
theorem katoRealCoverTopOf_act (hs0 : s ≠ 0) (hu0 : u ≠ 0) (h2 : (2 : 𝓞 ℚ) ∣ s)
    (h : katoRealH n) :
    (katoRealCoverTopOf hu hs0 hu0 h2).act h = katoTowActOf hu (h : katoTowG n) := rfl

/-- **Compatibility.** `σ ≫ ρ = ρ ≫ (σ mod H)`. -/
theorem katoRealActOf_rho (hs0 : s ≠ 0) (σ : katoTowG n) :
    katoTowActOf hu σ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (katoRealB n s) (Localization.Away u))) =
      Spec.map (CommRingCat.ofHom (algebraMap (katoRealB n s) (Localization.Away u))) ≫
        Spec.map (CommRingCat.ofHom (katoRealGammaAct hu hs0 (σ : katoRealGamma n) :
          katoRealB n s →+* katoRealB n s)) := by
  rw [katoTowActOf, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, katoRealGammaAct_mk]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext fun b => (katoRealTau_spec hu hs0 σ⁻¹ b).symm)

end RealCovers

section Concrete

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance katoRealHasFiniteBiproducts (X : Scheme.{0}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (n : ℕ)

/-- `B_n = 𝓞 ℚ[1/2][X]/(ψ_n)` is étale over `𝓞 ℚ[1/2]`. -/
instance katoRealEtaleBase : Algebra.Etale (Localization.Away (2 : 𝓞 ℚ)) (katoRealB n 2) :=
  katoRealB_etale two_ne_zero dvd_rfl

/-- `B_n` is finite over `𝓞 ℚ[1/2]`. -/
instance katoRealFiniteBase : Module.Finite (Localization.Away (2 : 𝓞 ℚ)) (katoRealB n 2) :=
  katoRealB_finite two_ne_zero

/-- `𝓞 (Kn n)[1/2]` is étale over `B_n`. -/
instance katoRealEtaleTop : Algebra.Etale (katoRealB n 2) (Localization.Away (2 : 𝓞 (Kn n))) :=
  katoRealTop_etale two_ne_zero dvd_rfl

/-- `𝓞 (Kn n)[1/2]` is finite over `B_n`. -/
instance katoRealFiniteTop : Module.Finite (katoRealB n 2) (Localization.Away (2 : 𝓞 (Kn n))) :=
  katoRealTop_finite (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2) two_ne_zero

/-- `B_n` is a domain. -/
instance katoRealIsDomain : IsDomain (katoRealB n 2) :=
  katoRealB_isDomain (u := (2 : 𝓞 (Kn n))) (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2)
    two_ne_zero two_ne_zero

/-- `Y_n^+ = Spec B_n`, the real layer. -/
abbrev katoRealYn : Scheme := Spec (CommRingCat.of (katoRealB n 2))

/-- `ρ_n : Y_n ⟶ Y_n^+`. -/
abbrev katoRealRho : katoTowYn n ⟶ katoRealYn n :=
  Spec.map (CommRingCat.ofHom (algebraMap (katoRealB n 2) (Localization.Away (2 : 𝓞 (Kn n)))))

/-- `π_n^+ : Y_n^+ ⟶ Y`. -/
abbrev katoRealPi : katoRealYn n ⟶ katoTowY :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) (katoRealB n 2)))

/-- `ρ_n` is étale. -/
instance katoRealRho_etale : Etale (katoRealRho n) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `ρ_n` is finite. -/
instance katoRealRho_isFinite : IsFinite (katoRealRho n) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- `π_n^+` is étale. -/
instance katoRealPi_etale : Etale (katoRealPi n) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `π_n^+` is finite. -/
instance katoRealPi_isFinite : IsFinite (katoRealPi n) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- `ρ_n` is separated. -/
instance katoRealRho_separated : IsSeparated (katoRealRho n) := inferInstance

/-- `ρ_n ≫ π_n^+ = π_n`. -/
theorem katoReal_comp : katoRealRho n ≫ katoRealPi n = katoTowPi n := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- **`Y_n^+ → Y` is a finite étale Galois cover with group `Γ_n = G_n / ⟨δ⟩`.** -/
def katoRealCover : EtaleGaloisCover (katoRealPi n) (katoRealGamma n) :=
  katoRealCoverOf (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2) two_ne_zero two_ne_zero dvd_rfl

/-- **`Y_n → Y_n^+` is a finite étale Galois cover with group `H = ⟨δ⟩`.** -/
def katoRealCoverTop : EtaleGaloisCover (katoRealRho n) (katoRealH n) :=
  katoRealCoverTopOf (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2) two_ne_zero two_ne_zero dvd_rfl

theorem katoRealCoverTop_act (h : katoRealH n) :
    (katoRealCoverTop n).act h = (katoTowCover n).act (h : katoTowG n) := rfl

/-- **Compatibility of the covers**: `σ ≫ ρ_n = ρ_n ≫ (σ mod ⟨δ⟩)`. -/
theorem katoRealCover_act_rho (σ : katoTowG n) :
    (katoTowCover n).act σ ≫ katoRealRho n =
      katoRealRho n ≫ (katoRealCover n).act (QuotientGroup.mk' (katoRealH n) σ) :=
  katoRealActOf_rho (map_ofNat (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) 2) two_ne_zero σ

/-- `Y_n → Y_n^+ → Y` as a Galois cover with group `G_n`. -/
def katoRealCoverComp : EtaleGaloisCover (katoRealRho n ≫ katoRealPi n) (katoTowG n) :=
  EtaleGaloisCover.ofEq (katoReal_comp n).symm (katoTowCover n)

/-- The comparison `ρ_! ⟶ ρ_*` for `ρ_n`. -/
theorem katoRealRho_shriekToStar_isIso : IsIso (etaleR1ShriekToStar (katoRealRho n)) :=
  katoC2ShriekToStar_isIso

/-- **Corestriction to the real subtower is the coefficient projection.** Under the
decompositions over `G_n` and `Γ_n = G_n / ⟨δ⟩`, the trace of `ρ_n : Y_n ⟶ Y_n^+` has
`(σ, γ)` entry `1` if `σ mod ⟨δ⟩ = γ` and `0` otherwise: it is `ℤ[G_n] → ℤ[G_n / ⟨δ⟩]`. -/
theorem katoReal_coefficient_projection [Fintype (katoTowG n)] [DecidableEq (katoRealGamma n)]
    (γ : katoRealGamma n) (F : EtaleAb katoTowY) :
    (etaleGalDecompApp (katoRealCoverComp n) F).inv ≫
      (etaleOrdinaryRestriction (katoRealRho n ≫ katoRealPi n) AddCommGrpCat.{0}).map
        ((etaleTrCompDirectImageIso (katoRealRho n) (katoRealPi n) F).hom ≫
          (etaleDirectImage (katoRealPi n) AddCommGrpCat.{0}).map
            ((etaleR1Trace (katoRealRho n) (katoRealRho_shriekToStar_isIso n)).app
              ((etaleOrdinaryRestriction (katoRealPi n) AddCommGrpCat.{0}).obj F))) ≫
      (etaleTrRestrictionCompIso (katoRealRho n) (katoRealPi n)
        ((etaleDirectImage (katoRealPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoRealPi n) AddCommGrpCat.{0}).obj F))).inv ≫
      (etaleOrdinaryRestriction (katoRealRho n) AddCommGrpCat.{0}).map
        ((etaleGalDecompApp (katoRealCover n) F).hom ≫
          biproduct.π (fun _ : katoRealGamma n =>
            ((etaleOrdinaryRestriction (katoRealPi n) AddCommGrpCat.{0}).obj F)) γ) ≫
      (etaleTrRestrictionCompIso (katoRealRho n) (katoRealPi n) F).hom =
    biproduct.desc (fun σ : katoTowG n => if QuotientGroup.mk' (katoRealH n) σ = γ then
      𝟙 ((etaleOrdinaryRestriction (katoRealRho n ≫ katoRealPi n) AddCommGrpCat.{0}).obj F)
      else 0) :=
  etaleGTU_tower_matrix (katoRealCoverComp n) (katoRealCover n) (QuotientGroup.mk' (katoRealH n))
    (katoRealCover_act_rho n) (katoRealRho_shriekToStar_isIso n) γ F

/-- **Corestriction to the real subtower, biproduct form**: the matrix
`(σ, γ) ↦ [σ mod ⟨δ⟩ = γ]`. -/
theorem katoReal_coefficient_biprod [Fintype (katoTowG n)] [Fintype (katoRealGamma n)]
    [DecidableEq (katoRealGamma n)] (F : EtaleAb katoTowY) :
    (etaleGalDecompApp (katoRealCoverComp n) F).inv ≫
      (etaleOrdinaryRestriction (katoRealRho n ≫ katoRealPi n) AddCommGrpCat.{0}).map
        ((etaleTrCompDirectImageIso (katoRealRho n) (katoRealPi n) F).hom ≫
          (etaleDirectImage (katoRealPi n) AddCommGrpCat.{0}).map
            ((etaleR1Trace (katoRealRho n) (katoRealRho_shriekToStar_isIso n)).app
              ((etaleOrdinaryRestriction (katoRealPi n) AddCommGrpCat.{0}).obj F))) ≫
      (etaleTrRestrictionCompIso (katoRealRho n) (katoRealPi n)
        ((etaleDirectImage (katoRealPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoRealPi n) AddCommGrpCat.{0}).obj F))).inv ≫
      (etaleOrdinaryRestriction (katoRealRho n) AddCommGrpCat.{0}).map
        (etaleGalDecompApp (katoRealCover n) F).hom ≫
      (etaleGTBRestrictionBiprod (katoRealRho n)
        (fun _ : katoRealGamma n =>
          (etaleOrdinaryRestriction (katoRealPi n) AddCommGrpCat.{0}).obj F)).hom ≫
      biproduct.map (fun _ : katoRealGamma n =>
        (etaleTrRestrictionCompIso (katoRealRho n) (katoRealPi n) F).hom) =
    biproduct.matrix (fun (σ : katoTowG n) (γ : katoRealGamma n) =>
      if QuotientGroup.mk' (katoRealH n) σ = γ then
        𝟙 ((etaleOrdinaryRestriction (katoRealRho n ≫ katoRealPi n) AddCommGrpCat.{0}).obj F)
      else 0) :=
  etaleGTB_tower_biprod (katoRealCoverComp n) (katoRealCover n) (QuotientGroup.mk' (katoRealH n))
    (katoRealCover_act_rho n) (katoRealRho_shriekToStar_isIso n) F

end Concrete

section ConcreteFull

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance katoRealFullHasFiniteBiproducts (X : Scheme.{0}) :
    HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (n M : ℕ) [NeZero M]

theorem katoRealFull_ne_zero : (2 : 𝓞 ℚ) * (M : 𝓞 ℚ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))

theorem katoRealFull_ne_zero_top : (2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))

/-- `B_n[1/M] = 𝓞 ℚ[1/(2M)][X]/(ψ_n)` is étale over `𝓞 ℚ[1/(2M)]`. -/
instance katoRealEtaleBaseFull :
    Algebra.Etale (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) (katoRealB n ((2 : 𝓞 ℚ) * M)) :=
  katoRealB_etale (katoRealFull_ne_zero M) (dvd_mul_right 2 _)

/-- `B_n[1/M]` is finite over `𝓞 ℚ[1/(2M)]`. -/
instance katoRealFiniteBaseFull :
    Module.Finite (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) (katoRealB n ((2 : 𝓞 ℚ) * M)) :=
  katoRealB_finite (katoRealFull_ne_zero M)

/-- `𝓞 (Kn n)[1/(2M)]` is étale over `B_n[1/M]`. -/
instance katoRealEtaleTopFull : Algebra.Etale (katoRealB n ((2 : 𝓞 ℚ) * M))
    (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
  katoRealTop_etale (katoRealFull_ne_zero M) (dvd_mul_right 2 _)

/-- `𝓞 (Kn n)[1/(2M)]` is finite over `B_n[1/M]`. -/
instance katoRealFiniteTopFull : Module.Finite (katoRealB n ((2 : 𝓞 ℚ) * M))
    (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
  katoRealTop_finite (katoCyc_twoM_eq n M) (katoRealFull_ne_zero M)

/-- `B_n[1/M]` is a domain. -/
instance katoRealIsDomainFull : IsDomain (katoRealB n ((2 : 𝓞 ℚ) * M)) :=
  katoRealB_isDomain (katoCyc_twoM_eq n M) (katoRealFull_ne_zero M)
    (katoRealFull_ne_zero_top n M)

/-- `U_n^+ = Spec B_n[1/M]`. -/
abbrev katoRealUn : Scheme := Spec (CommRingCat.of (katoRealB n ((2 : 𝓞 ℚ) * M)))

/-- `ρ_n : U_n ⟶ U_n^+`. -/
abbrev katoRealRhoFull : katoTowUn n M ⟶ katoRealUn n M :=
  Spec.map (CommRingCat.ofHom (algebraMap (katoRealB n ((2 : 𝓞 ℚ) * M))
    (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))))

/-- `π_n^+ : U_n^+ ⟶ U`. -/
abbrev katoRealPiFull : katoRealUn n M ⟶ katoTowU M :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
    (katoRealB n ((2 : 𝓞 ℚ) * M))))

/-- `U_n ⟶ U_n^+` is étale. -/
instance katoRealRhoFull_etale : Etale (katoRealRhoFull n M) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `U_n ⟶ U_n^+` is finite. -/
instance katoRealRhoFull_isFinite : IsFinite (katoRealRhoFull n M) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- `U_n^+ ⟶ U` is étale. -/
instance katoRealPiFull_etale : Etale (katoRealPiFull n M) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `U_n^+ ⟶ U` is finite. -/
instance katoRealPiFull_isFinite : IsFinite (katoRealPiFull n M) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- `U_n ⟶ U_n^+` is separated. -/
instance katoRealRhoFull_separated : IsSeparated (katoRealRhoFull n M) := inferInstance

omit [NeZero M] in
/-- `ρ_n ≫ π_n^+ = πU n M`. -/
theorem katoRealFull_comp : katoRealRhoFull n M ≫ katoRealPiFull n M = katoTowPiU n M := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- **`U_n^+ → U` is a finite étale Galois cover with group `Γ_n`.** -/
def katoRealCoverFull : EtaleGaloisCover (katoRealPiFull n M) (katoRealGamma n) :=
  katoRealCoverOf (katoCyc_twoM_eq n M) (katoRealFull_ne_zero M) (katoRealFull_ne_zero_top n M)
    (dvd_mul_right 2 _)

/-- **`U_n → U_n^+` is a finite étale Galois cover with group `H = ⟨δ⟩`.** -/
def katoRealCoverTopFull : EtaleGaloisCover (katoRealRhoFull n M) (katoRealH n) :=
  katoRealCoverTopOf (katoCyc_twoM_eq n M) (katoRealFull_ne_zero M)
    (katoRealFull_ne_zero_top n M) (dvd_mul_right 2 _)

theorem katoRealCoverTopFull_act (h : katoRealH n) :
    (katoRealCoverTopFull n M).act h = (katoTowCoverFull n M).act (h : katoTowG n) := rfl

/-- **Compatibility of the covers at level `2M`.** -/
theorem katoRealCoverFull_act_rho (σ : katoTowG n) :
    (katoTowCoverFull n M).act σ ≫ katoRealRhoFull n M =
      katoRealRhoFull n M ≫ (katoRealCoverFull n M).act (QuotientGroup.mk' (katoRealH n) σ) :=
  katoRealActOf_rho (katoCyc_twoM_eq n M) (katoRealFull_ne_zero M) σ

/-- `U_n → U_n^+ → U` as a Galois cover with group `G_n`. -/
def katoRealCoverCompFull :
    EtaleGaloisCover (katoRealRhoFull n M ≫ katoRealPiFull n M) (katoTowG n) :=
  EtaleGaloisCover.ofEq (katoRealFull_comp n M).symm (katoTowCoverFull n M)

/-- The comparison `ρ_! ⟶ ρ_*` for `U_n ⟶ U_n^+`. -/
theorem katoRealRhoFull_shriekToStar_isIso : IsIso (etaleR1ShriekToStar (katoRealRhoFull n M)) :=
  katoC2ShriekToStar_isIso

/-- **Coefficient projection at level `2M`.** -/
theorem katoReal_coefficient_projection_full [Fintype (katoTowG n)]
    [DecidableEq (katoRealGamma n)] (γ : katoRealGamma n) (F : EtaleAb (katoTowU M)) :
    (etaleGalDecompApp (katoRealCoverCompFull n M) F).inv ≫
      (etaleOrdinaryRestriction (katoRealRhoFull n M ≫ katoRealPiFull n M) AddCommGrpCat.{0}).map
        ((etaleTrCompDirectImageIso (katoRealRhoFull n M) (katoRealPiFull n M) F).hom ≫
          (etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).map
            ((etaleR1Trace (katoRealRhoFull n M) (katoRealRhoFull_shriekToStar_isIso n M)).app
              ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F))) ≫
      (etaleTrRestrictionCompIso (katoRealRhoFull n M) (katoRealPiFull n M)
        ((etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F))).inv ≫
      (etaleOrdinaryRestriction (katoRealRhoFull n M) AddCommGrpCat.{0}).map
        ((etaleGalDecompApp (katoRealCoverFull n M) F).hom ≫
          biproduct.π (fun _ : katoRealGamma n =>
            ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F)) γ) ≫
      (etaleTrRestrictionCompIso (katoRealRhoFull n M) (katoRealPiFull n M) F).hom =
    biproduct.desc (fun σ : katoTowG n => if QuotientGroup.mk' (katoRealH n) σ = γ then
      𝟙 ((etaleOrdinaryRestriction (katoRealRhoFull n M ≫ katoRealPiFull n M)
        AddCommGrpCat.{0}).obj F)
      else 0) :=
  etaleGTU_tower_matrix (katoRealCoverCompFull n M) (katoRealCoverFull n M)
    (QuotientGroup.mk' (katoRealH n)) (katoRealCoverFull_act_rho n M)
    (katoRealRhoFull_shriekToStar_isIso n M) γ F

/-- **Coefficient projection at level `2M`, biproduct form.** -/
theorem katoReal_coefficient_biprod_full [Fintype (katoTowG n)] [Fintype (katoRealGamma n)]
    [DecidableEq (katoRealGamma n)] (F : EtaleAb (katoTowU M)) :
    (etaleGalDecompApp (katoRealCoverCompFull n M) F).inv ≫
      (etaleOrdinaryRestriction (katoRealRhoFull n M ≫ katoRealPiFull n M) AddCommGrpCat.{0}).map
        ((etaleTrCompDirectImageIso (katoRealRhoFull n M) (katoRealPiFull n M) F).hom ≫
          (etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).map
            ((etaleR1Trace (katoRealRhoFull n M) (katoRealRhoFull_shriekToStar_isIso n M)).app
              ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F))) ≫
      (etaleTrRestrictionCompIso (katoRealRhoFull n M) (katoRealPiFull n M)
        ((etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F))).inv ≫
      (etaleOrdinaryRestriction (katoRealRhoFull n M) AddCommGrpCat.{0}).map
        (etaleGalDecompApp (katoRealCoverFull n M) F).hom ≫
      (etaleGTBRestrictionBiprod (katoRealRhoFull n M)
        (fun _ : katoRealGamma n =>
          (etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F)).hom ≫
      biproduct.map (fun _ : katoRealGamma n =>
        (etaleTrRestrictionCompIso (katoRealRhoFull n M) (katoRealPiFull n M) F).hom) =
    biproduct.matrix (fun (σ : katoTowG n) (γ : katoRealGamma n) =>
      if QuotientGroup.mk' (katoRealH n) σ = γ then
        𝟙 ((etaleOrdinaryRestriction (katoRealRhoFull n M ≫ katoRealPiFull n M)
          AddCommGrpCat.{0}).obj F)
      else 0) :=
  etaleGTB_tower_biprod (katoRealCoverCompFull n M) (katoRealCoverFull n M)
    (QuotientGroup.mk' (katoRealH n)) (katoRealCoverFull_act_rho n M)
    (katoRealRhoFull_shriekToStar_isIso n M) F

end ConcreteFull

end ZInQ.Manuscript.RC.KatoSupport

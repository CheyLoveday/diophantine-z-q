import Mathlib

/-!
# The Artin factor `E[(ℤ/m)ˣ]`: Galois descent of `(Ω ⊗_E E[(ℤ/m)ˣ])^G` (generic)

Let `E` be a field, `Ω` an `E`-field with a group `G` acting through `act : G →* Gal(Ω/E)`, and `F` a field
with `IsCyclotomicExtension {m} ℚ F`, a primitive `m`-th root `ζ`, an embedding `ε : F →ₐ[ℚ] Ω`, a character
`κ : G →* (ℤ/m)ˣ` and `sig : (ℤ/m)ˣ →* Gal(F/ℚ)` with `sig a ζ = ζ^a` (`hsig`) and `σ (ε z) = ε (sig (κ σ) z)`
(`hκ`). All ring and algebra structures are parameters, so every instance is chosen at instantiation.

On `W = E[(ℤ/m)ˣ]` let `[g]` be left multiplication by `g` (`mulG`), and let `σ ∈ G` act on `Ω ⊗_E W` by
`σ ⊗ [κ σ]⁻¹` (`rhoA`); `artinInv` is the submodule of invariants.

* `artinPsi E ε sig : E ⊗_ℚ F →ₗ[E] Ω ⊗_E W`, `y ↦ Σ_a ε'((id ⊗ sig a⁻¹) y) ⊗ [a]`, with `ε'` the
  `E`-linear extension of `ε` (this is `Φ⁻¹`);
* `artinPsi_mem`: its values are invariant (PROVED, from `hκ`);
* `artinPsi_sig`: `Φ⁻¹ ∘ (id ⊗ sig g) = (id ⊗ [g]) ∘ Φ⁻¹` (PROVED; the same `g` on both sides);
* `artinPsi_injective` (PROVED, Vandermonde) and `artinPsi_surjective`: every invariant is a value (PROVED,
  Vandermonde over `Ω` and descent of the coefficients under the hypothesis `hfix : Ω^G = E`);
* **`artinEquiv : E ⊗_ℚ F ≃ₗ[E] (Ω ⊗_E W)^G`** and **`artinEquiv_symm_mulG`**: with `Φ = artinEquiv.symm`,
  `Φ ∘ (id ⊗ [g]) = (id ⊗ sig g) ∘ Φ` on the invariants (PROVED);
* `fixed_of_isGalois`: `hfix` when `Ω/E` is Galois and `act` is onto (PROVED, infinite Galois theory);
* the level-`0` branch, read as level `1`: `isCyclotomicExtension_one_zero : IsCyclotomicExtension {1} ℚ
  (CyclotomicField 0 ℚ)` and `artinEquivZero : E ⊗_ℚ CyclotomicField 0 ℚ ≃ₗ[E] (Ω ⊗_E E[(ℤ/1)ˣ])^G` (PROVED).

For `F = ℚ(ζ_m)`, `sig g = σ_g` (`ζ_m ↦ ζ_m^g`), `κ` the cyclotomic character modulo `m`, `Ω = ℚ̄_p` and
`G = G_{ℚ_p}`, `Φ` is the identification `D_dR(E[(ℤ/m)ˣ]) = (ℚ̄_p ⊗ E[(ℤ/m)ˣ])^{G} ≅ ℚ_p ⊗ ℚ(ζ_m)` of the
Artin factor of the induced representation, with `[g] ↔ σ_g`.

Local instances: `isCyclotomicExtension_one_zero`, in section `Zero` only.
-/

noncomputable section

namespace ZInQ.Contrib.PAdicHodge.ArtinDdR

open TensorProduct

section GroupAlgebra

variable (E : Type*) [Field E] (m : ℕ)

/-- The group algebra `E[(ℤ/m)ˣ]`. -/
abbrev W : Type _ := MonoidAlgebra E (ZMod m)ˣ

/-- `[g]`: left multiplication by `g` on `E[(ℤ/m)ˣ]`. -/
def mulG (g : (ZMod m)ˣ) : W E m →ₗ[E] W E m := LinearMap.mulLeft E (MonoidAlgebra.of E _ g)

theorem mulG_of (g a : (ZMod m)ˣ) :
    mulG E m g (MonoidAlgebra.of E _ a) = MonoidAlgebra.of E _ (g * a) := by
  simp [mulG, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

end GroupAlgebra

section Action

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] {m : ℕ} {G : Type*} [Group G]
  (act : G →* (Ω ≃ₐ[E] Ω)) (κ : G →* (ZMod m)ˣ)

/-- `σ ⊗ [κ σ]⁻¹` on `Ω ⊗_E E[(ℤ/m)ˣ]`. -/
def rhoA (σ : G) : Ω ⊗[E] W E m →ₗ[E] Ω ⊗[E] W E m :=
  TensorProduct.map (act σ).toLinearMap (mulG E m (κ σ)⁻¹)

theorem rhoA_tmul (σ : G) (c : Ω) (w : W E m) :
    rhoA act κ σ (c ⊗ₜ w) = act σ c ⊗ₜ mulG E m (κ σ)⁻¹ w := by
  simp [rhoA, TensorProduct.map_tmul]

/-- The invariants `(Ω ⊗_E E[(ℤ/m)ˣ])^G` for the action `σ ⊗ [κ σ]⁻¹`. -/
def artinInv : Submodule E (Ω ⊗[E] W E m) where
  carrier := {x | ∀ σ, rhoA act κ σ x = x}
  add_mem' {x y} hx hy σ := by rw [map_add, hx σ, hy σ]
  zero_mem' σ := map_zero _
  smul_mem' c x hx σ := by rw [map_smul, hx σ]

theorem mem_artinInv {x : Ω ⊗[E] W E m} : x ∈ artinInv act κ ↔ ∀ σ, rhoA act κ σ x = x :=
  Iff.rfl

/-- `id ⊗ [g]` preserves the invariants. -/
theorem lTensor_mulG_mem (g : (ZMod m)ˣ) {x : Ω ⊗[E] W E m} (hx : x ∈ artinInv act κ) :
    LinearMap.lTensor Ω (mulG E m g) x ∈ artinInv act κ := by
  intro σ
  have hc : ∀ z, rhoA act κ σ (LinearMap.lTensor Ω (mulG E m g) z) =
      LinearMap.lTensor Ω (mulG E m g) (rhoA act κ σ z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c w =>
      rw [LinearMap.lTensor_tmul, rhoA_tmul, rhoA_tmul, LinearMap.lTensor_tmul, mulG, mulG,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
        mul_left_comm]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  rw [hc, hx σ]

/-- The coefficient of `[b]`: `Ω ⊗_E E[(ℤ/m)ˣ] → Ω`. -/
def coeffAt (b : (ZMod m)ˣ) : Ω ⊗[E] W E m →ₗ[E] Ω :=
  (TensorProduct.rid E Ω).toLinearMap ∘ₗ
    LinearMap.lTensor Ω (Finsupp.lapply b ∘ₗ (MonoidAlgebra.coeffLinearEquiv E).toLinearMap)

theorem coeffAt_tmul (b : (ZMod m)ˣ) (c : Ω) (w : W E m) : coeffAt b (c ⊗ₜ w) = w.coeff b • c := by
  simp [coeffAt, MonoidAlgebra.coeffLinearEquiv_apply]

theorem coeffAt_of (b a : (ZMod m)ˣ) (c : Ω) :
    coeffAt (E := E) b (c ⊗ₜ MonoidAlgebra.of E _ a) = if a = b then c else 0 := by
  rw [coeffAt_tmul, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

theorem coeffAt_rhoA (σ : G) (b : (ZMod m)ˣ) (x : Ω ⊗[E] W E m) :
    coeffAt b (rhoA act κ σ x) = act σ (coeffAt (κ σ * b) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c w =>
    rw [rhoA_tmul, coeffAt_tmul, coeffAt_tmul, mulG, LinearMap.mulLeft_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single_mul_apply, inv_inv, one_mul, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `Ω^G = E` from Galois theory, when `G` acts through all of `Gal(Ω/E)` (PROVED). -/
theorem fixed_of_isGalois [IsGalois E Ω] (hact : Function.Surjective act) (c : Ω)
    (hc : ∀ σ, act σ c = c) : ∃ e, algebraMap E Ω e = c := by
  have h1 : c ∈ IntermediateField.fixedField (⊥ : IntermediateField E Ω).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f _
    obtain ⟨σ, rfl⟩ := hact f
    exact hc σ
  rw [InfiniteGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at h1
  exact h1

variable [NeZero m]

omit [Algebra E Ω] in
theorem W_eq_sum (w : W E m) : w = ∑ b : (ZMod m)ˣ, w.coeff b • MonoidAlgebra.of E _ b := by
  apply MonoidAlgebra.ext
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  exact (Finsupp.univ_sum_single _).symm

/-- An element of `Ω ⊗_E E[(ℤ/m)ˣ]` is the sum of its coefficients. -/
theorem eq_sum_coeffAt (x : Ω ⊗[E] W E m) :
    x = ∑ b : (ZMod m)ˣ, coeffAt b x ⊗ₜ MonoidAlgebra.of E _ b := by
  induction x using TensorProduct.inductionOn with
  | tmul c w =>
    simp only [coeffAt_tmul]
    conv_lhs => rw [W_eq_sum w]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl (fun b _ => (TensorProduct.smul_tmul _ _ _).symm)
  | add x y hx hy =>
    rw [show (∑ b : (ZMod m)ˣ, coeffAt b (x + y) ⊗ₜ MonoidAlgebra.of E _ b) =
        (∑ b : (ZMod m)ˣ, coeffAt b x ⊗ₜ MonoidAlgebra.of E _ b) +
          ∑ b : (ZMod m)ˣ, coeffAt b y ⊗ₜ MonoidAlgebra.of E _ b by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun b _ => by rw [map_add, TensorProduct.add_tmul]), ← hx, ← hy]

theorem eq_of_coeffAt {x x' : Ω ⊗[E] W E m} (h : ∀ b, coeffAt b x = coeffAt b x') : x = x' := by
  rw [eq_sum_coeffAt x, eq_sum_coeffAt x']
  exact Finset.sum_congr rfl (fun b _ => by rw [h b])

end Action

section Scalars

variable (E Ω F : Type*) [Field E] [Field Ω] [Field F] [Algebra ℚ E] [Algebra ℚ Ω] [Algebra ℚ F]
  [Algebra E Ω] [IsScalarTower ℚ E Ω]

/-- The `E`-linear extension `E ⊗_ℚ F → Ω` of `ε : F → Ω`. -/
def epsE (ε : F →ₐ[ℚ] Ω) : E ⊗[ℚ] F →ₐ[E] Ω :=
  Algebra.TensorProduct.lift (Algebra.ofId E Ω) ε (fun _ _ => Commute.all _ _)

theorem epsE_tmul (ε : F →ₐ[ℚ] Ω) (e : E) (z : F) :
    epsE E Ω F ε (e ⊗ₜ z) = algebraMap E Ω e * ε z := by
  simp [epsE, Algebra.TensorProduct.lift_tmul]

/-- `id ⊗ s` on `E ⊗_ℚ F`. -/
def sigE (s : F ≃ₐ[ℚ] F) : E ⊗[ℚ] F →ₐ[E] E ⊗[ℚ] F :=
  Algebra.TensorProduct.map (AlgHom.id E E) (s : F →ₐ[ℚ] F)

theorem sigE_tmul (s : F ≃ₐ[ℚ] F) (e : E) (z : F) : sigE E F s (e ⊗ₜ z) = e ⊗ₜ s z := by
  simp [sigE, Algebra.TensorProduct.map_tmul]

theorem sigE_mul (s t : F ≃ₐ[ℚ] F) (y : E ⊗[ℚ] F) :
    sigE E F (s * t) y = sigE E F s (sigE E F t y) := by
  induction y using TensorProduct.inductionOn with
  | tmul e z => rw [sigE_tmul, sigE_tmul, sigE_tmul, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem sigE_eq_lTensor (s : F ≃ₐ[ℚ] F) (y : E ⊗[ℚ] F) :
    sigE E F s y = LinearMap.lTensor E s.toLinearMap y := by
  induction y using TensorProduct.inductionOn with
  | tmul e z => rw [sigE_tmul, LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

end Scalars

section Psi

variable {E Ω F : Type*} [Field E] [Field Ω] [Field F] [Algebra ℚ E] [Algebra ℚ Ω] [Algebra ℚ F]
  [Algebra E Ω] [IsScalarTower ℚ E Ω] {m : ℕ} [NeZero m] {G : Type*} [Group G]
  (act : G →* (Ω ≃ₐ[E] Ω)) (ε : F →ₐ[ℚ] Ω) (κ : G →* (ZMod m)ˣ) (sig : (ZMod m)ˣ →* (F ≃ₐ[ℚ] F))

variable (E) in
/-- **`Φ⁻¹ : E ⊗_ℚ F → Ω ⊗_E E[(ℤ/m)ˣ]`**: `y ↦ Σ_a ε'((id ⊗ sig a⁻¹) y) ⊗ [a]`. -/
def artinPsi : E ⊗[ℚ] F →ₗ[E] Ω ⊗[E] W E m :=
  ∑ a : (ZMod m)ˣ, (TensorProduct.mk E Ω (W E m)).flip (MonoidAlgebra.of E _ a) ∘ₗ
    ((epsE E Ω F ε).comp (sigE E F (sig a⁻¹))).toLinearMap

theorem artinPsi_apply (y : E ⊗[ℚ] F) :
    artinPsi E ε sig y =
      ∑ a : (ZMod m)ˣ, epsE E Ω F ε (sigE E F (sig a⁻¹) y) ⊗ₜ MonoidAlgebra.of E _ a := by
  simp [artinPsi, LinearMap.sum_apply]

theorem coeffAt_artinPsi (b : (ZMod m)ˣ) (y : E ⊗[ℚ] F) :
    coeffAt b (artinPsi E ε sig y) = epsE E Ω F ε (sigE E F (sig b⁻¹) y) := by
  rw [artinPsi_apply, map_sum]
  simp only [coeffAt_of]
  simp [Finset.sum_ite_eq']

omit [NeZero m] in
variable {act ε κ sig} in
theorem act_epsE (hκ : ∀ σ z, act σ (ε z) = ε (sig (κ σ) z)) (σ : G) (y : E ⊗[ℚ] F) :
    act σ (epsE E Ω F ε y) = epsE E Ω F ε (sigE E F (sig (κ σ)) y) := by
  induction y using TensorProduct.inductionOn with
  | tmul e z => rw [sigE_tmul, epsE_tmul, epsE_tmul, map_mul, AlgEquiv.commutes, hκ]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {act ε κ sig} in
/-- **`Φ⁻¹` lands in the invariants** (PROVED). -/
theorem artinPsi_mem (hκ : ∀ σ z, act σ (ε z) = ε (sig (κ σ) z)) (y : E ⊗[ℚ] F) :
    artinPsi E ε sig y ∈ artinInv act κ := by
  intro σ
  rw [artinPsi_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (κ σ)⁻¹) _ _ (fun a => ?_)
  rw [rhoA_tmul, mulG_of, act_epsE hκ, ← sigE_mul, ← map_mul, Equiv.coe_mulLeft, mul_inv_rev, inv_inv,
    mul_comm (κ σ) a⁻¹]

/-- **The intertwining** `Φ⁻¹ ∘ (id ⊗ sig g) = (id ⊗ [g]) ∘ Φ⁻¹` (PROVED; no inverse). -/
theorem artinPsi_sig (g : (ZMod m)ˣ) (y : E ⊗[ℚ] F) :
    artinPsi E ε sig (LinearMap.lTensor E (sig g).toLinearMap y) =
      LinearMap.lTensor Ω (mulG E m g) (artinPsi E ε sig y) := by
  rw [← sigE_eq_lTensor, artinPsi_apply, artinPsi_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun a => ?_)
  rw [LinearMap.lTensor_tmul, mulG_of, ← sigE_mul, ← map_mul, Equiv.coe_mulLeft, mul_inv_rev, inv_inv,
    mul_inv_cancel_left]

end Psi

section Descent

variable {E Ω F : Type*} [Field E] [Field Ω] [Field F] [Algebra ℚ E] [Algebra ℚ Ω] [Algebra ℚ F]
  [Algebra E Ω] [IsScalarTower ℚ E Ω] {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ F] {ζ : F}
  (hζ : IsPrimitiveRoot ζ m)

variable (E) in
/-- The `E`-basis `1 ⊗ ζ^i` of `E ⊗_ℚ F`. -/
def basisE : Module.Basis (Fin (hζ.powerBasis ℚ).dim) E (E ⊗[ℚ] F) :=
  Algebra.TensorProduct.basis E (hζ.powerBasis ℚ).basis

theorem basisE_apply (i : Fin (hζ.powerBasis ℚ).dim) : basisE E hζ i = (1 : E) ⊗ₜ (ζ ^ (i : ℕ)) := by
  simp only [basisE, Algebra.TensorProduct.basis_apply, PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen]

theorem dim_eq_card : (hζ.powerBasis ℚ).dim = Fintype.card (ZMod m)ˣ := by
  rw [← PowerBasis.finrank, IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)),
    ZMod.card_units_eq_totient]

variable {G : Type*} [Group G] (act : G →* (Ω ≃ₐ[E] Ω)) (ε : F →ₐ[ℚ] Ω) (κ : G →* (ZMod m)ˣ)
  (sig : (ZMod m)ˣ →* (F ≃ₐ[ℚ] F))

variable (ζ) in
/-- `ξ_b = ε(sig b⁻¹ ζ)`, the image of `ζ` at the embedding of the coset `b`. -/
def xi (b : (ZMod m)ˣ) : Ω := ε (sig b⁻¹ ζ)

theorem epsE_sigE_basisE (b : (ZMod m)ˣ) (i : Fin (hζ.powerBasis ℚ).dim) :
    epsE E Ω F ε (sigE E F (sig b⁻¹) (basisE E hζ i)) = xi ζ ε sig b ^ (i : ℕ) := by
  rw [basisE_apply, sigE_tmul, epsE_tmul, map_one, one_mul, map_pow, map_pow, xi]

theorem epsE_sigE_eq_sum (b : (ZMod m)ˣ) (y : E ⊗[ℚ] F) :
    epsE E Ω F ε (sigE E F (sig b⁻¹) y) =
      ∑ i, algebraMap E Ω ((basisE E hζ).repr y i) * xi ζ ε sig b ^ (i : ℕ) := by
  conv_lhs => rw [← (basisE E hζ).sum_repr y]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, map_smul, epsE_sigE_basisE, Algebra.smul_def]

omit [IsCyclotomicExtension {m} ℚ F] in
include hζ in
theorem xi_injective (hsig : ∀ a, sig a ζ = ζ ^ ((a : ZMod m)).val) : Function.Injective (xi ζ ε sig) := by
  intro b b' h
  have hε : IsPrimitiveRoot (ε ζ) m := hζ.map_of_injective ε.toRingHom.injective
  simp only [xi, hsig, map_pow] at h
  have h1 := hε.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
  have h2 : ((b⁻¹ : (ZMod m)ˣ) : ZMod m) = ((b'⁻¹ : (ZMod m)ˣ) : ZMod m) := ZMod.val_injective m h1
  exact inv_injective (Units.ext h2)

/-- **Vandermonde**: `Σ_i d_i ξ_b^i = 0` for every `b` forces `d = 0`. -/
theorem vand_zero (hsig : ∀ a, sig a ζ = ζ ^ ((a : ZMod m)).val) (d : Fin (hζ.powerBasis ℚ).dim → Ω)
    (h : ∀ b, ∑ i, d i * xi ζ ε sig b ^ (i : ℕ) = 0) : d = 0 := by
  classical
  have hP : (∑ i : Fin (hζ.powerBasis ℚ).dim, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (xi_injective hζ ε sig hsig)
    · intro b
      rw [Polynomial.eval_finsetSum]
      simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using h b
    · rw [← dim_eq_card hζ]
      by_cases h0 : (∑ i : Fin (hζ.powerBasis ℚ).dim, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)) = 0
      · rw [h0, Polynomial.natDegree_zero]
        exact (hζ.powerBasis ℚ).dim_pos
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.degree_sum_fin_lt d)
  funext i
  have h1 := congrArg (fun q => Polynomial.coeff q (i : ℕ)) hP
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single i] at h1
  · simpa using h1
  · intro j _ hj
    rw [ite_eq_right_iff]
    exact fun h' => absurd (Fin.ext h'.symm) hj
  · simp

include hζ in
/-- **`Φ⁻¹` is injective** (PROVED). -/
theorem artinPsi_injective (hsig : ∀ a, sig a ζ = ζ ^ ((a : ZMod m)).val) :
    Function.Injective (artinPsi E ε sig) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have hb : ∀ b, ∑ i, algebraMap E Ω ((basisE E hζ).repr y i) * xi ζ ε sig b ^ (i : ℕ) = 0 := fun b => by
    rw [← epsE_sigE_eq_sum hζ ε sig, ← coeffAt_artinPsi, hy, map_zero]
  have hd := vand_zero hζ ε sig hsig _ hb
  rw [← (basisE E hζ).sum_repr y]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hi : algebraMap E Ω ((basisE E hζ).repr y i) = 0 := congrFun hd i
  rw [(map_eq_zero_iff _ (algebraMap E Ω).injective).1 hi, zero_smul]

omit [IsCyclotomicExtension {m} ℚ F] [NeZero m] [Algebra ℚ E] [IsScalarTower ℚ E Ω] in
theorem act_xi (hκ : ∀ σ z, act σ (ε z) = ε (sig (κ σ) z)) (σ : G) (b : (ZMod m)ˣ) :
    act σ (xi ζ ε sig (κ σ * b)) = xi ζ ε sig b := by
  have e : κ σ * (κ σ * b)⁻¹ = b⁻¹ := by rw [mul_inv_rev, mul_comm b⁻¹, mul_inv_cancel_left]
  rw [xi, xi, hκ, ← AlgEquiv.mul_apply, ← map_mul, e]

include hζ in
/-- **Every invariant is a value of `Φ⁻¹`** (PROVED; Vandermonde over `Ω` and descent by `Ω^G = E`). -/
theorem artinPsi_surjective (hκ : ∀ σ z, act σ (ε z) = ε (sig (κ σ) z))
    (hsig : ∀ a, sig a ζ = ζ ^ ((a : ZMod m)).val)
    (hfix : ∀ c : Ω, (∀ σ, act σ c = c) → ∃ e, algebraMap E Ω e = c)
    {x : Ω ⊗[E] W E m} (hx : x ∈ artinInv act κ) : ∃ y, artinPsi E ε sig y = x := by
  classical
  let M : Matrix (ZMod m)ˣ (Fin (hζ.powerBasis ℚ).dim) Ω := Matrix.of fun b i => xi ζ ε sig b ^ (i : ℕ)
  have hM : ∀ d b, M.mulVecLin d b = ∑ i, d i * xi ζ ε sig b ^ (i : ℕ) := fun d b => by
    simp [M, Matrix.mulVec, dotProduct, mul_comm]
  have hMinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    exact vand_zero hζ ε sig hsig d (fun b => by rw [← hM, hd, Pi.zero_apply])
  have hMsurj : Function.Surjective M.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, dim_eq_card hζ])).1 hMinj
  obtain ⟨d, hd⟩ := hMsurj (fun b => coeffAt b x)
  have hMd : ∀ b, ∑ i, d i * xi ζ ε sig b ^ (i : ℕ) = coeffAt b x := fun b => by
    rw [← hM, hd]
  have hfixd : ∀ σ i, act σ (d i) = d i := by
    intro σ
    have h' : M.mulVecLin (fun i => act σ (d i)) = M.mulVecLin d := by
      funext b
      rw [hM, hM, hMd]
      calc ∑ i, act σ (d i) * xi ζ ε sig b ^ (i : ℕ)
          = ∑ i, act σ (d i) * act σ (xi ζ ε sig (κ σ * b)) ^ (i : ℕ) := by
            rw [act_xi act ε κ sig hκ σ b]
        _ = act σ (∑ i, d i * xi ζ ε sig (κ σ * b) ^ (i : ℕ)) := by
            rw [map_sum]
            exact Finset.sum_congr rfl (fun i _ => by rw [map_mul, map_pow])
        _ = act σ (coeffAt (κ σ * b) x) := by rw [hMd]
        _ = coeffAt b (rhoA act κ σ x) := (coeffAt_rhoA act κ σ b x).symm
        _ = coeffAt b x := by rw [hx σ]
    exact fun i => congrFun (hMinj h') i
  choose e he using fun i => hfix (d i) (fun σ => hfixd σ i)
  refine ⟨∑ i, e i • basisE E hζ i, eq_of_coeffAt (fun b => ?_)⟩
  rw [coeffAt_artinPsi, epsE_sigE_eq_sum hζ ε sig, (basisE E hζ).repr_sum_self, ← hMd]
  exact Finset.sum_congr rfl (fun i _ => by rw [he i])

/-- **`S6`: `E ⊗_ℚ F ≃ (Ω ⊗_E E[(ℤ/m)ˣ])^G`** (PROVED); `Φ` is its inverse. -/
def artinEquiv (hκ : ∀ σ z, act σ (ε z) = ε (sig (κ σ) z))
    (hsig : ∀ a, sig a ζ = ζ ^ ((a : ZMod m)).val)
    (hfix : ∀ c : Ω, (∀ σ, act σ c = c) → ∃ e, algebraMap E Ω e = c) :
    E ⊗[ℚ] F ≃ₗ[E] artinInv act κ :=
  LinearEquiv.ofBijective ((artinPsi E ε sig).codRestrict (artinInv act κ) (artinPsi_mem hκ))
    ⟨fun y y' h => artinPsi_injective hζ ε sig hsig (congrArg Subtype.val h),
      fun x => by
        obtain ⟨y, hy⟩ := artinPsi_surjective hζ act ε κ sig hκ hsig hfix x.2
        exact ⟨y, Subtype.ext hy⟩⟩

theorem artinEquiv_apply (hκ : ∀ σ z, act σ (ε z) = ε (sig (κ σ) z))
    (hsig : ∀ a, sig a ζ = ζ ^ ((a : ZMod m)).val)
    (hfix : ∀ c : Ω, (∀ σ, act σ c = c) → ∃ e, algebraMap E Ω e = c) (y : E ⊗[ℚ] F) :
    (artinEquiv hζ act ε κ sig hκ hsig hfix y : Ω ⊗[E] W E m) = artinPsi E ε sig y :=
  rfl

/-- **The intertwining of `S6`**: `Φ ∘ (id ⊗ [g]) = (id ⊗ sig g) ∘ Φ` on the invariants (PROVED; no inverse). -/
theorem artinEquiv_symm_mulG (hκ : ∀ σ z, act σ (ε z) = ε (sig (κ σ) z))
    (hsig : ∀ a, sig a ζ = ζ ^ ((a : ZMod m)).val)
    (hfix : ∀ c : Ω, (∀ σ, act σ c = c) → ∃ e, algebraMap E Ω e = c) (g : (ZMod m)ˣ)
    (x : artinInv act κ) :
    (artinEquiv hζ act ε κ sig hκ hsig hfix).symm
        ⟨LinearMap.lTensor Ω (mulG E m g) x, lTensor_mulG_mem act κ g x.2⟩ =
      LinearMap.lTensor E (sig g).toLinearMap ((artinEquiv hζ act ε κ sig hκ hsig hfix).symm x) := by
  apply (artinEquiv hζ act ε κ sig hκ hsig hfix).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [artinEquiv_apply, artinPsi_sig, ← artinEquiv_apply hζ act ε κ sig hκ hsig hfix,
    LinearEquiv.apply_symm_apply]

end Descent

section Zero

/-- `CyclotomicField 0 ℚ` (the splitting field of `cyclotomic 0 ℚ = 1`) is `ℚ`. -/
theorem cyclotomicField_zero_bot_eq_top : (⊥ : Subalgebra ℚ (CyclotomicField 0 ℚ)) = ⊤ := by
  have h := Polynomial.SplittingField.adjoin_rootSet (Polynomial.cyclotomic 0 ℚ)
  have h0 : (Polynomial.cyclotomic 0 ℚ).rootSet (CyclotomicField 0 ℚ) = ∅ := by
    simp [Polynomial.cyclotomic_zero]
  change Algebra.adjoin ℚ ((Polynomial.cyclotomic 0 ℚ).rootSet (CyclotomicField 0 ℚ)) = ⊤ at h
  rw [h0, Algebra.adjoin_empty] at h
  exact h

/-- The level-`0` field `CyclotomicField 0 ℚ` is a cyclotomic extension of level `1`. -/
theorem isCyclotomicExtension_one_zero : IsCyclotomicExtension {1} ℚ (CyclotomicField 0 ℚ) :=
  IsCyclotomicExtension.singleton_one_of_bot_eq_top cyclotomicField_zero_bot_eq_top

attribute [local instance] isCyclotomicExtension_one_zero

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra ℚ E] [Algebra ℚ Ω] [Algebra E Ω] [IsScalarTower ℚ E Ω]
  {G : Type*} [Group G] (act : G →* (Ω ≃ₐ[E] Ω)) (ε : CyclotomicField 0 ℚ →ₐ[ℚ] Ω)

theorem act_eps_zero (σ : G) (z : CyclotomicField 0 ℚ) : act σ (ε z) = ε z := by
  have hz : z ∈ (⊥ : Subalgebra ℚ (CyclotomicField 0 ℚ)) := by
    rw [cyclotomicField_zero_bot_eq_top]
    exact Algebra.mem_top
  obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hz
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ E Ω, AlgEquiv.commutes]

/-- **The level-`0` branch** (level `0` read as level `1`):
`E ⊗_ℚ CyclotomicField 0 ℚ ≃ (Ω ⊗_E E[(ℤ/1)ˣ])^G` (PROVED). -/
def artinEquivZero (hfix : ∀ c : Ω, (∀ σ, act σ c = c) → ∃ e, algebraMap E Ω e = c) :
    E ⊗[ℚ] CyclotomicField 0 ℚ ≃ₗ[E] artinInv act (1 : G →* (ZMod 1)ˣ) :=
  artinEquiv IsPrimitiveRoot.one act ε 1 1
    (fun σ z => by rw [act_eps_zero, MonoidHom.one_apply, AlgEquiv.one_apply])
    (fun a => by simp) hfix

end Zero

end ZInQ.Contrib.PAdicHodge.ArtinDdR

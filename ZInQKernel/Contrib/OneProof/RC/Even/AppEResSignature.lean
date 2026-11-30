import ZInQKernel.Contrib.OneProof.RC.Even.AppEResUnitNorm
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# E7, the unit-signature lemma: units of `K_n` with every sign pattern at the real places

The real places of the totally real field `K_n = ℚ(ζ_{2^{n+2}})⁺` are the embeddings `ρ ∘ τ`,
`τ ∈ Gal(K_n/ℚ)`, where `ρ : K_n →+* ℝ` is the world's complex embedding (real on `K_n`). For a
nonzero `a ∈ K_n` its **sign vector** is `τ ↦ [ρ(τ a) < 0] ∈ 𝔽₂` (`signVec`). It is additive in
`a` and translates under `Gal(K_n/ℚ)` (`signVec_mul`, `signVec_galois`).

* **Odd augmentation** (`sum_signVec_eq_one`): if `N_{K_n/ℚ}(a) = -1`, then
  `∏_τ ρ(τ a) = -1`, so an odd number of signs is negative. The unit `u = 1 + ζ + ζ⁻¹` has norm
  `-1` for `n ≥ 1` (`norm_uE7`), and `-1` has norm `-1` for `n = 0`.
* **Group ring** (`exists_eq_sum_translates`): in `𝔽₂[P]` for a finite commutative group `P` of
  order `2^k`, `y^{2^k} = ε(y)` (Frobenius), so an element of augmentation one is a unit, and its
  translates span `𝔽₂[P]`.
* Hence (`exists_unit_signVec`) **every sign pattern is the sign vector of a unit of `𝓞 K_n`**, a
  product of conjugates of `u` (the manuscript's unit-signature step, tex 7448–7462), and, read
  through `G_S ⧸ H_n ≃ Gal(K_n/ℚ)` with the `Quotient.out` representatives,
  `exists_unit_sign_quot`: for every `ε : G_S ⧸ H_n → 𝔽₂` there is a unit `a` with
  `ι(q.out⁻¹ a) < 0 ↔ ε q = 1` for all `q`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField

/-! ### Group rings of finite commutative 2-groups over `𝔽₂` -/

section GroupRing

/-- `(∑ g)² = ∑ g²` in a commutative ring with `2 = 0`. -/
theorem sum_sq_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {ι : Type*} (s : Finset ι)
    (g : ι → R) : (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, add_sq, h2, zero_mul, zero_mul, add_zero]

/-- `(∑ g)^{2^k} = ∑ g^{2^k}` in a commutative ring with `2 = 0`. -/
theorem sum_pow_two_pow {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {ι : Type*} (s : Finset ι)
    (g : ι → R) (k : ℕ) : (∑ i ∈ s, g i) ^ 2 ^ k = ∑ i ∈ s, g i ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sum_sq_char_two h2]
    simp_rw [← pow_mul]

theorem zmod_two_pow_two_pow (c : ZMod 2) (k : ℕ) : c ^ 2 ^ k = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

variable {P : Type*} [CommGroup P] [Fintype P]

/-- A function `P → 𝔽₂` as an element of the group ring `𝔽₂[P]`. -/
def toGR (f : P → ZMod 2) : MonoidAlgebra (ZMod 2) P := ∑ τ, MonoidAlgebra.single τ (f τ)

omit [CommGroup P] in
theorem coeff_toGR (f : P → ZMod 2) (g : P) : (toGR f).coeff g = f g := by
  classical
  rw [toGR, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

omit [CommGroup P] in
theorem eq_toGR (x : MonoidAlgebra (ZMod 2) P) : x = toGR fun g => x.coeff g :=
  MonoidAlgebra.ext (Finsupp.ext fun g => by rw [coeff_toGR])

omit [Fintype P] in
theorem two_eq_zero_GR : (2 : MonoidAlgebra (ZMod 2) P) = 0 := by
  apply MonoidAlgebra.ext
  rw [MonoidAlgebra.coeff_ofNat, MonoidAlgebra.coeff_zero]
  exact Finsupp.single_zero 1

/-- **Frobenius in `𝔽₂[P]`**, `|P| = 2^k`: `y^{2^k} = ε(y) · 1`. -/
theorem toGR_pow_two_pow {k : ℕ} (hP : Fintype.card P = 2 ^ k) (f : P → ZMod 2) :
    toGR f ^ 2 ^ k = MonoidAlgebra.single 1 (∑ τ, f τ) := by
  classical
  rw [toGR, sum_pow_two_pow two_eq_zero_GR]
  simp_rw [MonoidAlgebra.single_pow, ← hP, pow_card_eq_one, hP, zmod_two_pow_two_pow]
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases h : (1 : P) = g <;> simp [MonoidAlgebra.coeff_single, h]

/-- **Translates of an augmentation-one element span `𝔽₂[P]`.** If `v : P → 𝔽₂` has
`∑ v = 1`, every `t : P → 𝔽₂` is `∑_σ y_σ · v(σ⁻¹ ·)` for some `y`. -/
theorem exists_eq_sum_translates {k : ℕ} (hP : Fintype.card P = 2 ^ k) (v : P → ZMod 2)
    (hv : ∑ τ, v τ = 1) (t : P → ZMod 2) :
    ∃ y : P → ZMod 2, ∀ τ, t τ = ∑ σ, y σ * v (σ⁻¹ * τ) := by
  classical
  have hVunit : toGR v ^ 2 ^ k = 1 := by
    rw [toGR_pow_two_pow hP, hv, MonoidAlgebra.one_def]
  set Y : MonoidAlgebra (ZMod 2) P := toGR t * toGR v ^ (2 ^ k - 1) with hY
  have hYV : Y * toGR v = toGR t := by
    rw [hY, mul_assoc, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hVunit, mul_one]
  have hT : toGR t = ∑ σ, MonoidAlgebra.single σ (Y.coeff σ) * toGR v := by
    rw [← hYV]
    conv_lhs => rw [eq_toGR Y]
    rw [toGR, Finset.sum_mul]
  refine ⟨fun σ => Y.coeff σ, fun τ => ?_⟩
  rw [← coeff_toGR t τ, hT, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MonoidAlgebra.coeff_single_mul_apply, coeff_toGR]

end GroupRing

/-! ### Signs of products of nonzero reals -/

theorem sum_sign_eq_of_prod {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, r i ≠ 0) :
    (∑ i ∈ s, (if r i < 0 then (1 : ZMod 2) else 0)) = if ∏ i ∈ s, r i < 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, ite_eq_right (by norm_num)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hr i (Finset.mem_insert_of_mem hi))]
    have hra := hr a (Finset.mem_insert_self a s)
    have hps : ∏ i ∈ s, r i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => hr i (Finset.mem_insert_of_mem hi)
    rcases lt_or_gt_of_ne hra with h1 | h1 <;> rcases lt_or_gt_of_ne hps with h3 | h3
    · rw [ite_eq_left h1, ite_eq_left h3, ite_eq_right (not_lt.2 (mul_pos_of_neg_of_neg h1 h3).le)]
      decide
    · rw [ite_eq_left h1, ite_eq_right (not_lt.2 h3.le), ite_eq_left (mul_neg_of_neg_of_pos h1 h3)]
      decide
    · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_left h3, ite_eq_left (mul_neg_of_pos_of_neg h1 h3)]
      decide
    · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 h3.le), ite_eq_right (not_lt.2 (mul_pos h1 h3).le)]
      decide

/-! ### The real embedding of `K_n` and sign vectors -/

section Signs

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- **The real embedding `ρ : K_n →+* ℝ`**, `ι x = ρ x` (`ι` is real on `K_n`). -/
def rhoE7 : KE7 h2 n →+* ℝ where
  toFun x := (iotaE7 S x).re
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    have hx := Complex.conj_eq_iff_im.1 (iotaE7_real h2 x.2)
    have hy := Complex.conj_eq_iff_im.1 (iotaE7_real h2 y.2)
    simp [Complex.mul_re, hx, hy]

theorem ofReal_rhoE7 (x : KE7 h2 n) : ((rhoE7 h2 n x : ℝ) : ℂ) = iotaE7 S x :=
  Complex.conj_eq_iff_re.1 (iotaE7_real h2 x.2)

theorem rhoE7_injective : Function.Injective (rhoE7 h2 n) := (rhoE7 h2 n).injective

attribute [local instance] normal_KE7 finiteDimensional_KE7 isGalois_KE7

/-- **The sign vector** of `a ∈ K_n`: `τ ↦ [ρ(τ a) < 0]`. -/
def signVec (a : KE7 h2 n) (τ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) : ZMod 2 :=
  if rhoE7 h2 n (τ a) < 0 then 1 else 0

theorem signVec_mul {a b : KE7 h2 n} (ha : a ≠ 0) (hb : b ≠ 0) (τ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) :
    signVec h2 n (a * b) τ = signVec h2 n a τ + signVec h2 n b τ := by
  have h := sum_sign_eq_of_prod {0, 1} ![rhoE7 h2 n (τ a), rhoE7 h2 n (τ b)] (by
    intro i hi
    fin_cases i
    · exact (map_ne_zero _).2 ((map_ne_zero _).2 ha)
    · exact (map_ne_zero _).2 ((map_ne_zero _).2 hb))
  simp only [Finset.sum_insert (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide),
    Finset.prod_insert (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide),
    Finset.sum_singleton, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [signVec, signVec, signVec, map_mul, map_mul]
  exact h.symm

theorem signVec_galois (a : KE7 h2 n) (σ τ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) :
    signVec h2 n (σ a) τ = signVec h2 n a (τ * σ) := rfl

theorem signVec_one (τ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) : signVec h2 n 1 τ = 0 := by
  simp [signVec]

theorem signVec_prod {ι : Type*} (s : Finset ι) (f : ι → KE7 h2 n) (hf : ∀ i ∈ s, f i ≠ 0)
    (τ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) :
    signVec h2 n (∏ i ∈ s, f i) τ = ∑ i ∈ s, signVec h2 n (f i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signVec_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      signVec_mul h2 n (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **Odd augmentation**: if `N_{K_n/ℚ}(a) = -1`, the number of negative real conjugates of `a` is
odd. -/
theorem sum_signVec_eq_one {a : KE7 h2 n} (ha : Algebra.norm ℚ a = -1) :
    ∑ τ, signVec h2 n a τ = 1 := by
  have hprod := Algebra.norm_eq_prod_automorphisms ℚ a
  rw [ha] at hprod
  have hr := congrArg (rhoE7 h2 n) hprod
  rw [map_prod, map_neg, map_one] at hr
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at ha
    norm_num at ha
  have h := sum_sign_eq_of_prod Finset.univ (fun τ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n => rhoE7 h2 n (τ a))
    (fun τ _ => (map_ne_zero _).2 ((map_ne_zero _).2 ha0))
  rw [← hr, ite_eq_left (by norm_num)] at h
  exact h

/-- A unit of `𝓞 K_n` of norm `-1`: `-1` for `n = 0`, `u = 1 + ζ + ζ⁻¹` for `n ≥ 1`. -/
theorem exists_unit_norm_neg_one :
    ∃ a : (𝓞 (KE7 h2 n))ˣ, Algebra.norm ℚ ((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) = -1 := by
  have := numberField_KE7 h2 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨-1, ?_⟩
    have h1 : Module.finrank ℚ (KE7 h2 0) = 1 := by rw [finrank_KE7, pow_zero]
    have hc : (((-1 : (𝓞 (KE7 h2 0))ˣ) : 𝓞 (KE7 h2 0)) : KE7 h2 0) =
        algebraMap ℚ (KE7 h2 0) (-1) := by simp
    rw [hc, Algebra.norm_algebraMap, h1, pow_one]
  · exact ⟨(isUnit_uO h2 n).unit, norm_uE7 h2 hn⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **Every sign pattern at the real places is realized by a unit of `𝓞 K_n`.** -/
theorem exists_unit_signVec (t : (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) → ZMod 2) :
    ∃ a : (𝓞 (KE7 h2 n))ˣ, ∀ τ, signVec h2 n ((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) τ = t τ := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_unit_norm_neg_one h2 n
  let _ : CommGroup (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) :=
    { (inferInstance : Group (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n)) with mul_comm := galKE7_comm h2 n }
  have hcard : Fintype.card (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, card_galKE7]
  set v := signVec h2 n ((u₀ : 𝓞 (KE7 h2 n)) : KE7 h2 n) with hv
  obtain ⟨y, hy⟩ := exists_eq_sum_translates hcard v (sum_signVec_eq_one h2 n hu₀) t
  -- the unit: `∏_σ (σ⁻¹ u₀)^{y σ}`
  have hgal : ∀ σ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n, ∃ b : (𝓞 (KE7 h2 n))ˣ,
      ((b : 𝓞 (KE7 h2 n)) : KE7 h2 n) = σ⁻¹ ((u₀ : 𝓞 (KE7 h2 n)) : KE7 h2 n) := by
    intro σ
    have hint : IsIntegral ℤ (σ⁻¹ ((u₀ : 𝓞 (KE7 h2 n)) : KE7 h2 n)) :=
      (isIntegral_algHom_iff ((σ⁻¹ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n).toAlgHom.restrictScalars ℤ)
        (σ⁻¹ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n).injective).2 (u₀ : 𝓞 (KE7 h2 n)).2
    have hint' : IsIntegral ℤ (σ⁻¹ (((u₀⁻¹ : (𝓞 (KE7 h2 n))ˣ) : 𝓞 (KE7 h2 n)) : KE7 h2 n)) :=
      (isIntegral_algHom_iff ((σ⁻¹ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n).toAlgHom.restrictScalars ℤ)
        (σ⁻¹ : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n).injective).2
        ((u₀⁻¹ : (𝓞 (KE7 h2 n))ˣ) : 𝓞 (KE7 h2 n)).2
    refine ⟨⟨⟨_, hint⟩, ⟨_, hint'⟩, ?_, ?_⟩, rfl⟩
    · apply RingOfIntegers.ext
      change σ⁻¹ ((u₀ : 𝓞 (KE7 h2 n)) : KE7 h2 n) *
        σ⁻¹ (((u₀⁻¹ : (𝓞 (KE7 h2 n))ˣ) : 𝓞 (KE7 h2 n)) : KE7 h2 n) = 1
      rw [← map_mul, ← map_mul (algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n)), ← Units.val_mul,
        mul_inv_cancel, Units.val_one, map_one, map_one]
    · apply RingOfIntegers.ext
      change σ⁻¹ (((u₀⁻¹ : (𝓞 (KE7 h2 n))ˣ) : 𝓞 (KE7 h2 n)) : KE7 h2 n) *
        σ⁻¹ ((u₀ : 𝓞 (KE7 h2 n)) : KE7 h2 n) = 1
      rw [← map_mul, ← map_mul (algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n)), ← Units.val_mul,
        inv_mul_cancel, Units.val_one, map_one, map_one]
  choose b hb using hgal
  refine ⟨∏ σ, (if y σ = 1 then b σ else 1), fun τ => ?_⟩
  have hne : ∀ σ ∈ (Finset.univ : Finset (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n)),
      (((if y σ = 1 then b σ else 1 : (𝓞 (KE7 h2 n))ˣ) : 𝓞 (KE7 h2 n)) : KE7 h2 n) ≠ 0 := by
    intro σ _
    have hu := (Units.map (algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n)).toMonoidHom
      (if y σ = 1 then b σ else 1 : (𝓞 (KE7 h2 n))ˣ)).ne_zero
    exact hu
  have hcoe : ((((∏ σ, (if y σ = 1 then b σ else 1)) : (𝓞 (KE7 h2 n))ˣ) : 𝓞 (KE7 h2 n)) :
      KE7 h2 n) = ∏ σ, (((if y σ = 1 then b σ else 1 : (𝓞 (KE7 h2 n))ˣ) : 𝓞 (KE7 h2 n)) :
        KE7 h2 n) := by
    rw [Units.coe_prod]
    exact map_prod (algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n)) _ _
  rw [hcoe, signVec_prod h2 n _ _ hne, hy τ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hyσ : y σ = 0 ∨ y σ = 1 := by
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact h01 (y σ)
  rcases hyσ with h0 | h1
  · rw [h0, ite_eq_right (by decide), zero_mul]
    simp [signVec_one]
  · rw [h1, ite_eq_left rfl, one_mul, hb σ, signVec_galois, hv, galKE7_comm h2 n τ σ⁻¹]

/-- **The unit-signature lemma at the cosets** `q ∈ G_S ⧸ H_n`, with `Quotient.out`
representatives: for every `ε : G_S ⧸ H_n → 𝔽₂` there is a unit `a` of `𝓞 K_n` with
`ι(q.out⁻¹ a) < 0` exactly when `ε q = 1`. -/
theorem exists_unit_sign_quot (ε : GS S ⧸ HE7 h2 n → ZMod 2) :
    ∃ a : (𝓞 (KE7 h2 n))ˣ, ∀ q : GS S ⧸ HE7 h2 n,
      (if (iotaE7 S (q.out⁻¹ (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S))).re < 0 then
        (1 : ZMod 2) else 0) = ε q := by
  have := HE7_normal h2 n
  obtain ⟨a, ha⟩ := exists_unit_signVec h2 n fun τ => ε ((quotEquivGal h2 n).symm τ⁻¹)
  refine ⟨a, fun q => ?_⟩
  have h := ha (galResE7 h2 n q.out⁻¹)
  have hres : (quotEquivGal h2 n).symm ((galResE7 h2 n q.out⁻¹)⁻¹) = q := by
    rw [map_inv (galResE7 h2 n), inv_inv, ← quotEquivGal_mk, MulEquiv.symm_apply_apply,
      QuotientGroup.out_eq']
  rw [hres] at h
  have heq : rhoE7 h2 n (galResE7 h2 n q.out⁻¹ ((a : 𝓞 (KE7 h2 n)) : KE7 h2 n)) =
      (iotaE7 S (q.out⁻¹ (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S))).re := by
    change (iotaE7 S ((galResE7 h2 n q.out⁻¹ ((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KE7 h2 n) :
      KS S)).re = _
    rw [coe_galResE7_apply]
  rw [← h, signVec, heq]

end Signs

end ZInQ.Manuscript.RC.Even.E7

module

public import Mathlib

/-!
# The quaternion algebra of discriminant 6: printed steps made formal

This file imports only Mathlib.  It works in the quaternion algebra `(2, -3)` over a field `K` of
characteristic zero, written `ℍ[K, 2, -3]` (`i² = 2`, `j² = -3`, `ij = -ji`, `k = ij`, `k² = 6`).
For a commutative ring `A` with an algebra map `A → K` it considers the `A`-lattice

  `O_A = A·1 + A·i + A·(1 + j)/2 + A·(i + ij)/2`

(`ordSub K A`; it is an `A`-subalgebra, `ord K A`), the element `μ = 2j + ij` (`mu K`, with
`μ² = -6`, `μ⁻¹ = -μ/6`), and the reduced trace `trd x = x + x̄ = 2 re x`.
For `A = ℤ, K = ℚ`, `O_ℤ = ℤ⟨1, i, (1 + j)/2, (i + ij)/2⟩` is the maximal order of discriminant
`6` to which the cited steps are applied, and `μ` is its principal polarization; for
`A = ℤ_[ℓ], K = ℚ_[ℓ]`, `O_{ℤ_ℓ} = O ⊗ ℤ_ℓ` inside `B ⊗ ℚ_ℓ = ℍ[ℚ_[ℓ], 2, -3]`.

The theorems are stated for a general pair `(A, K)` and then specialized.  Sources:

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, author edition v1.0.7u,
  §43.6 (Definition 43.6.4 p. 804: a principal polarization is `μ ∈ O` with `μ² + D = 0`):
  * Lemma 43.6.7, p. 804, and its use of "Exercise 23.1" (Exercise 23.4 in the published
    version): `voight_43_6_7_global`, `voight_43_6_7_dual`, `voight_43_6_7_local`.
  * Proposition 43.6.28, p. 808, and its use of "Exercise 7.3" (Exercise 7.6 in the published
    version): `voight_43_6_28_free`, `voight_43_6_28_exists`.
* J.-F. Boutot, H. Carayol, *Uniformisation p-adique des courbes de Shimura : les théorèmes de
  Čerednik et de Drinfeld*, Astérisque 196–197 (1991), Ch. III, Sous-lemme (1.7), p. 130, and
  its two "il est bien connu" trace dualities: `bc_1_7_selfdual_of_not_dvd`,
  `bc_1_7_matrix_selfdual`, `bc_1_7_duality`, `bc_1_7_sous_lemme_of_not_dvd`,
  `bc_1_7_sous_lemme_of_dvd`.
* G. Fowler, *André–Oort for sums of powers in Cⁿ*, arXiv:2405.06456v2, proof of
  Proposition 2.7, p. 9 ("the classical bound φ(f) ≥ √(f/2)"): `le_two_mul_totient_sq`,
  `sqrt_half_le_totient`.

Dual lattices are Mathlib's `LinearMap.BilinForm.dualSubmodule`.
-/

@[expose] public section

open scoped Quaternion
open QuaternionAlgebra

namespace QuaternionDisc6Steps

/-! ## The algebra, the elements `μ`, `μ⁻¹`, and the reduced trace -/

section Basic

variable (K : Type*) [Field K]

/-- `μ = 2j + ij`, i.e. coordinates `(0, 0, 2, 1)` in the basis `1, i, j, k = ij`. -/
def mu : ℍ[K, 2, -3] := ⟨0, 0, 2, 1⟩

/-- `μ⁻¹ = -μ/6`, coordinates `(0, 0, -1/3, -1/6)` (see `mu_mul_muInv`, `muInv_mul_mu`). -/
def muInv : ℍ[K, 2, -3] := ⟨0, 0, -1 / 3, -1 / 6⟩

/-- First basis vector of the order: `1`. -/
def e₀ : ℍ[K, 2, -3] := 1

/-- Second basis vector of the order: `i`. -/
def e₁ : ℍ[K, 2, -3] := ⟨0, 1, 0, 0⟩

/-- Third basis vector of the order: `(1 + j)/2`. -/
def e₂ : ℍ[K, 2, -3] := ⟨1 / 2, 0, 1 / 2, 0⟩

/-- Fourth basis vector of the order: `(i + ij)/2`. -/
def e₃ : ℍ[K, 2, -3] := ⟨0, 1 / 2, 0, 1 / 2⟩

/-- The reduced trace `trd x = 2 re x` (see `algebraMap_trd`: it is `x + x̄`). -/
def trd (x : ℍ[K, 2, -3]) : K := 2 * x.re

/-- `trd x` is the reduced trace: `trd x = x + x̄` inside the algebra. -/
theorem algebraMap_trd (x : ℍ[K, 2, -3]) :
    algebraMap K ℍ[K, 2, -3] (trd K x) = x + star x := by
  rw [self_add_star]
  ext <;> simp [trd]

/-- The reduced-trace form `(x, y) ↦ trd (x * y)`. -/
def trdForm : LinearMap.BilinForm K ℍ[K, 2, -3] :=
  LinearMap.mk₂ K (fun x y => trd K (x * y))
    (fun x x' y => by simp only [trd, add_mul, re_add]; ring)
    (fun c x y => by simp only [trd, smul_mul_assoc, re_smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [trd, mul_add, re_add])
    (fun c x y => by simp only [trd, mul_smul_comm, re_smul, smul_eq_mul]; ring)

theorem trdForm_apply (x y : ℍ[K, 2, -3]) : trdForm K x y = trd K (x * y) := rfl

theorem trd_mul_comm (x y : ℍ[K, 2, -3]) : trd K (x * y) = trd K (y * x) := by
  simp only [trd, re_mul]
  ring

/-- `μ² + 6 = 0`: `μ` is a principal polarization in the sense of Voight, Definition 43.6.4. -/
theorem mu_mul_mu_add_six : mu K * mu K + 6 = 0 := by
  ext <;> norm_num [mu]

theorem mu_mul_mu : mu K * mu K = -6 := eq_neg_of_add_eq_zero_left (mu_mul_mu_add_six K)

/-- `trd μ = 0`. -/
theorem trd_mu : trd K (mu K) = 0 := by simp [trd, mu]

variable [CharZero K]

theorem mu_mul_muInv : mu K * muInv K = 1 := by
  ext <;> simp [mu, muInv] <;> norm_num

theorem muInv_mul_mu : muInv K * mu K = 1 := by
  ext <;> simp [mu, muInv] <;> norm_num

end Basic

/-! ## The order `O_A` -/

section Order

variable (K : Type*) [Field K] (A : Type*) [CommRing A] [Algebra A K]

/-- The `A`-lattice `O_A = A·1 + A·i + A·(1 + j)/2 + A·(i + ij)/2` in `ℍ[K, 2, -3]`. -/
def ordSub : Submodule A ℍ[K, 2, -3] := Submodule.span A {e₀ K, e₁ K, e₂ K, e₃ K}

variable {K A}

theorem re_smul' (a : A) (x : ℍ[K, 2, -3]) : (a • x).re = algebraMap A K a * x.re := by
  rw [re_smul, Algebra.smul_def]

theorem imI_smul' (a : A) (x : ℍ[K, 2, -3]) : (a • x).imI = algebraMap A K a * x.imI := by
  rw [imI_smul, Algebra.smul_def]

theorem imJ_smul' (a : A) (x : ℍ[K, 2, -3]) : (a • x).imJ = algebraMap A K a * x.imJ := by
  rw [imJ_smul, Algebra.smul_def]

theorem imK_smul' (a : A) (x : ℍ[K, 2, -3]) : (a • x).imK = algebraMap A K a * x.imK := by
  rw [imK_smul, Algebra.smul_def]

theorem mem_one_iff (x : K) : x ∈ (1 : Submodule A K) ↔ x ∈ (algebraMap A K).range :=
  Submodule.mem_one.trans RingHom.mem_range.symm

variable [CharZero K]

variable (A) in
/-- Membership in `O_A` in coordinates: `z ∈ O_A` iff `z₀ - z₂`, `z₁ - z₃`, `2 z₂`, `2 z₃` lie in
the image of `A` (where `z = z₀ + z₁ i + z₂ j + z₃ ij`). -/
theorem mem_ordSub_iff (z : ℍ[K, 2, -3]) :
    z ∈ ordSub K A ↔ z.re - z.imJ ∈ (algebraMap A K).range ∧
      z.imI - z.imK ∈ (algebraMap A K).range ∧ 2 * z.imJ ∈ (algebraMap A K).range ∧
      2 * z.imK ∈ (algebraMap A K).range := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [e₀, e₁, e₂, e₃]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [re_add, imI_add, imJ_add, imK_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert add_mem hx.1 hy.1 using 1; ring
      · convert add_mem hx.2.1 hy.2.1 using 1; ring
      · convert add_mem hx.2.2.1 hy.2.2.1 using 1; ring
      · convert add_mem hx.2.2.2 hy.2.2.2 using 1; ring
    | smul a x _ hx =>
      simp only [re_smul', imI_smul', imJ_smul', imK_smul']
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert mul_mem (RingHom.mem_range_self _ a) hx.1 using 1; ring
      · convert mul_mem (RingHom.mem_range_self _ a) hx.2.1 using 1; ring
      · convert mul_mem (RingHom.mem_range_self _ a) hx.2.2.1 using 1; ring
      · convert mul_mem (RingHom.mem_range_self _ a) hx.2.2.2 using 1; ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    have hz : z = a • e₀ K + b • e₁ K + c • e₂ K + d • e₃ K := by
      ext <;> simp only [re_add, imI_add, imJ_add, imK_add, re_smul', imI_smul', imJ_smul',
        imK_smul', ha, hb, hc, hd, e₀, e₁, e₂, e₃, re_one, imI_one, imJ_one, imK_one] <;> ring
    rw [hz]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

omit [CharZero K] in
variable (K A) in
theorem one_mem_ordSub : (1 : ℍ[K, 2, -3]) ∈ ordSub K A :=
  Submodule.subset_span (by simp [e₀])

variable (K A) in
theorem ordSub_mul_le : ordSub K A * ordSub K A ≤ ordSub K A := by
  rw [ordSub, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨s, hs, t, ht, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rw [SetLike.mem_coe, ← ordSub, mem_ordSub_iff]
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
    simp [e₀, e₁, e₂, e₃, -RingHom.mem_range] <;> norm_num [-RingHom.mem_range]

theorem mul_mem_ordSub {x y : ℍ[K, 2, -3]} (hx : x ∈ ordSub K A) (hy : y ∈ ordSub K A) :
    x * y ∈ ordSub K A :=
  ordSub_mul_le K A (Submodule.mul_mem_mul hx hy)

variable (K A) in
/-- `O_A` as an `A`-subalgebra (an `A`-order when `A → K` is the inclusion of a Dedekind domain
in its fraction field). -/
def ord : Subalgebra A ℍ[K, 2, -3] :=
  (ordSub K A).toSubalgebra (one_mem_ordSub K A) fun _ _ => mul_mem_ordSub

theorem mem_ord_iff (x : ℍ[K, 2, -3]) : x ∈ ord K A ↔ x ∈ ordSub K A := Iff.rfl

/-- `O_A` is stable under the canonical involution `x ↦ x̄` (as Boutot–Carayol impose in 0.5). -/
theorem star_mem_ordSub {x : ℍ[K, 2, -3]} (hx : x ∈ ordSub K A) : star x ∈ ordSub K A := by
  rw [mem_ordSub_iff] at hx ⊢
  obtain ⟨h0, h1, h2, h3⟩ := hx
  simp only [re_star, imI_star, imJ_star, imK_star, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert add_mem h0 h2 using 1; ring
  · convert neg_mem h1 using 1; ring
  · convert neg_mem h2 using 1; ring
  · convert neg_mem h3 using 1; ring

variable (K A) in
theorem mu_mem_ordSub : mu K ∈ ordSub K A := by
  rw [mem_ordSub_iff]
  norm_num [mu, -RingHom.mem_range]

/-- Conjugation by `μ` preserves `O_A`. -/
theorem mu_conj_mem_ordSub {x : ℍ[K, 2, -3]} (hx : x ∈ ordSub K A) :
    mu K * x * muInv K ∈ ordSub K A := by
  rw [mem_ordSub_iff] at hx ⊢
  obtain ⟨h0, h1, h2, h3⟩ := hx
  simp only [mu, muInv, re_mul, imI_mul, imJ_mul, imK_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert add_mem (sub_mem h0 h2) (add_mem h3 h3) using 1; ring
  · convert sub_mem (sub_mem h3 h1) h2 using 1; ring
  · convert sub_mem (add_mem h2 (add_mem h2 h2)) (add_mem (add_mem h3 h3) (add_mem h3 h3))
      using 1; ring
  · convert sub_mem (add_mem h2 h2) (add_mem h3 (add_mem h3 h3)) using 1; ring

theorem mu_conj_conj (x : ℍ[K, 2, -3]) : mu K * (mu K * x * muInv K) * muInv K = x := by
  ext <;> simp [mu, muInv] <;> ring

theorem mu_conj_mem_ordSub_iff (x : ℍ[K, 2, -3]) :
    mu K * x * muInv K ∈ ordSub K A ↔ x ∈ ordSub K A :=
  ⟨fun h => mu_conj_conj x ▸ mu_conj_mem_ordSub h, mu_conj_mem_ordSub⟩

end Order

/-! ## The trace of `μ O_A` (Voight, Lemma 43.6.7, generic form) -/

section TraceMu

variable {K : Type*} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]

omit [CharZero K] in
theorem trd_smul (c : K) (w : ℍ[K, 2, -3]) : trd K (c • w) = c * trd K w := by
  simp only [trd, re_smul, smul_eq_mul]
  ring

/-- `trd (μ y) ∈ 6·A` for every `y ∈ O_A`, i.e. `trd (μ O_A) ⊆ 6 A`. -/
theorem trd_mu_mul_mem {y : ℍ[K, 2, -3]} (hy : y ∈ ordSub K A) :
    ∃ a : A, trd K (mu K * y) = 6 * algebraMap A K a := by
  rw [mem_ordSub_iff] at hy
  obtain ⟨-, -, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hy
  refine ⟨d - c, ?_⟩
  rw [map_sub, hc, hd]
  simp only [trd, mu, re_mul]
  ring

end TraceMu

/-! ## The trace dual of `O_A` -/

section Dual

variable {K : Type*} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]

/-- `x` lies in the trace dual of `O_A` iff `μ x ∈ O_A`. -/
theorem mem_dual_iff (x : ℍ[K, 2, -3]) :
    x ∈ (trdForm K).dualSubmodule (ordSub K A) ↔ mu K * x ∈ ordSub K A := by
  rw [LinearMap.BilinForm.mem_dualSubmodule, mem_ordSub_iff]
  constructor
  · intro h
    have hb : ∀ b ∈ ({e₀ K, e₁ K, e₂ K, e₃ K} : Set ℍ[K, 2, -3]),
        trd K (x * b) ∈ (algebraMap A K).range := fun b hb =>
      (mem_one_iff _).1 (h b (Submodule.subset_span hb))
    obtain ⟨t0, ht0⟩ := hb (e₀ K) (by simp)
    obtain ⟨t1, ht1⟩ := hb (e₁ K) (by simp)
    obtain ⟨t2, ht2⟩ := hb (e₂ K) (by simp)
    obtain ⟨t3, ht3⟩ := hb (e₃ K) (by simp)
    simp only [trd, e₀, e₁, e₂, e₃, re_mul, re_one, imI_one, imJ_one, imK_one] at ht0 ht1 ht2 ht3
    refine ⟨⟨2 * t2 - 2 * t0 + t3, ?_⟩, ⟨t2 - t0 + t3, ?_⟩, ⟨2 * t0 - t1, ?_⟩, ⟨t0 - t1, ?_⟩⟩ <;>
      simp only [map_add, map_sub, map_mul, map_ofNat, ht0, ht1, ht2, ht3, mu, re_mul, imI_mul,
        imJ_mul, imK_mul] <;> ring
  · rintro ⟨⟨m0, hm0⟩, ⟨m1, hm1⟩, ⟨m2, hm2⟩, ⟨m3, hm3⟩⟩
    simp only [mu, re_mul, imI_mul, imJ_mul, imK_mul] at hm0 hm1 hm2 hm3
    have key : ordSub K A ≤ (1 : Submodule A K).comap ((trdForm K x).restrictScalars A) := by
      rw [ordSub, Submodule.span_le]
      intro b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, trdForm_apply,
        mem_one_iff]
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨m2 - m3, by
          simp only [map_sub, hm2, hm3, trd, e₀, re_mul, re_one, imI_one, imJ_one, imK_one]
          ring⟩
      · exact ⟨m2 - 2 * m3, by
          simp only [map_sub, map_mul, map_ofNat, hm2, hm3, trd, e₁, re_mul]
          ring⟩
      · exact ⟨m0 - m1 + m2 - m3, by
          simp only [map_sub, map_add, hm0, hm1, hm2, hm3, trd, e₂, re_mul]
          ring⟩
      · exact ⟨2 * m1 - m0, by
          simp only [map_sub, map_mul, map_ofNat, hm0, hm1, trd, e₃, re_mul]
          ring⟩
    exact fun y hy => key hy

/-- The trace dual of `O_A` is `{x | μ x ∈ O_A}`. -/
theorem dual_ordSub_eq_comap :
    (trdForm K).dualSubmodule (ordSub K A) = (ordSub K A).comap (LinearMap.mulLeft A (mu K)) := by
  ext x
  rw [mem_dual_iff, Submodule.mem_comap, LinearMap.mulLeft_apply]

/-- The trace dual of `O_A` is `μ⁻¹ O_A`. -/
theorem dual_ordSub_eq_map :
    (trdForm K).dualSubmodule (ordSub K A) = (ordSub K A).map (LinearMap.mulLeft A (muInv K)) := by
  ext x
  rw [mem_dual_iff, Submodule.mem_map]
  constructor
  · intro h
    exact ⟨mu K * x, h, by rw [LinearMap.mulLeft_apply, ← mul_assoc, muInv_mul_mu, one_mul]⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [LinearMap.mulLeft_apply, ← mul_assoc, mu_mul_muInv, one_mul]

/-- The trace dual of `μ⁻¹ O_A` is `O_A`. -/
theorem dual_map_ordSub :
    (trdForm K).dualSubmodule ((ordSub K A).map (LinearMap.mulLeft A (muInv K))) = ordSub K A := by
  ext x
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro h
    have h' : x * muInv K ∈ (trdForm K).dualSubmodule (ordSub K A) := by
      rw [LinearMap.BilinForm.mem_dualSubmodule]
      intro y hy
      have hy' := h (muInv K * y) ⟨y, hy, rfl⟩
      rw [trdForm_apply, ← mul_assoc] at hy'
      rwa [trdForm_apply]
    rw [mem_dual_iff, ← mul_assoc] at h'
    exact (mu_conj_mem_ordSub_iff x).1 h'
  · intro hx y hy
    obtain ⟨z, hz, rfl⟩ := hy
    have h' : x * muInv K ∈ (trdForm K).dualSubmodule (ordSub K A) := by
      rw [mem_dual_iff, ← mul_assoc]
      exact mu_conj_mem_ordSub hx
    have := (LinearMap.BilinForm.mem_dualSubmodule _).1 h' z hz
    rw [trdForm_apply] at this ⊢
    rwa [LinearMap.mulLeft_apply, ← mul_assoc]

/-- If `6` is a unit of `A`, then `O_A` is its own trace dual. -/
theorem dual_ordSub_eq_self (h6 : IsUnit (6 : A)) :
    (trdForm K).dualSubmodule (ordSub K A) = ordSub K A := by
  ext x
  rw [mem_dual_iff]
  refine ⟨fun h => ?_, fun hx => mul_mem_ordSub (mu_mem_ordSub K A) hx⟩
  obtain ⟨v, hv⟩ := h6.exists_left_inv
  have hv' : algebraMap A K v * 6 = 1 := by
    rw [← map_ofNat (algebraMap A K) 6, ← map_mul, hv, map_one]
  have hx : x = (-v) • (mu K * (mu K * x)) := by
    ext <;> simp only [re_smul', imI_smul', imJ_smul', imK_smul', map_neg, mu, re_mul, imI_mul,
      imJ_mul, imK_mul]
    · linear_combination (-x.re) * hv'
    · linear_combination (-x.imI) * hv'
    · linear_combination (-x.imJ) * hv'
    · linear_combination (-x.imK) * hv'
  rw [hx]
  exact Submodule.smul_mem _ _ (mul_mem_ordSub (mu_mem_ordSub K A) h)

end Dual

/-! ## Boutot–Carayol's form `ψ₀` -/

section SousLemme

variable (K : Type*) [Field K]

/-- The positive involution `y ↦ y^* = t⁻¹ ȳ t` of Boutot–Carayol 0.5, with `t = μ`. -/
def invol (y : ℍ[K, 2, -3]) : ℍ[K, 2, -3] := muInv K * star y * mu K

/-- `ψ_c(x, y) = c · trd (t y^* x)` with `t = μ`. -/
def psiForm (c : K) : LinearMap.BilinForm K ℍ[K, 2, -3] :=
  LinearMap.mk₂ K (fun x y => c * trd K (mu K * invol K y * x))
    (fun x x' y => by simp only [mul_add, trd, re_add])
    (fun a x y => by simp only [mul_smul_comm, trd, re_smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [invol, star_add, mul_add, add_mul, trd, re_add])
    (fun a x y => by
      simp only [invol, QuaternionAlgebra.star_smul, mul_smul_comm, smul_mul_assoc, trd, re_smul,
        smul_eq_mul]
      ring)

theorem psiForm_apply (c : K) (x y : ℍ[K, 2, -3]) :
    psiForm K c x y = c * trd K (mu K * invol K y * x) := rfl

variable {K} [CharZero K]

theorem mu_mul_invol_mul (x y : ℍ[K, 2, -3]) : mu K * invol K y * x = star y * (mu K * x) := by
  simp only [invol, ← mul_assoc, mu_mul_muInv, one_mul]

variable {A : Type*} [CommRing A] [Algebra A K]

/-- `ψ_c` with `c = u/6`, `u ∈ A`, takes values in `A` on `O_A × O_A`. -/
theorem psiForm_mem_one (u : A) {x y : ℍ[K, 2, -3]} (hx : x ∈ ordSub K A)
    (hy : y ∈ ordSub K A) : psiForm K (algebraMap A K u / 6) x y ∈ (1 : Submodule A K) := by
  rw [psiForm_apply, mu_mul_invol_mul, trd_mul_comm, mul_assoc]
  obtain ⟨a, ha⟩ := trd_mu_mul_mem (mul_mem_ordSub hx (star_mem_ordSub hy))
  rw [ha, mem_one_iff]
  exact ⟨u * a, by rw [map_mul]; field_simp⟩

/-- `ψ_c` with `c = u/6`, `u ∈ Aˣ`, is a perfect autoduality of `O_A`. -/
theorem dual_psiForm (u : A) (hu : IsUnit u) :
    (psiForm K (algebraMap A K u / 6)).dualSubmodule (ordSub K A) = ordSub K A := by
  ext x
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  refine ⟨fun h => ?_, fun hx y hy => psiForm_mem_one u hx hy⟩
  have hw : (algebraMap A K u / 6) • (mu K * x) ∈ (trdForm K).dualSubmodule (ordSub K A) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    have hz' := h (star z) (star_mem_ordSub hz)
    rw [psiForm_apply, mu_mul_invol_mul, star_star, trd_mul_comm] at hz'
    rwa [trdForm_apply, smul_mul_assoc, trd_smul]
  rw [mem_dual_iff] at hw
  have hmu : mu K * ((algebraMap A K u / 6) • (mu K * x)) = -(u • x) := by
    ext <;> simp only [re_neg, imI_neg, imJ_neg, imK_neg, re_smul', imI_smul', imJ_smul',
      imK_smul', Algebra.algebraMap_self_apply, mu, re_mul, imI_mul, imJ_mul, imK_mul] <;> ring
  rw [hmu] at hw
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hx : x = v • (u • x) := by rw [smul_smul, hv, one_smul]
  rw [hx]
  exact Submodule.smul_mem _ _ (by simpa using neg_mem hw)

end SousLemme

/-! ## The trace form on `M₂` (the matrix form of the unramified "bien connu" fact) -/

section Matrix

variable (K : Type*) [Field K]

/-- The trace form `(X, Y) ↦ tr (X Y)` on `M₂(K)` (for `M₂` the reduced trace is the trace). -/
def matTrForm : LinearMap.BilinForm K (Matrix (Fin 2) (Fin 2) K) :=
  LinearMap.mk₂ K (fun X Y => (X * Y).trace)
    (fun X X' Y => by rw [Matrix.add_mul, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Y' => by rw [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])

variable (A : Type*) [CommRing A] [Algebra A K]

/-- `M₂(A)` inside `M₂(K)`: the matrices whose entries lie in the image of `A`. -/
def matSub : Submodule A (Matrix (Fin 2) (Fin 2) K) where
  carrier := {X | ∀ i j, X i j ∈ (1 : Submodule A K)}
  add_mem' hX hY i j := add_mem (hX i j) (hY i j)
  zero_mem' _ _ := zero_mem _
  smul_mem' a X hX i j := by
    rw [Matrix.smul_apply]
    exact Submodule.smul_mem _ a (hX i j)

/-- `M₂(A)` is its own dual for the trace form. -/
theorem dual_matSub : (matTrForm K).dualSubmodule (matSub K A) = matSub K A := by
  ext X
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro h i j
    have hY : Matrix.single j i (1 : K) ∈ matSub K A := by
      intro a b
      rw [Matrix.single_apply]
      split_ifs
      · exact (mem_one_iff _).2 ⟨1, map_one _⟩
      · exact zero_mem _
    simpa [matTrForm, Matrix.trace_mul_single] using h _ hY
  · intro hX Y hY
    change (X * Y).trace ∈ (1 : Submodule A K)
    rw [Matrix.trace]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Matrix.diag, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    exact (mem_one_iff _).2 (mul_mem ((mem_one_iff _).1 (hX i j)) ((mem_one_iff _).1 (hY j i)))

end Matrix

/-! ## `(2, -3)_ℚ` is a division algebra; free modules of rank one -/

section Division

theorem zmod3_aux : ∀ x y z : ZMod 3, x ^ 2 - 2 * y ^ 2 = 3 * z → x = 0 ∧ y = 0 := by
  decide

theorem three_dvd_of_sq_sub {a b c : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 3 * c) : 3 ∣ a ∧ 3 ∣ b := by
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  obtain ⟨ha, hb⟩ := zmod3_aux _ _ _ h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb⟩

theorem descent {a b c d : ℤ} (h : a ^ 2 - 2 * b ^ 2 + 3 * c ^ 2 - 6 * d ^ 2 = 0) :
    ∃ a' b' c' d' : ℤ, a = 3 * a' ∧ b = 3 * b' ∧ c = 3 * c' ∧ d = 3 * d' ∧
      a' ^ 2 - 2 * b' ^ 2 + 3 * c' ^ 2 - 6 * d' ^ 2 = 0 := by
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ :=
    three_dvd_of_sq_sub (a := a) (b := b) (c := -(c ^ 2 - 2 * d ^ 2)) (by linarith)
  obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ :=
    three_dvd_of_sq_sub (a := c) (b := d) (c := -(a' ^ 2 - 2 * b' ^ 2)) (by linarith)
  exact ⟨a', b', c', d', rfl, rfl, rfl, rfl, by linarith⟩

theorem pow_three_dvd (k : ℕ) : ∀ a b c d : ℤ, a ^ 2 - 2 * b ^ 2 + 3 * c ^ 2 - 6 * d ^ 2 = 0 →
    3 ^ k ∣ a ∧ 3 ^ k ∣ b ∧ 3 ^ k ∣ c ∧ 3 ^ k ∣ d := by
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro a b c d h
    obtain ⟨a', b', c', d', rfl, rfl, rfl, rfl, h'⟩ := descent h
    obtain ⟨ha, hb, hc, hd⟩ := ih a' b' c' d' h'
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 3 ha, mul_dvd_mul_left 3 hb, mul_dvd_mul_left 3 hc,
      mul_dvd_mul_left 3 hd⟩

theorem eq_zero_of_forall_pow_three_dvd {a : ℤ} (h : ∀ k : ℕ, 3 ^ k ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h a.natAbs)
    (by rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))

/-- The norm form `x₀² - 2x₁² + 3x₂² - 6x₃²` of `(2, -3)` is anisotropic over `ℤ`. -/
theorem aniso_int {a b c d : ℤ} (h : a ^ 2 - 2 * b ^ 2 + 3 * c ^ 2 - 6 * d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨eq_zero_of_forall_pow_three_dvd fun k => (pow_three_dvd k a b c d h).1,
    eq_zero_of_forall_pow_three_dvd fun k => (pow_three_dvd k a b c d h).2.1,
    eq_zero_of_forall_pow_three_dvd fun k => (pow_three_dvd k a b c d h).2.2.1,
    eq_zero_of_forall_pow_three_dvd fun k => (pow_three_dvd k a b c d h).2.2.2⟩

/-- The norm form of `(2, -3)` is anisotropic over `ℚ`. -/
theorem aniso_rat {x₀ x₁ x₂ x₃ : ℚ} (h : x₀ ^ 2 - 2 * x₁ ^ 2 + 3 * x₂ ^ 2 - 6 * x₃ ^ 2 = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  set D : ℚ := x₀.den * x₁.den * x₂.den * x₃.den with hD
  have hD0 : D ≠ 0 := by positivity
  have h0 : ((x₀.num * x₁.den * x₂.den * x₃.den : ℤ) : ℚ) = x₀ * D := by
    push_cast; rw [hD, ← Rat.mul_den_eq_num x₀]; ring
  have h1 : ((x₀.den * x₁.num * x₂.den * x₃.den : ℤ) : ℚ) = x₁ * D := by
    push_cast; rw [hD, ← Rat.mul_den_eq_num x₁]; ring
  have h2 : ((x₀.den * x₁.den * x₂.num * x₃.den : ℤ) : ℚ) = x₂ * D := by
    push_cast; rw [hD, ← Rat.mul_den_eq_num x₂]; ring
  have h3 : ((x₀.den * x₁.den * x₂.den * x₃.num : ℤ) : ℚ) = x₃ * D := by
    push_cast; rw [hD, ← Rat.mul_den_eq_num x₃]; ring
  obtain ⟨e0, e1, e2, e3⟩ := aniso_int (a := x₀.num * x₁.den * x₂.den * x₃.den)
    (b := x₀.den * x₁.num * x₂.den * x₃.den) (c := x₀.den * x₁.den * x₂.num * x₃.den)
    (d := x₀.den * x₁.den * x₂.den * x₃.num) (by
      have : ((x₀.num * x₁.den * x₂.den * x₃.den : ℤ) : ℚ) ^ 2
          - 2 * ((x₀.den * x₁.num * x₂.den * x₃.den : ℤ) : ℚ) ^ 2
          + 3 * ((x₀.den * x₁.den * x₂.num * x₃.den : ℤ) : ℚ) ^ 2
          - 6 * ((x₀.den * x₁.den * x₂.den * x₃.num : ℤ) : ℚ) ^ 2 = 0 := by
        rw [h0, h1, h2, h3]; linear_combination D ^ 2 * h
      exact_mod_cast this)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (Int.cast : ℤ → ℚ) e0
    rw [h0] at this; simpa [hD0] using this
  · have := congrArg (Int.cast : ℤ → ℚ) e1
    rw [h1] at this; simpa [hD0] using this
  · have := congrArg (Int.cast : ℤ → ℚ) e2
    rw [h2] at this; simpa [hD0] using this
  · have := congrArg (Int.cast : ℤ → ℚ) e3
    rw [h3] at this; simpa [hD0] using this

theorem re_mul_star (x : ℍ[ℚ, 2, -3]) :
    (x * star x).re = x.re ^ 2 - 2 * x.imI ^ 2 + 3 * x.imJ ^ 2 - 6 * x.imK ^ 2 := by
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star]
  ring

theorem re_star_mul (x : ℍ[ℚ, 2, -3]) : (star x * x).re = (x * star x).re := by
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star]
  ring

theorem re_mul_star_ne_zero {x : ℍ[ℚ, 2, -3]} (hx : x ≠ 0) : (x * star x).re ≠ 0 := by
  rw [re_mul_star]
  intro h
  obtain ⟨h0, h1, h2, h3⟩ := aniso_rat h
  exact hx (QuaternionAlgebra.ext h0 h1 h2 h3)

/-- Every nonzero element of `(2, -3)_ℚ` is a unit. -/
theorem isUnit_of_ne_zero {x : ℍ[ℚ, 2, -3]} (hx : x ≠ 0) : IsUnit x := by
  have hn := re_mul_star_ne_zero hx
  refine ⟨⟨x, ((x * star x).re)⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, mul_star_eq_coe]
    generalize (x * star x).re = n at hn ⊢
    ext <;> simp [hn]
  · rw [smul_mul_assoc, star_mul_eq_coe, re_star_mul]
    generalize (x * star x).re = n at hn ⊢
    ext <;> simp [hn]

/-- `(2, -3)_ℚ` is a division ring (used through `let` inside proofs; not a global instance). -/
noncomputable abbrev divisionRing : DivisionRing ℍ[ℚ, 2, -3] :=
  DivisionRing.ofIsUnitOrEqZero fun a =>
    (eq_or_ne a 0).elim Or.inr fun h => Or.inl (isUnit_of_ne_zero h)

/-- **Voight, Proposition 43.6.28, the step "by Exercise 7.3" (Exercise 7.6 in the published
version), as used.**

Printed (author edition p. 808): "Λ ⊗ Q has the structure of a left B-module with the same
dimension as B as a Q-vector space; by Exercise 7.3, it follows that Λ ⊗ Q = Bx is free as a left
B-module with x ∈ Λ ⊆ C²".  The exercise meant is Exercise 7.6 (p. 116: "Let F be a field, let
B a simple F-algebra, and let I be a left B-module with dim_F I = dim_F B.  Show that I is
isomorphic to B as a left B-module, i.e., there exists α ∈ I such I = Bα"); the author edition's
Exercise 7.3 is the isomorphism `B ⊗ B ≅ M₄(F)`.

Hypotheses at the point of use, all kept: `F = ℚ`, `B = (2, -3)_ℚ` (the algebra of discriminant 6
considered here), and
`V = Λ ⊗ ℚ` any left `B`-module with `dim_ℚ V = dim_ℚ B`.  Conclusion: for **every** nonzero
`x ∈ V`, `b ↦ b • x` is a bijection `B ≃ V`; in particular any nonzero `x ∈ Λ` works. -/
theorem voight_43_6_28_free (V : Type*) [AddCommGroup V] [Module ℚ V] [Module ℍ[ℚ, 2, -3] V]
    [IsScalarTower ℚ ℍ[ℚ, 2, -3] V] [FiniteDimensional ℚ V]
    (hV : Module.finrank ℚ V = Module.finrank ℚ ℍ[ℚ, 2, -3]) (x : V) (hx : x ≠ 0) :
    Function.Bijective fun b : ℍ[ℚ, 2, -3] => b • x := by
  let := divisionRing
  have : Module.Finite ℍ[ℚ, 2, -3] V := Module.Finite.of_restrictScalars_finite ℚ _ V
  have h1 : Module.finrank ℍ[ℚ, 2, -3] V = 1 := by
    have h := Module.finrank_mul_finrank ℚ ℍ[ℚ, 2, -3] V
    rw [QuaternionAlgebra.finrank_eq_four, hV, QuaternionAlgebra.finrank_eq_four] at h
    omega
  refine ⟨fun b b' hbb' => ?_, fun w => (finrank_eq_one_iff_of_nonzero' x hx).1 h1 w⟩
  by_contra hne
  have hsub : (b - b') • x = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 hbb'
  apply hx
  have hu : b - b' ≠ 0 := sub_ne_zero.2 hne
  rw [← inv_smul_smul₀ hu x, hsub, smul_zero]

/-- Existence form of `voight_43_6_28_free`: `V = B x` for some `x`. -/
theorem voight_43_6_28_exists (V : Type*) [AddCommGroup V] [Module ℚ V] [Module ℍ[ℚ, 2, -3] V]
    [IsScalarTower ℚ ℍ[ℚ, 2, -3] V] [FiniteDimensional ℚ V]
    (hV : Module.finrank ℚ V = Module.finrank ℚ ℍ[ℚ, 2, -3]) :
    ∃ x : V, Function.Bijective fun b : ℍ[ℚ, 2, -3] => b • x := by
  have hpos : 0 < Module.finrank ℚ V := by
    rw [hV, QuaternionAlgebra.finrank_eq_four]
    norm_num
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  exact ⟨x, voight_43_6_28_free V hV x hx⟩

end Division

/-! ## Voight, Lemma 43.6.7, at `(O, μ, D = 6)` -/

section Voight

/-- **Voight, Lemma 43.6.7, at `(O, μ, D) = (O_ℤ, 2j + ij, 6)` (global form).**

Printed (author edition p. 804): "Lemma 43.6.7.  Let μ be a principal polarization on O.  Then
μ ∈ DO♯, i.e., trd(μO) ⊆ DZ."  Here `O = O_ℤ`, `μ = mu ℚ` (`μ² + 6 = 0`, `mu_mul_mu_add_six`),
`D = 6`, `B = (2, -3)_ℚ`. -/
theorem voight_43_6_7_global {y : ℍ[ℚ, 2, -3]} (hy : y ∈ ordSub ℚ ℤ) :
    ∃ n : ℤ, trd ℚ (mu ℚ * y) = 6 * n := by
  obtain ⟨a, ha⟩ := trd_mu_mul_mem hy
  exact ⟨a, by rw [ha, eq_intCast]⟩

/-- **Voight, Lemma 43.6.7, the form `μ ∈ D O♯`**: `μ/6` lies in the trace dual of `O_ℤ`. -/
theorem voight_43_6_7_dual : (6 : ℚ)⁻¹ • mu ℚ ∈ (trdForm ℚ).dualSubmodule (ordSub ℚ ℤ) := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  obtain ⟨n, hn⟩ := voight_43_6_7_global hy
  rw [trdForm_apply, smul_mul_assoc, trd_smul, hn, mem_one_iff]
  exact ⟨n, by rw [eq_intCast]; field_simp⟩

/-- **Voight, Lemma 43.6.7, the local step at `p ∣ D` that the proof attributes to
"Exercise 23.1".**

Printed (p. 804): "if p | D, then μ generates the normalizer group N_{B_p^×}(O_p)/(Q_p^× O_p^×)
by Exercise 23.1, and trd(μO_p) ⊆ pZ_p as desired."  The published version (p. 818) cites
Exercise 23.4 instead ("Suppose R is local and O is a hereditary order.  Show that if μ ∈ O has
μ² = π, then μ generates N_{B^×}(O)/(F^×O^×)"); Exercise 23.1 of both versions concerns the
standard Eichler order of level 𝔭 in `M₂(F)`.  What the proof uses is the conclusion
`trd(μ O_p) ⊆ p ℤ_p` for the primes `p ∣ D = 6`; it is proved here directly (the normalizer
statement itself is not formalized), for `O_p = O ⊗ ℤ_p = ordSub ℚ_[p] ℤ_[p]` inside
`B ⊗ ℚ_p = ℍ[ℚ_[p], 2, -3]`. -/
theorem voight_43_6_7_local (p : ℕ) [Fact p.Prime] (hp : p ∣ 6) {y : ℍ[ℚ_[p], 2, -3]}
    (hy : y ∈ ordSub ℚ_[p] ℤ_[p]) :
    ∃ a : ℤ_[p], trd ℚ_[p] (mu ℚ_[p] * y) = p * algebraMap ℤ_[p] ℚ_[p] a := by
  obtain ⟨a, ha⟩ := trd_mu_mul_mem hy
  obtain ⟨k, hk⟩ := hp
  refine ⟨k * a, ?_⟩
  have h6 : (6 : ℚ_[p]) = p * k := by exact_mod_cast hk
  rw [ha, map_mul, map_natCast, h6]
  ring

end Voight

/-! ## Boutot–Carayol, Sous-lemme (1.7), at `(O_Δ, t, δ) = (O, μ, 6)` -/

section BoutotCarayol

theorem isUnit_natCast_padicInt {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} (h : ℓ.Coprime n) :
    IsUnit (n : ℤ_[ℓ]) :=
  PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 h)

/-- **Boutot–Carayol, Sous-lemme (1.7), first "il est bien connu" (case `ℓ ∤ δ`), at the
explicit order.**

Printed (p. 130): "dans le premier cas (ℓ ∤ δ), on peut supposer que O_Δℓ = M₂(Z_ℓ), et il est
bien connu que la trace y définit une autodualité parfaite."  Here `δ = 6`, `O_Δℓ = O ⊗ ℤ_ℓ =
ordSub ℚ_[ℓ] ℤ_[ℓ]`, the trace is the reduced trace (p. 130: "la trace réduite tr"), and the
statement is proved on `O ⊗ ℤ_ℓ` itself (no identification with `M₂(ℤ_ℓ)` is needed): for every
prime `ℓ ∤ 6`, `O ⊗ ℤ_ℓ` is its own dual for `(x, y) ↦ trd (x y)`. -/
theorem bc_1_7_selfdual_of_not_dvd (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6) :
    (trdForm ℚ_[ℓ]).dualSubmodule (ordSub ℚ_[ℓ] ℤ_[ℓ]) = ordSub ℚ_[ℓ] ℤ_[ℓ] := by
  apply dual_ordSub_eq_self
  have h := isUnit_natCast_padicInt (n := 6) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hℓ)
  simpa using h

/-- **The same "bien connu" fact in the printed matrix form**: `M₂(ℤ_ℓ)` is its own dual for
`(X, Y) ↦ tr (X Y)` inside `M₂(ℚ_ℓ)` (here for every prime `ℓ`). -/
theorem bc_1_7_matrix_selfdual (ℓ : ℕ) [Fact ℓ.Prime] :
    (matTrForm ℚ_[ℓ]).dualSubmodule (matSub ℚ_[ℓ] ℤ_[ℓ]) = matSub ℚ_[ℓ] ℤ_[ℓ] :=
  dual_matSub ℚ_[ℓ] ℤ_[ℓ]

/-- **Boutot–Carayol, Sous-lemme (1.7), second "il est bien connu" (case `ℓ ∣ δ`), at the
explicit order and `t = μ`.**

Printed (p. 130): "Dans l'autre cas (ℓ|δ), O_Δℓ est l'ordre maximal d'un corps de quaternions et
t une "uniformisante" de cet ordre ; or il est bien connu dans ce cas que la trace met en dualité
O_Δℓ et t⁻¹O_Δℓ."  With `δ = 6` (so `ℓ ∈ {2, 3}`), `O_Δℓ = ordSub ℚ_[ℓ] ℤ_[ℓ]`, `t = μ`,
`t⁻¹ = muInv`: the trace dual of `O_Δℓ` is `t⁻¹ O_Δℓ` and the trace dual of `t⁻¹ O_Δℓ` is `O_Δℓ`.
The statement holds for every prime `ℓ`; the source uses it for `ℓ ∣ 6`. -/
theorem bc_1_7_duality (ℓ : ℕ) [Fact ℓ.Prime] :
    (trdForm ℚ_[ℓ]).dualSubmodule (ordSub ℚ_[ℓ] ℤ_[ℓ]) =
        (ordSub ℚ_[ℓ] ℤ_[ℓ]).map (LinearMap.mulLeft ℤ_[ℓ] (muInv ℚ_[ℓ])) ∧
      (trdForm ℚ_[ℓ]).dualSubmodule
          ((ordSub ℚ_[ℓ] ℤ_[ℓ]).map (LinearMap.mulLeft ℤ_[ℓ] (muInv ℚ_[ℓ]))) =
        ordSub ℚ_[ℓ] ℤ_[ℓ] :=
  ⟨dual_ordSub_eq_map, dual_map_ordSub⟩

/-- **Boutot–Carayol, Sous-lemme (1.7) itself, case `ℓ ∤ δ`.**

Printed (p. 130): "L'application ψ₀ : W_ℓ × W_ℓ → Q_ℓ définie par : si ℓ ∤ δ, ψ₀(x, y) =
tr(t y* x) [...] prend ses valeurs dans Z_ℓ, et induit sur W_ℓ une autodualité parfaite", with
`W_ℓ = O_Δℓ`, `y* = t⁻¹ ȳ t` (0.5, p. 127), `t ∈ O_Δ`, `t² = -δ`.  Here `ψ₀ = psiForm ℚ_[ℓ] 1`. -/
theorem bc_1_7_sous_lemme_of_not_dvd (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6) :
    (∀ x ∈ ordSub ℚ_[ℓ] ℤ_[ℓ], ∀ y ∈ ordSub ℚ_[ℓ] ℤ_[ℓ],
        psiForm ℚ_[ℓ] 1 x y ∈ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ])) ∧
      (psiForm ℚ_[ℓ] 1).dualSubmodule (ordSub ℚ_[ℓ] ℤ_[ℓ]) = ordSub ℚ_[ℓ] ℤ_[ℓ] := by
  have hu : IsUnit (6 : ℤ_[ℓ]) := by
    have h := isUnit_natCast_padicInt (n := 6) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hℓ)
    simpa using h
  have hc : algebraMap ℤ_[ℓ] ℚ_[ℓ] 6 / 6 = 1 := by
    rw [map_ofNat]
    norm_num
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · have h := psiForm_mem_one (6 : ℤ_[ℓ]) hx hy
    rwa [hc] at h
  · have h := dual_psiForm (K := ℚ_[ℓ]) (6 : ℤ_[ℓ]) hu
    rwa [hc] at h

/-- **Boutot–Carayol, Sous-lemme (1.7) itself, case `ℓ ∣ δ`**: `ψ₀(x, y) = ℓ⁻¹ tr(t y* x)`
takes values in `ℤ_ℓ` and is a perfect autoduality of `O ⊗ ℤ_ℓ` (`δ = 6`, so `ℓ ∈ {2, 3}`). -/
theorem bc_1_7_sous_lemme_of_dvd (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ∣ 6) :
    (∀ x ∈ ordSub ℚ_[ℓ] ℤ_[ℓ], ∀ y ∈ ordSub ℚ_[ℓ] ℤ_[ℓ],
        psiForm ℚ_[ℓ] (ℓ : ℚ_[ℓ])⁻¹ x y ∈ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ])) ∧
      (psiForm ℚ_[ℓ] (ℓ : ℚ_[ℓ])⁻¹).dualSubmodule (ordSub ℚ_[ℓ] ℤ_[ℓ]) =
        ordSub ℚ_[ℓ] ℤ_[ℓ] := by
  have hp : ℓ.Prime := Fact.out
  obtain ⟨k, hk⟩ := hℓ
  have hcop : ℓ.Coprime k := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd => ?_
    obtain ⟨m, rfl⟩ := hdvd
    have h1 : ℓ * ℓ ∣ 6 := ⟨m, by rw [hk]; ring⟩
    have h2 : ℓ * ℓ ≤ 6 := Nat.le_of_dvd (by norm_num) h1
    have h3 : 2 ≤ ℓ := hp.two_le
    have h4 : ℓ = 2 := by nlinarith
    subst h4
    norm_num at h1
  have hu := isUnit_natCast_padicInt hcop
  have hk0 : (k : ℚ_[ℓ]) ≠ 0 := by
    have : k ≠ 0 := by
      rintro rfl
      norm_num at hk
    exact_mod_cast this
  have hl0 : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc : algebraMap ℤ_[ℓ] ℚ_[ℓ] (k : ℤ_[ℓ]) / 6 = (ℓ : ℚ_[ℓ])⁻¹ := by
    have h6 : (6 : ℚ_[ℓ]) = ℓ * k := by exact_mod_cast hk
    rw [map_natCast, h6]
    field_simp
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · have h := psiForm_mem_one (k : ℤ_[ℓ]) hx hy
    rwa [hc] at h
  · have h := dual_psiForm (K := ℚ_[ℓ]) (k : ℤ_[ℓ]) hu
    rwa [hc] at h

end BoutotCarayol

/-! ## The totient bound `φ(f) ≥ √(f/2)` -/

section Totient

/-- `n ≤ 2 φ(n)²`, and `n ≤ φ(n)²` for odd `n`. -/
theorem totient_sq_aux (n : ℕ) : n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.totient_prime_pow hp hk]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine ⟨?_, fun h => ?_⟩
      · have : 2 ^ (m + 1) ≤ 2 * (2 ^ m * (2 - 1)) ^ 2 := by
          rw [show 2 * (2 ^ m * (2 - 1)) ^ 2 = 2 ^ m * 2 ^ (m + 1) by ring]
          exact Nat.le_mul_of_pos_left _ (by positivity)
        exact this
      · exact absurd h (Nat.not_odd_iff_even.2 (Nat.even_pow.2 ⟨even_two, by omega⟩))
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        rcases hodd with ⟨r, rfl⟩
        omega
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      have key : (q + 3) ^ (m + 1) ≤ ((q + 3) ^ m * (q + 3 - 1)) ^ 2 := by
        have e : q + 3 - 1 = q + 2 := by omega
        rw [e]
        have h1 : q + 3 ≤ (q + 2) ^ 2 := by nlinarith
        have h2 : 1 ≤ (q + 3) ^ m := Nat.one_le_pow _ _ (by omega)
        calc (q + 3) ^ (m + 1) = (q + 3) ^ m * (q + 3) := pow_succ _ _
          _ ≤ (q + 3) ^ m * ((q + 3) ^ m * (q + 2) ^ 2) :=
            Nat.mul_le_mul_left _ (h1.trans (Nat.le_mul_of_pos_left _ h2))
          _ = ((q + 3) ^ m * (q + 2)) ^ 2 := by ring
      exact ⟨key.trans (Nat.le_mul_of_pos_left _ (by norm_num)), fun _ => key⟩
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [Nat.totient_mul hab]
    rcases Nat.even_or_odd a with hea | hoa <;> rcases Nat.even_or_odd b with heb | hob
    · exfalso
      have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (even_iff_two_dvd.1 hea) (even_iff_two_dvd.1 heb)
      rw [hab.gcd_eq_one] at h2
      omega
    · refine ⟨?_, fun h => absurd (Nat.odd_mul.1 h).1 (Nat.not_odd_iff_even.2 hea)⟩
      calc a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 := Nat.mul_le_mul iha.1 (ihb.2 hob)
        _ = 2 * (a.totient * b.totient) ^ 2 := by ring
    · refine ⟨?_, fun h => absurd (Nat.odd_mul.1 h).2 (Nat.not_odd_iff_even.2 heb)⟩
      calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul (iha.2 hoa) ihb.1
        _ = 2 * (a.totient * b.totient) ^ 2 := by ring
    · have key : a * b ≤ (a.totient * b.totient) ^ 2 := by
        calc a * b ≤ a.totient ^ 2 * b.totient ^ 2 := Nat.mul_le_mul (iha.2 hoa) (ihb.2 hob)
          _ = (a.totient * b.totient) ^ 2 := by ring
      exact ⟨key.trans (Nat.le_mul_of_pos_left _ (by norm_num)), fun _ => key⟩

/-- **The "classical bound" `φ(f) ≥ √(f/2)`, squared form (core statement): `f ≤ 2 φ(f)²` for
every natural number `f`.** -/
theorem le_two_mul_totient_sq (f : ℕ) : f ≤ 2 * f.totient ^ 2 :=
  (totient_sq_aux f).1

/-- **The "classical bound" `φ(f) ≥ √(f/2)`** (Fowler, arXiv:2405.06456v2, proof of
Proposition 2.7, p. 9: "the classical bound φ(f) ≥ √(f/2) implies that f ≤ 2k²"). -/
theorem sqrt_half_le_totient : ∀ f : ℕ, 0 < f → Real.sqrt ((f : ℝ) / 2) ≤ (Nat.totient f : ℝ) := by
  intro f _
  rw [Real.sqrt_le_left (by positivity)]
  have h : (f : ℝ) ≤ 2 * (f.totient : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq f
  linarith

/-- Fowler's first use (p. 9): `φ(f) ≤ k ⟹ f ≤ 2k²`. -/
theorem le_two_mul_sq_of_totient_le {f k : ℕ} (h : f.totient ≤ k) : f ≤ 2 * k ^ 2 :=
  (le_two_mul_totient_sq f).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2))

/-- Fowler's second use (p. 9): `φ(f) ≤ 3k ⟹ f ≤ 18k²`. -/
theorem le_eighteen_mul_sq_of_totient_le {f k : ℕ} (h : f.totient ≤ 3 * k) : f ≤ 18 * k ^ 2 := by
  have := le_two_mul_sq_of_totient_le h
  calc f ≤ 2 * (3 * k) ^ 2 := this
    _ = 18 * k ^ 2 := by ring

end Totient

end QuaternionDisc6Steps

end

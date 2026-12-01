import ZInQKernel.Contrib.OneProof.GaloisMaxUnramified
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# E7, the fields: `ζ_{2^m}`, `L_m = ℚ(ζ_{2^m})` and `K_n = ℚ(ζ_{2^{n+2}})⁺` inside `K_S`

This file sets up the tower of real cyclotomic fields that the residual dimension count of the
manuscript's Appendix E (tex 7428–7506) runs over, inside the field `K_S` of the world
(`ZInQ.Contrib.GaloisPT.KS`), together with the open normal subgroups `H_n ⊆ G_S` that fix them.

* `iotaE7 S : K_S →ₐ[ℚ] ℂ` is the world's complex embedding of `K_S`, and `conjE7 S ∈ G_S` is
  complex conjugation (`locMapR S Complex.conjAe`); `ι (c x) = conj (ι x)` (`iotaE7_conjE7`).
* `zetaE7 h2 m ∈ K_S` is the element with `ι ζ = exp(2πi/2^m)`, a primitive `2^m`-th root of
  unity, with `ζ_{m+1}² = ζ_m` and `c ζ = ζ⁻¹`.
* `LE7 h2 m = ℚ(ζ_{2^m})` and `KE7 h2 n = L_{n+2} ∩ K_S^{c}`, the real subfield
  `ℚ(ζ_{2^{n+2}})⁺`. It is identified with Mathlib's `maximalRealSubfield` of the CM field
  `L_{n+2}` (`KE7Equiv`), hence totally real of degree `2^n` (`finrank_KE7`), and it is stable under
  `G_S`, hence Galois over `ℚ`.
* `HE7 h2 n` is the fixing subgroup of `K_n`: open, normal, containing every conjugate of `c`, with
  `G_S ⧸ H_n ≃* Gal(K_n/ℚ)` (`quotEquivGal`), a commutative group of order `2^n`.
* `uE7 h2 m = 1 + ζ_{2^m} + ζ_{2^m}⁻¹`, the unit whose signature drives the count, lies in `K_n`.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField

section Embedding

variable (S : Finset ℕ)

/-- The complex embedding `ι : K_S → ℂ`: the inclusion into `ℚ̄` followed by the world's embedding
`ℚ̄ → ℂ`. -/
def iotaE7 : KS S →ₐ[ℚ] ℂ := (qbarEmb ℂ).comp (KS S).val

theorem iotaE7_injective : Function.Injective (iotaE7 S) :=
  (iotaE7 S).toRingHom.injective

/-- Complex conjugation `c ∈ G_S`: the image of `Complex.conjAe` under the real local map. -/
def conjE7 : GS S := locMapR S Complex.conjAe

/-- `ι (c x) = conj (ι x)`. -/
theorem iotaE7_conjE7 (x : KS S) :
    iotaE7 S (conjE7 S x) = (starRingEnd ℂ) (iotaE7 S x) := by
  simpa [iotaE7, conjE7, locMapR] using qbarEmb_locMapGen ℝ ℂ S Complex.conjAe x

theorem conjE7_conjE7 (x : KS S) : conjE7 S (conjE7 S x) = x :=
  iotaE7_injective S (by rw [iotaE7_conjE7, iotaE7_conjE7, Complex.conj_conj])

theorem conjE7_mul_self : conjE7 S * conjE7 S = 1 :=
  AlgEquiv.ext fun x => by rw [AlgEquiv.mul_apply, conjE7_conjE7, AlgEquiv.one_apply]

/-- `x` is fixed by `c` exactly when `ι x` is real. -/
theorem conjE7_eq_self_iff (x : KS S) :
    conjE7 S x = x ↔ (starRingEnd ℂ) (iotaE7 S x) = iotaE7 S x := by
  rw [← iotaE7_conjE7]
  exact (iotaE7_injective S).eq_iff.symm

end Embedding

section Zeta

/-- `exp(2πi/2^m)`. -/
def zC (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 ^ m : ℕ) : ℂ))

theorem zC_isPrimitiveRoot (m : ℕ) : IsPrimitiveRoot (zC m) (2 ^ m) :=
  Complex.isPrimitiveRoot_exp (2 ^ m) (pow_ne_zero m two_ne_zero)

theorem zC_mem (m : ℕ) : zC m ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff']
  exact IsIntegral.of_pow (pow_pos two_pos m)
    (by rw [(zC_isPrimitiveRoot m).pow_eq_one]; exact isIntegral_one)

theorem zC_succ_sq (m : ℕ) : zC (m + 1) ^ 2 = zC m := by
  rw [zC, zC, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

theorem conj_zC (m : ℕ) : (starRingEnd ℂ) (zC m) = (zC m)⁻¹ := by
  rw [zC, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

/-- The element of `ℚ̄` corresponding to `exp(2πi/2^m)`. -/
def zetaQ (m : ℕ) : Qbar := qbarEquiv ℂ ⟨zC m, zC_mem m⟩

theorem zetaQ_pow (m : ℕ) : zetaQ m ^ 2 ^ m = 1 := by
  have h : (⟨zC m, zC_mem m⟩ : algebraicClosure ℚ ℂ) ^ 2 ^ m = 1 :=
    Subtype.ext (by simpa using (zC_isPrimitiveRoot m).pow_eq_one)
  rw [zetaQ, ← map_pow, h, map_one]

variable {S : Finset ℕ}

/-- **`ζ_{2^m} ∈ K_S`**: the element with `ι ζ = exp(2πi/2^m)` (it lies in `K_S` as `2 ∈ S`). -/
def zetaE7 (h2 : 2 ∈ S) (m : ℕ) : KS S :=
  ⟨zetaQ m, rootOfUnity_two_pow_mem_KS S h2 m (zetaQ_pow m)⟩

theorem iotaE7_zetaE7 (h2 : 2 ∈ S) (m : ℕ) : iotaE7 S (zetaE7 h2 m) = zC m := by
  simp [iotaE7, zetaE7, zetaQ, qbarEmb]

theorem zetaE7_isPrimitiveRoot (h2 : 2 ∈ S) (m : ℕ) :
    IsPrimitiveRoot (zetaE7 h2 m) (2 ^ m) := by
  rw [← IsPrimitiveRoot.map_iff_of_injective (iotaE7_injective S), iotaE7_zetaE7]
  exact zC_isPrimitiveRoot m

theorem zetaE7_ne_zero (h2 : 2 ∈ S) (m : ℕ) : zetaE7 h2 m ≠ 0 :=
  (zetaE7_isPrimitiveRoot h2 m).ne_zero (pow_ne_zero m two_ne_zero)

theorem zetaE7_succ_sq (h2 : 2 ∈ S) (m : ℕ) : zetaE7 h2 (m + 1) ^ 2 = zetaE7 h2 m :=
  iotaE7_injective S (by rw [map_pow, iotaE7_zetaE7, iotaE7_zetaE7, zC_succ_sq])

theorem conjE7_zetaE7 (h2 : 2 ∈ S) (m : ℕ) : conjE7 S (zetaE7 h2 m) = (zetaE7 h2 m)⁻¹ :=
  iotaE7_injective S (by rw [iotaE7_conjE7, iotaE7_zetaE7, map_inv₀, iotaE7_zetaE7, conj_zC])

end Zeta

section Fields

variable {S : Finset ℕ} (h2 : 2 ∈ S)

/-- `L_m = ℚ(ζ_{2^m}) ⊆ K_S`. -/
def LE7 (m : ℕ) : IntermediateField ℚ (KS S) := ℚ⟮zetaE7 h2 m⟯

/-- The fixed field of complex conjugation in `K_S`. -/
def realE7 (S : Finset ℕ) : IntermediateField ℚ (KS S) :=
  fixedField (Subgroup.zpowers (conjE7 S))

/-- **`K_n = ℚ(ζ_{2^{n+2}})⁺`**: the elements of `L_{n+2}` fixed by complex conjugation. -/
def KE7 (n : ℕ) : IntermediateField ℚ (KS S) := LE7 h2 (n + 2) ⊓ realE7 S

theorem mem_realE7 {x : KS S} : x ∈ realE7 S ↔ conjE7 S x = x := by
  rw [realE7, mem_fixedField_iff]
  refine ⟨fun h => h _ (Subgroup.mem_zpowers _), fun h f hf => ?_⟩
  have hle : Subgroup.zpowers (conjE7 S) ≤ MulAction.stabilizer (GS S) x :=
    (Subgroup.zpowers_le (G := GS S)).2 (MulAction.mem_stabilizer_iff.2 h)
  exact MulAction.mem_stabilizer_iff.1 (hle hf)

theorem mem_KE7 {n : ℕ} {x : KS S} : x ∈ KE7 h2 n ↔ x ∈ LE7 h2 (n + 2) ∧ conjE7 S x = x := by
  rw [KE7, mem_inf, mem_realE7]

theorem zetaE7_mem_LE7 (m : ℕ) : zetaE7 h2 m ∈ LE7 h2 m := mem_adjoin_simple_self ℚ _

theorem KE7_le_LE7 (n : ℕ) : KE7 h2 n ≤ LE7 h2 (n + 2) := inf_le_left

/-- `ι` is real on `K_n`. -/
theorem iotaE7_real {n : ℕ} {x : KS S} (hx : x ∈ KE7 h2 n) :
    (starRingEnd ℂ) (iotaE7 S x) = iotaE7 S x :=
  (conjE7_eq_self_iff S x).1 ((mem_KE7 h2).1 hx).2

/-! ### `L_{n+2}` as a CM field -/

theorem isIntegral_KS : Algebra.IsIntegral ℚ (KS S) := inferInstance

theorem neZero_two_pow (m : ℕ) : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩

theorem isCyclotomic_LE7 (m : ℕ) : IsCyclotomicExtension {2 ^ m} ℚ (LE7 h2 m) := by
  have := isIntegral_KS (S := S)
  have := neZero_two_pow m
  exact (zetaE7_isPrimitiveRoot h2 m).intermediateField_adjoin_isCyclotomicExtension ℚ

theorem finiteDimensional_LE7 (m : ℕ) : FiniteDimensional ℚ (LE7 h2 m) := by
  have := isCyclotomic_LE7 h2 m
  exact IsCyclotomicExtension.finiteDimensional {2 ^ m} ℚ _

theorem numberField_LE7 (m : ℕ) : NumberField (LE7 h2 m) := by
  have := finiteDimensional_LE7 h2 m
  exact ⟨⟩

theorem isIntegral_LE7 (m : ℕ) : Algebra.IsIntegral ℚ (LE7 h2 m) := by
  have := finiteDimensional_LE7 h2 m
  infer_instance

theorem isCMField_LE7 (n : ℕ) : IsCMField (LE7 h2 (n + 2)) := by
  have := isCyclotomic_LE7 h2 (n + 2)
  refine IsCyclotomicExtension.Rat.isCMField (LE7 h2 (n + 2)) (S := {2 ^ (n + 2)})
    ⟨2 ^ (n + 2), Set.mem_singleton _, ?_⟩
  calc 2 < 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right two_pos (by omega)

theorem finrank_LE7 (n : ℕ) : Module.finrank ℚ (LE7 h2 (n + 2)) = 2 ^ (n + 1) := by
  have := isCyclotomic_LE7 h2 (n + 2)
  have := neZero_two_pow (n + 2)
  rw [IsCyclotomicExtension.Rat.finrank (2 ^ (n + 2)) (LE7 h2 (n + 2)),
    show n + 2 = (n + 1) + 1 by omega, Nat.totient_prime_pow_succ Nat.prime_two]
  simp

/-- For a CM field `L`, `[L⁺ : ℚ] · 2 = [L : ℚ]`. -/
theorem finrank_maximalRealSubfield_mul_two (L : Type*) [Field L] [CharZero L] [IsCMField L]
    [Algebra.IsIntegral ℚ L] [FiniteDimensional ℚ L] :
    Module.finrank ℚ (maximalRealSubfield L) * 2 = Module.finrank ℚ L := by
  rw [← Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield L) L]
  exact Module.finrank_mul_finrank ℚ (maximalRealSubfield L) L

/-- A ring isomorphism of fields of characteristic zero preserves `[· : ℚ]`. -/
theorem finrank_eq_of_ringEquiv {A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B]
    (e : A ≃+* B) : Module.finrank ℚ A = Module.finrank ℚ B :=
  e.toRatAlgEquiv.toLinearEquiv.finrank_eq

section CM

variable (n : ℕ)

attribute [local instance] isCMField_LE7 isIntegral_LE7 numberField_LE7

/-- Mathlib's complex conjugation of the CM field `L_{n+2}` is the restriction of `c`. -/
theorem coe_complexConj_LE7 (y : LE7 h2 (n + 2)) :
    ((IsCMField.complexConj (LE7 h2 (n + 2)) y : LE7 h2 (n + 2)) : KS S) =
      conjE7 S (y : KS S) := by
  apply iotaE7_injective S
  have h := IsCMField.complexEmbedding_complexConj (LE7 h2 (n + 2))
    ((iotaE7 S).toRingHom.comp (LE7 h2 (n + 2)).val.toRingHom) y
  rw [iotaE7_conjE7]
  exact h

theorem mem_maximalRealSubfield_LE7 (y : LE7 h2 (n + 2)) :
    y ∈ maximalRealSubfield (LE7 h2 (n + 2)) ↔ conjE7 S (y : KS S) = y := by
  rw [← IsCMField.complexConj_eq_self_iff, ← coe_complexConj_LE7, Subtype.ext_iff]

set_option synthInstance.maxHeartbeats 400000 in
/-- **`K_n ≃ (L_{n+2})⁺`**: `K_n` is Mathlib's maximal real subfield of the CM field `L_{n+2}`. -/
def KE7Equiv : KE7 h2 n ≃+* maximalRealSubfield (LE7 h2 (n + 2)) where
  toFun x := ⟨⟨x.1, ((mem_KE7 h2).1 x.2).1⟩,
    (mem_maximalRealSubfield_LE7 h2 n _).2 ((mem_KE7 h2).1 x.2).2⟩
  invFun y := ⟨(y.1 : KS S), (mem_KE7 h2).2 ⟨y.1.2, (mem_maximalRealSubfield_LE7 h2 n _).1 y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem isTotallyReal_KE7 : IsTotallyReal (KE7 h2 n) := by
  have : Algebra.IsAlgebraic ℚ (LE7 h2 (n + 2)) := Algebra.IsIntegral.isAlgebraic
  have := isTotallyReal_maximalRealSubfield (K := LE7 h2 (n + 2))
  exact IsTotallyReal.ofRingEquiv (KE7Equiv h2 n).symm

set_option synthInstance.maxHeartbeats 400000 in
/-- **`[K_n : ℚ] = 2^n`.** -/
theorem finrank_KE7 : Module.finrank ℚ (KE7 h2 n) = 2 ^ n := by
  have := finiteDimensional_LE7 h2 (n + 2)
  have ht := finrank_maximalRealSubfield_mul_two (LE7 h2 (n + 2))
  rw [finrank_LE7, pow_succ] at ht
  rw [finrank_eq_of_ringEquiv (KE7Equiv h2 n)]
  exact Nat.eq_of_mul_eq_mul_right two_pos ht

end CM

theorem finiteDimensional_KE7 (n : ℕ) : FiniteDimensional ℚ (KE7 h2 n) :=
  Module.finite_of_finrank_pos (by rw [finrank_KE7]; exact pow_pos two_pos n)

theorem numberField_KE7 (n : ℕ) : NumberField (KE7 h2 n) := by
  have := finiteDimensional_KE7 h2 n
  exact ⟨⟩

/-! ### `G_S`-stability, the subgroups `H_n`, and `G_S ⧸ H_n ≃ Gal(K_n/ℚ)` -/

theorem normal_LE7 (m : ℕ) : Normal ℚ (LE7 h2 m) := by
  have := isCyclotomic_LE7 h2 m
  exact (IsCyclotomicExtension.isGalois {2 ^ m} ℚ (LE7 h2 m)).to_normal

theorem map_mem_LE7 (m : ℕ) (σ : GS S) {x : KS S} (hx : x ∈ LE7 h2 m) : σ x ∈ LE7 h2 m := by
  have := normal_LE7 h2 m
  exact normal_iff_forall_map_le'.1 inferInstance σ ⟨x, hx, rfl⟩

/-- **`K_n` is stable under `G_S`.** `σ x ∈ L_{n+2}` since `L_{n+2}/ℚ` is normal, and `ι (σ x)`
is real since every complex embedding of `L_{n+2}` is real on its maximal real subfield. -/
theorem map_mem_KE7 {n : ℕ} (σ : GS S) {x : KS S} (hx : x ∈ KE7 h2 n) : σ x ∈ KE7 h2 n := by
  have := isCMField_LE7 h2 n
  have := isIntegral_LE7 h2 (n + 2)
  obtain ⟨hxL, hxc⟩ := (mem_KE7 h2).1 hx
  refine (mem_KE7 h2).2 ⟨map_mem_LE7 h2 (n + 2) σ hxL, ?_⟩
  have hmax : (⟨x, hxL⟩ : LE7 h2 (n + 2)) ∈ maximalRealSubfield (LE7 h2 (n + 2)) :=
    (mem_maximalRealSubfield_LE7 h2 n _).2 hxc
  have h := (mem_maximalRealSubfield_iff _).1 hmax
    (((iotaE7 S).toRingHom.comp (σ : KS S →ₐ[ℚ] KS S).toRingHom).comp
      (LE7 h2 (n + 2)).val.toRingHom)
  rw [conjE7_eq_self_iff]
  simpa using h

theorem normal_KE7 (n : ℕ) : Normal ℚ (KE7 h2 n) :=
  normal_iff_forall_map_le'.2 fun σ _ ⟨_, hx, hy⟩ => hy ▸ map_mem_KE7 h2 σ hx

theorem isGalois_KE7 (n : ℕ) : IsGalois ℚ (KE7 h2 n) := by
  have := normal_KE7 h2 n
  exact ⟨⟩

/-- **`H_n = Gal(K_S/K_n)`**, the fixing subgroup of `K_n` in `G_S`. -/
def HE7 (n : ℕ) : Subgroup (GS S) := (KE7 h2 n).fixingSubgroup

theorem mem_HE7 {n : ℕ} {σ : GS S} : σ ∈ HE7 h2 n ↔ ∀ x ∈ KE7 h2 n, σ x = x :=
  mem_fixingSubgroup_iff _ σ

theorem conjE7_mem_HE7 (n : ℕ) : conjE7 S ∈ HE7 h2 n :=
  (mem_HE7 h2).2 fun _ hx => ((mem_KE7 h2).1 hx).2

/-- Every conjugate `g c g⁻¹` of complex conjugation lies in `H_n`. -/
theorem conj_conjE7_mem_HE7 (n : ℕ) (g : GS S) : g * conjE7 S * g⁻¹ ∈ HE7 h2 n := by
  refine (mem_HE7 h2).2 fun x hx => ?_
  have hx' : g⁻¹ x ∈ KE7 h2 n := map_mem_KE7 h2 g⁻¹ hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ((mem_KE7 h2).1 hx').2, ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]

theorem HE7_normal (n : ℕ) : (HE7 h2 n).Normal := by
  refine ⟨fun h hh g => (mem_HE7 h2).2 fun x hx => ?_⟩
  have hx' : g⁻¹ x ∈ KE7 h2 n := map_mem_KE7 h2 g⁻¹ hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_HE7 h2).1 hh _ hx', ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]

theorem HE7_isOpen (n : ℕ) : IsOpen (HE7 h2 n : Set (GS S)) := by
  have := finiteDimensional_KE7 h2 n
  exact fixingSubgroup_isOpen (KE7 h2 n)

/-- **The real conjugations** `c_q = q.out · c · q.out⁻¹ ∈ H_n`, one for each coset
`q ∈ G_S ⧸ H_n` (with the `Quotient.out` representative). -/
def cE7 (n : ℕ) (q : GS S ⧸ HE7 h2 n) : HE7 h2 n :=
  ⟨q.out * conjE7 S * q.out⁻¹, conj_conjE7_mem_HE7 h2 n q.out⟩

section Gal

variable (n : ℕ)

attribute [local instance] normal_KE7 finiteDimensional_KE7 isGalois_KE7 HE7_normal

/-- Restriction `G_S →* Gal(K_n/ℚ)`. -/
def galResE7 : GS S →* (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) := AlgEquiv.restrictNormalHom (KE7 h2 n)

theorem coe_galResE7_apply (σ : GS S) (x : KE7 h2 n) : ((galResE7 h2 n σ x : KE7 h2 n) : KS S) = σ x :=
  AlgEquiv.restrictNormal_commutes σ (KE7 h2 n) x

theorem galResE7_surjective : Function.Surjective (galResE7 h2 n) :=
  AlgEquiv.restrictNormalHom_surjective (KS S)

theorem ker_galResE7 : (galResE7 h2 n).ker = HE7 h2 n := restrictNormalHom_ker (KE7 h2 n)

/-- **`G_S ⧸ H_n ≃* Gal(K_n/ℚ)`**, induced by restriction. -/
def quotEquivGal : GS S ⧸ HE7 h2 n ≃* (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_galResE7 h2 n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (galResE7_surjective h2 n))

theorem quotEquivGal_mk (σ : GS S) :
    quotEquivGal h2 n (QuotientGroup.mk σ) = galResE7 h2 n σ := rfl

theorem card_galKE7 : Nat.card (KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) = 2 ^ n := by
  rw [IsGalois.card_aut_eq_finrank, finrank_KE7]

/-- **`[G_S : H_n] = 2^n`.** -/
theorem card_quot_HE7 : Nat.card (GS S ⧸ HE7 h2 n) = 2 ^ n := by
  rw [Nat.card_congr (quotEquivGal h2 n).toEquiv, card_galKE7]

/-- Elements of `G_S` commute on `L_m` (its Galois group is abelian). -/
theorem comm_on_LE7 (m : ℕ) (σ τ : GS S) {x : KS S} (hx : x ∈ LE7 h2 m) :
    σ (τ x) = τ (σ x) := by
  have := normal_LE7 h2 m
  have := isCyclotomic_LE7 h2 m
  have := IsCyclotomicExtension.isAbelianGalois {2 ^ m} ℚ (LE7 h2 m)
  have hc : (AlgEquiv.restrictNormalHom (LE7 h2 m) σ) * (AlgEquiv.restrictNormalHom (LE7 h2 m) τ) =
      (AlgEquiv.restrictNormalHom (LE7 h2 m) τ) * (AlgEquiv.restrictNormalHom (LE7 h2 m) σ) :=
    (IsMulCommutative.is_comm (M := Gal(LE7 h2 m/ℚ))).comm _ _
  rw [← map_mul, ← map_mul] at hc
  have h1 := AlgEquiv.restrictNormal_commutes (σ * τ) (LE7 h2 m) ⟨x, hx⟩
  have h2' := AlgEquiv.restrictNormal_commutes (τ * σ) (LE7 h2 m) ⟨x, hx⟩
  change ((AlgEquiv.restrictNormalHom (LE7 h2 m) (σ * τ) ⟨x, hx⟩ : LE7 h2 m) : KS S) =
    (σ * τ) x at h1
  change ((AlgEquiv.restrictNormalHom (LE7 h2 m) (τ * σ) ⟨x, hx⟩ : LE7 h2 m) : KS S) =
    (τ * σ) x at h2'
  rw [hc, h2'] at h1
  exact h1.symm

/-- **`Gal(K_n/ℚ)` is commutative.** -/
theorem galKE7_comm (a b : KE7 h2 n ≃ₐ[ℚ] KE7 h2 n) : a * b = b * a := by
  obtain ⟨σ, rfl⟩ := galResE7_surjective h2 n a
  obtain ⟨τ, rfl⟩ := galResE7_surjective h2 n b
  rw [← map_mul, ← map_mul]
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  rw [coe_galResE7_apply, coe_galResE7_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  exact comm_on_LE7 h2 (n + 2) σ τ ((KE7_le_LE7 h2 n) x.2)

end Gal

/-! ### The real units `w = ζ + ζ⁻¹` and `u = 1 + ζ + ζ⁻¹` -/

/-- `w_m = ζ_{2^m} + ζ_{2^m}⁻¹`. -/
def wE7 (m : ℕ) : KS S := zetaE7 h2 m + (zetaE7 h2 m)⁻¹

/-- `u_m = 1 + ζ_{2^m} + ζ_{2^m}⁻¹`. -/
def uE7 (m : ℕ) : KS S := 1 + wE7 h2 m

theorem wE7_succ_sq (m : ℕ) : wE7 h2 (m + 1) ^ 2 = wE7 h2 m + 2 := by
  have hz := zetaE7_ne_zero h2 (m + 1)
  rw [wE7, wE7, ← zetaE7_succ_sq h2 m]
  field_simp
  ring

theorem wE7_two : wE7 h2 2 = 0 := by
  have hz := zetaE7_ne_zero h2 2
  have h4 : zetaE7 h2 2 ^ 2 = -1 := by
    rw [zetaE7_succ_sq h2 1]
    exact (zetaE7_isPrimitiveRoot h2 1).eq_neg_one_of_two_right
  rw [wE7]
  field_simp
  linear_combination h4

theorem wE7_mem_LE7 (m : ℕ) : wE7 h2 m ∈ LE7 h2 m :=
  add_mem (zetaE7_mem_LE7 h2 m) (inv_mem (zetaE7_mem_LE7 h2 m))

theorem conjE7_wE7 (m : ℕ) : conjE7 S (wE7 h2 m) = wE7 h2 m := by
  rw [wE7, map_add, map_inv₀, conjE7_zetaE7, inv_inv, add_comm]

theorem wE7_mem_KE7 (n : ℕ) : wE7 h2 (n + 2) ∈ KE7 h2 n :=
  (mem_KE7 h2).2 ⟨wE7_mem_LE7 h2 (n + 2), conjE7_wE7 h2 (n + 2)⟩

theorem uE7_mem_KE7 (n : ℕ) : uE7 h2 (n + 2) ∈ KE7 h2 n :=
  add_mem (one_mem _) (wE7_mem_KE7 h2 n)

end Fields

end ZInQ.Manuscript.RC.Even.E7

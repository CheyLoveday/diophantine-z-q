import Mathlib

/-!
# A common principal open of two affine models

Two finite-type subalgebras of a common fraction field agree after localizing
each at a nonzero element. The isomorphism respects the base algebra.
-/

open scoped BigOperators nonZeroDivisors

namespace ZInQ.HeightModelM

section

variable {A F : Type*} [CommRing A] [Field F] [Algebra A F]

private noncomputable def awayInField (B : Subalgebra A F) (b : B) (hb : b ≠ 0) :
    Localization.Away b →ₐ[A] F :=
  IsLocalization.Away.liftAlgHom b (f := B.val)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff B.val Subtype.val_injective).2 hb))

@[simp] private theorem awayInField_algebraMap (B : Subalgebra A F) (b : B) (hb : b ≠ 0)
    (y : B) : awayInField B b hb (algebraMap B (Localization.Away b) y) = (y : F) := by
  simp [awayInField]

private theorem awayInField_injective (B : Subalgebra A F) (b : B) (hb : b ≠ 0) :
    Function.Injective (awayInField B b hb) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers b)
    (awayInField B b hb).toRingHom).2
  intro x y
  change algebraMap B (Localization.Away b) x = algebraMap B (Localization.Away b) y ↔
    awayInField B b hb (algebraMap B (Localization.Away b) x) =
      awayInField B b hb (algebraMap B (Localization.Away b) y)
  rw [awayInField_algebraMap, awayInField_algebraMap]
  have hinj : Function.Injective (algebraMap B (Localization.Away b)) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_ne_zero.2 hb))
  exact ⟨fun h => congrArg Subtype.val (hinj h),
    fun h => congrArg (algebraMap B (Localization.Away b)) (Subtype.ext h)⟩

private theorem mem_awayInField_iff (B : Subalgebra A F) (b : B) (hb : b ≠ 0) {z : F} :
    z ∈ (awayInField B b hb).range ↔ ∃ (n : ℕ) (y : B), z * (b : F) ^ n = (y : F) := by
  let u := awayInField B b hb
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj b r
    exact ⟨n, y, by simpa [u] using congrArg u hy⟩
  · rintro ⟨n, y, hy⟩
    let t : Localization.Away b := IsLocalization.Away.invSelf b
    have ht : (b : F) * u t = 1 := by
      have ht' := congrArg u (IsLocalization.Away.mul_invSelf (S := Localization.Away b) b)
      change u (algebraMap B (Localization.Away b) b * t) = u 1 at ht'
      rw [map_mul, map_one, show u (algebraMap B (Localization.Away b) b) = (b : F) by
        exact awayInField_algebraMap B b hb b] at ht'
      exact ht'
    refine ⟨algebraMap B (Localization.Away b) y * t ^ n, ?_⟩
    change u (algebraMap B (Localization.Away b) y * t ^ n) = z
    rw [map_mul, map_pow, show u (algebraMap B (Localization.Away b) y) = (y : F) by simp [u],
      ← hy, mul_assoc, ← mul_pow, ht, one_pow, mul_one]

private theorem le_awayInField (B : Subalgebra A F) (b : B) (hb : b ≠ 0) :
    B ≤ (awayInField B b hb).range :=
  fun z hz => (mem_awayInField_iff B b hb).2 ⟨0, ⟨z, hz⟩, by simp⟩

private theorem awayInField_le (B C : Subalgebra A F) (b : B) (hb : b ≠ 0) (hBC : B ≤ C)
    (hinv : (b : F)⁻¹ ∈ C) : (awayInField B b hb).range ≤ C := by
  intro z hz
  obtain ⟨n, y, hy⟩ := (mem_awayInField_iff B b hb).1 hz
  have hbF : (b : F) ≠ 0 := (map_ne_zero_iff B.val Subtype.val_injective).2 hb
  have eq : z = (y : F) * ((b : F)⁻¹) ^ n := by
    rw [← hy, mul_assoc, ← mul_pow, mul_inv_cancel₀ hbF, one_pow, mul_one]
  rw [eq]
  exact mul_mem (hBC y.property) (pow_mem hinv _)

private theorem inv_mem_awayInField_mul (B : Subalgebra A F) (b c : B) (hb : b ≠ 0)
    (hc : c ≠ 0) : (b : F)⁻¹ ∈ (awayInField B (b * c) (mul_ne_zero hb hc)).range := by
  apply (mem_awayInField_iff B (b * c) (mul_ne_zero hb hc)).2
  refine ⟨1, c, ?_⟩
  have hbF : (b : F) ≠ 0 := (map_ne_zero_iff B.val Subtype.val_injective).2 hb
  change (b : F)⁻¹ * ((b : F) * (c : F)) ^ 1 = (c : F)
  rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hbF, one_mul]

private theorem exists_le_awayInField (B C : Subalgebra A F) [IsFractionRing B F]
    [Algebra.FiniteType A C] : ∃ (b : B) (hb : b ≠ 0), C ≤ (awayInField B b hb).range := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A C).out
  have hden (x : s) : ∃ (y d : B), d ≠ 0 ∧ (x.val : F) * (d : F) = (y : F) := by
    obtain ⟨y, d, hd, heq⟩ := IsFractionRing.div_surjective B (x.val : F)
    exact ⟨y, d, nonZeroDivisors.ne_zero hd, (div_eq_iff
      ((map_ne_zero_iff B.val Subtype.val_injective).2 (nonZeroDivisors.ne_zero hd))).1 heq |>.symm⟩
  choose y d hd hdEq using hden
  let b : B := ∏ x : s, d x
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hd x
  let H := (awayInField B b hb).range
  have hgen : Algebra.adjoin A (s : Set C) ≤ H.comap C.val := by
    apply Algebra.adjoin_le
    intro x hx
    let i : s := ⟨x, hx⟩
    obtain ⟨v, hv⟩ : d i ∣ b := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    change (x : F) ∈ H
    refine (mem_awayInField_iff B b hb).2 ⟨1, y i * v, ?_⟩
    rw [pow_one, hv]
    change (x : F) * ((d i : F) * (v : F)) = (y i : F) * (v : F)
    rw [← mul_assoc, hdEq i]
  refine ⟨b, hb, fun z hz => ?_⟩
  have hz' : (⟨z, hz⟩ : C) ∈ Algebra.adjoin A (s : Set C) := by rw [hs]; trivial
  exact hgen hz'

private theorem awayInField_le_of_cross_denominators (B C : Subalgebra A F)
    {b x : B} {c y : C} (hb : b ≠ 0) (hx : x ≠ 0) (hc : c ≠ 0) (hy : y ≠ 0)
    (hBC : B ≤ (awayInField C c hc).range) {m n : ℕ}
    (hxEq : (c : F) * (b : F) ^ m = (x : F))
    (hyEq : (b : F) * (c : F) ^ n = (y : F)) :
    (awayInField B (b * x) (mul_ne_zero hb hx)).range ≤
      (awayInField C (c * y) (mul_ne_zero hc hy)).range := by
  let H := (awayInField C (c * y) (mul_ne_zero hc hy)).range
  have hC : C ≤ H := le_awayInField C _ _
  have hcInv : (c : F)⁻¹ ∈ H := inv_mem_awayInField_mul C c y hc hy
  have hyInv : (y : F)⁻¹ ∈ H := by
    refine (mem_awayInField_iff C (c * y) (mul_ne_zero hc hy)).2 ⟨1, c, ?_⟩
    have hyF : (y : F) ≠ 0 := (map_ne_zero_iff C.val Subtype.val_injective).2 hy
    change (y : F)⁻¹ * ((c : F) * (y : F)) ^ 1 = (c : F)
    rw [pow_one, mul_comm (c : F) (y : F), ← mul_assoc, inv_mul_cancel₀ hyF, one_mul]
  have hbInv : (b : F)⁻¹ ∈ H := by
    have hcF : (c : F) ≠ 0 := (map_ne_zero_iff C.val Subtype.val_injective).2 hc
    have hEq : (b : F)⁻¹ = (c : F) ^ n * (y : F)⁻¹ := by
      rw [← hyEq, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hcF), one_mul]
    rw [hEq]
    exact mul_mem (pow_mem (hC c.property) _) hyInv
  have hB : B ≤ H := hBC.trans (awayInField_le C H c hc hC hcInv)
  apply awayInField_le B H _ (mul_ne_zero hb hx) hB
  change ((b : F) * (x : F))⁻¹ ∈ H
  rw [← hxEq, mul_inv_rev, mul_inv_rev, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hbInv _) hcInv) hbInv

/-- Finite-type affine models of the same fraction field have a common
principal open over the base ring. -/
theorem exists_common_away (B C : Subalgebra A F) [IsFractionRing B F] [IsFractionRing C F]
    [Algebra.FiniteType A B] [Algebra.FiniteType A C] :
    ∃ (b : B) (c : C), b ≠ 0 ∧ c ≠ 0 ∧
      Nonempty (Localization.Away b ≃ₐ[A] Localization.Away c) := by
  obtain ⟨b, hb, hCB⟩ := exists_le_awayInField B C
  obtain ⟨c, hc, hBC⟩ := exists_le_awayInField C B
  obtain ⟨m, x, hxEq⟩ := (mem_awayInField_iff B b hb).1 (hCB c.property)
  obtain ⟨n, y, hyEq⟩ := (mem_awayInField_iff C c hc).1 (hBC b.property)
  have hx : x ≠ 0 := fun h => (mul_ne_zero ((map_ne_zero_iff C.val Subtype.val_injective).2 hc)
    (pow_ne_zero _ ((map_ne_zero_iff B.val Subtype.val_injective).2 hb))) (hxEq.trans (by simp [h]))
  have hy : y ≠ 0 := fun h => (mul_ne_zero ((map_ne_zero_iff B.val Subtype.val_injective).2 hb)
    (pow_ne_zero _ ((map_ne_zero_iff C.val Subtype.val_injective).2 hc))) (hyEq.trans (by simp [h]))
  let ψ := awayInField B (b * x) (mul_ne_zero hb hx)
  let φ := awayInField C (c * y) (mul_ne_zero hc hy)
  have hRange : ψ.range = φ.range := le_antisymm
    (awayInField_le_of_cross_denominators B C hb hx hc hy hBC hxEq hyEq)
    (awayInField_le_of_cross_denominators C B hc hy hb hx hCB hyEq hxEq)
  exact ⟨b * x, c * y, mul_ne_zero hb hx, mul_ne_zero hc hy,
    ⟨(AlgEquiv.ofInjective ψ (awayInField_injective B _ _)).trans
      ((Subalgebra.equivOfEq _ _ hRange).trans
        (AlgEquiv.ofInjective φ (awayInField_injective C _ _)).symm)⟩⟩

end

end ZInQ.HeightModelM

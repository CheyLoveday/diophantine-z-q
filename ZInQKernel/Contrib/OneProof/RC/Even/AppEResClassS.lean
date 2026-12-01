import ZInQKernel.Contrib.OneProof.RC.Even.AppEResLeaves
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# E7, `Cl_S(K_n)` has odd order (from Weber)

The ring `O_{K_n,S_n}` of `S_n`-integers of `K_n` is the localization of `𝓞 K_n` at the powers of
`N_S` (`isLocalization_integer`): `N_S` is invertible off `S_n`, and every `S_n`-integer becomes
integral after multiplication by a power of `N_S` (`exists_NS_pow_mul_mem`). Hence it is a Dedekind
domain, every ideal of it is extended from `𝓞 K_n`, and `Cl(K_n) → Cl_S(K_n)` is onto
(`classGroupMap_surjective`). With Weber's theorem (`2 ∤ h(K_n)`), `Cl_S(K_n)` is a finite group of
odd order (`not_two_dvd_card_ClS`), so it has no `2`-torsion and is `2`-divisible.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain

attribute [local instance] numberField_KE7

set_option synthInstance.maxHeartbeats 400000

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- The `𝓞 K_n`-algebra structure of the `S_n`-integers. -/
abbrev algInteger : Algebra (𝓞 (KE7 h2 n)) ((SnE7 h2 n).integer (KE7 h2 n)) :=
  Subalgebra.algebra _

attribute [local instance] algInteger

/-- `N_S` as an element of `𝓞 K_n`. -/
abbrev NSO : 𝓞 (KE7 h2 n) := ((NS S : ℕ) : 𝓞 (KE7 h2 n))

theorem NSO_ne_zero : NSO h2 n ≠ 0 := Nat.cast_ne_zero.2 (NS_pos S).ne'

theorem coe_NSO_pow_mem_integer_inv (k : ℕ) :
    ((((NS S : ℕ) : KE7 h2 n) ^ k)⁻¹ : KE7 h2 n) ∈ (SnE7 h2 n).integer (KE7 h2 n) := by
  intro v hv
  rw [map_inv₀, map_pow, valuation_NS_eq_one h2 n hv, one_pow, inv_one]

/-- **`O_{K_n,S_n} = 𝓞 K_n[1/N_S]`.** -/
theorem isLocalization_integer :
    IsLocalization (Submonoid.powers (NSO h2 n)) ((SnE7 h2 n).integer (KE7 h2 n)) where
  map_units := by
    rintro ⟨_, k, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, coe_NSO_pow_mem_integer_inv h2 n k⟩, Subtype.ext ?_⟩
    change algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n) (NSO h2 n ^ k) *
      (((NS S : ℕ) : KE7 h2 n) ^ k)⁻¹ = 1
    rw [map_pow, map_natCast]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NS_pos S).ne'))
  surj z := by
    obtain ⟨k, r, hr⟩ := exists_NS_pow_mul_mem h2 n (y := (z : KE7 h2 n)) fun v hv => z.2 v hv
    refine ⟨⟨r, ⟨NSO h2 n ^ k, k, rfl⟩⟩, Subtype.ext ?_⟩
    change (z : KE7 h2 n) * algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n) (NSO h2 n ^ k) =
      algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n) r
    rw [hr, map_pow, map_natCast, mul_comm]
  exists_of_eq {x y} h := by
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    change algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n) x = algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n) y
      at h'
    rw [IsFractionRing.injective (𝓞 (KE7 h2 n)) (KE7 h2 n) h']

theorem isDedekindDomain_integer : IsDedekindDomain ((SnE7 h2 n).integer (KE7 h2 n)) := by
  have := isLocalization_integer h2 n
  exact IsLocalization.isDedekindDomain (𝓞 (KE7 h2 n))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (NSO_ne_zero h2 n)) _

theorem algebraMap_integer_injective :
    Function.Injective (algebraMap (𝓞 (KE7 h2 n)) ((SnE7 h2 n).integer (KE7 h2 n))) := by
  intro x y h
  have h' := congrArg Subtype.val h
  exact IsFractionRing.injective (𝓞 (KE7 h2 n)) (KE7 h2 n) h'

/-- `Cl(K_n) → Cl_S(K_n)`. -/
def classGroupMap : ClassGroup (𝓞 (KE7 h2 n)) →* ClS h2 n :=
  ClassGroup.map (algebraMap (𝓞 (KE7 h2 n)) ((SnE7 h2 n).integer (KE7 h2 n)))
    (algebraMap_integer_injective h2 n)

set_option maxHeartbeats 800000 in
/-- **`Cl(K_n) → Cl_S(K_n)` is onto.** -/
theorem classGroupMap_surjective : Function.Surjective (classGroupMap h2 n) := by
  have := isLocalization_integer h2 n
  have := isDedekindDomain_integer h2 n
  intro c
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  have hmap : (J.1.comap (algebraMap (𝓞 (KE7 h2 n)) ((SnE7 h2 n).integer (KE7 h2 n)))).map
      (algebraMap (𝓞 (KE7 h2 n)) ((SnE7 h2 n).integer (KE7 h2 n))) = J.1 :=
    IsLocalization.map_under (Submonoid.powers (NSO h2 n)) _ J.1
  have hI : J.1.comap (algebraMap (𝓞 (KE7 h2 n)) ((SnE7 h2 n).integer (KE7 h2 n))) ∈
      nonZeroDivisors (Ideal (𝓞 (KE7 h2 n))) := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    apply mem_nonZeroDivisors_iff_ne_zero.1 J.2
    rw [← hmap, h0]
    exact Ideal.map_bot
  refine ⟨ClassGroup.mk0 ⟨_, hI⟩, ?_⟩
  rw [classGroupMap, ClassGroup.map_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext hmap)

/-- **`Cl_S(K_n)` is finite of odd order** (given Weber). -/
theorem not_two_dvd_card_ClS (hW : WeberE7 h2) : Finite (ClS h2 n) ∧ ¬ 2 ∣ Nat.card (ClS h2 n) := by
  have hfin : Finite (ClS h2 n) := Finite.of_surjective _ (classGroupMap_surjective h2 n)
  refine ⟨hfin, fun hdvd => hW n ?_⟩
  have hd := Subgroup.card_dvd_of_surjective (classGroupMap_surjective h2 n)
  rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
  exact dvd_trans hdvd hd

/-- In a finite group of odd order, `x² = 1` forces `x = 1`. -/
theorem eq_one_of_sq_eq_one_of_odd {G : Type*} [Group G] [Finite G] (hodd : ¬ 2 ∣ Nat.card G)
    {x : G} (hx : x ^ 2 = 1) : x = 1 := by
  have h1 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx
  have h2' : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
  have h3 : orderOf x ≠ 2 := fun h => hodd (h ▸ h2')
  rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
  · exact orderOf_eq_one_iff.1 h
  · exact absurd h h3

/-- In a finite group of odd order, every element is a square. -/
theorem exists_sq_eq_of_odd {G : Type*} [Group G] [Finite G] (hodd : ¬ 2 ∣ Nat.card G) (x : G) :
    ∃ y : G, y ^ 2 = x := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.card G = 2 * m + 1 := ⟨Nat.card G / 2, by omega⟩
  refine ⟨x ^ (m + 1), ?_⟩
  rw [← pow_mul, show (m + 1) * 2 = Nat.card G + 1 by omega, pow_add, pow_card_eq_one', one_mul,
    pow_one]

end ZInQ.Manuscript.RC.Even.E7

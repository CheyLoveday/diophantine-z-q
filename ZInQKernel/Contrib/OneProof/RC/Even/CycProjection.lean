import Mathlib.Data.ZMod.Units
import ZInQKernel.Contrib.OneProof.RC.Even.CycFrobenius

/-!
# Theorem 5.3, Lane RC11-even: the projection `(ℤ/2^{n+2})^× → Γ_n` as a group homomorphism

`Γ_n` is written as `Multiplicative (ZMod (2^n))`, identified with
`(ℤ/2^{n+2})^× / {±1} ≅ ⟨5⟩` by `a ↦ 5^a` (`CycFrobenius.lean`). This file defines the projection
`cycProjHom n : (ℤ/2^{n+2})^× →* Γ_n` and proves its characterization. Composed with a cyclotomic
character `G →* (ℤ/2^{n+2})^×` (for instance `IsPrimitiveRoot.autToPow`), it gives the map
`γ : G → Γ_n` through which `G` acts on the coefficient `P_n = ℤ/2ⁿ[Γ_n]` by inverse deck
transformations, `g • x = [γ g]⁻¹ x` (tex 6842–6843).

All proved, from elementary arithmetic:

* `cycProj n u := cycFrob u.val n`, and `cycProj_spec`: `5^{cycProj n u} = ε u` with `ε = ±1`,
  the defining property of the projection;
* `cycProj_unique`: any `e` with `5^e = ε u`, `ε = ±1`, equals `cycProj n u`;
* `cycProjHom`: `cycProj` is a group homomorphism.
-/

namespace ZInQ.Manuscript.RC.Even

theorem odd_val_of_isUnit {m : ℕ} (hm : 2 ∣ m) (u : (ZMod m)ˣ) : Odd ((u : ZMod m).val : ℤ) := by
  have hcop : Nat.Coprime (u : ZMod m).val m := ZMod.val_coe_unit_coprime u
  rcases Nat.even_or_odd (u : ZMod m).val with he | ho
  · exfalso
    have h2 : 2 ∣ Nat.gcd (u : ZMod m).val m := Nat.dvd_gcd (even_iff_two_dvd.mp he) hm
    rw [hcop] at h2
    exact absurd h2 (by norm_num)
  · exact_mod_cast ho

theorem two_dvd_two_pow_add_two (n : ℕ) : 2 ∣ 2 ^ (n + 2) := dvd_pow_self 2 (by omega)

/-- **The projection `(ℤ/2^{n+2})^× → Γ_n`.** -/
noncomputable def cycProj (n : ℕ) (u : (ZMod (2 ^ (n + 2)))ˣ) : Multiplicative (ZMod (2 ^ n)) :=
  cycFrob ((u : ZMod (2 ^ (n + 2))).val : ℤ) (odd_val_of_isUnit (two_dvd_two_pow_add_two n) u) n

/-- **The defining property** (PROVED): `5^{cycProj n u} = ε u` for a sign `ε = ±1`. -/
theorem cycProj_spec (n : ℕ) (u : (ZMod (2 ^ (n + 2)))ˣ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (5 : ZMod (2 ^ (n + 2))) ^ (Multiplicative.toAdd (cycProj n u)).val =
        (ε : ZMod (2 ^ (n + 2))) * (u : ZMod (2 ^ (n + 2))) := by
  refine ⟨cycSign ((u : ZMod (2 ^ (n + 2))).val : ℤ), ?_, ?_⟩
  · unfold cycSign
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [cycProj, cycFrob_spec]
    push_cast
    rw [ZMod.natCast_zmod_val]

/-- `5^a ≠ -5^b` modulo `2^{n+2}` (`5 ≡ 1` but `-1 ≡ 3` modulo `4`). -/
theorem five_pow_ne_neg_five_pow (n a b : ℕ) :
    (5 : ZMod (2 ^ (n + 2))) ^ a ≠ -(5 : ZMod (2 ^ (n + 2))) ^ b := by
  intro h
  have h4 : (4 : ℕ) ∣ 2 ^ (n + 2) := by
    rw [pow_add]
    exact Dvd.intro_left _ rfl
  have hc := congrArg (ZMod.castHom h4 (ZMod 4)) h
  rw [map_neg, map_pow, map_pow, map_ofNat] at hc
  have h5 : (5 : ZMod 4) = 1 := by decide
  rw [h5, one_pow, one_pow] at hc
  exact absurd hc (by decide)

/-- `2^{n+2} ∣ 5^x - 5^y` with `y ≤ x` implies `2^n ∣ x - y`. -/
theorem two_pow_dvd_sub_of_five_pow {n x y : ℕ} (hyx : y ≤ x)
    (h : (2 : ℤ) ^ (n + 2) ∣ 5 ^ x - 5 ^ y) : 2 ^ n ∣ x - y := by
  have e : (5 : ℤ) ^ x - 5 ^ y = 5 ^ y * (5 ^ (x - y) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hyx, mul_one]
  rw [e] at h
  have hcop : IsCoprime ((2 : ℤ) ^ (n + 2)) (5 ^ y) :=
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  exact two_pow_dvd_of_five_pow (hcop.dvd_of_dvd_mul_left h)

/-- `5^a = 5^b` in `ℤ/2^{n+2}` with `a, b < 2^n` forces `a = b`. -/
theorem five_pow_injective {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : (5 : ZMod (2 ^ (n + 2))) ^ a = 5 ^ b) : a = b := by
  have hd : (2 : ℤ) ^ (n + 2) ∣ 5 ^ a - 5 ^ b := by
    have h0 : (((5 : ℤ) ^ a - 5 ^ b : ℤ) : ZMod (2 ^ (n + 2))) = 0 := by
      push_cast
      rw [h, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact_mod_cast h0
  rcases le_total b a with hle | hle
  · have h1 := two_pow_dvd_sub_of_five_pow hle hd
    have h2 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  · have hd' : (2 : ℤ) ^ (n + 2) ∣ 5 ^ b - 5 ^ a := by
      have := (dvd_neg).mpr hd
      rwa [neg_sub] at this
    have h1 := two_pow_dvd_sub_of_five_pow hle hd'
    have h2 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega

/-- **Uniqueness** (PROVED): if `5^e = ε u` with `ε = ±1` then `e = cycProj n u`. -/
theorem cycProj_unique {n : ℕ} {u : (ZMod (2 ^ (n + 2)))ˣ} {e : Multiplicative (ZMod (2 ^ n))}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (he : (5 : ZMod (2 ^ (n + 2))) ^ (Multiplicative.toAdd e).val =
      (ε : ZMod (2 ^ (n + 2))) * (u : ZMod (2 ^ (n + 2)))) : e = cycProj n u := by
  obtain ⟨ε', hε', h'⟩ := cycProj_spec n u
  set c := cycProj n u
  have hlt : ∀ x : Multiplicative (ZMod (2 ^ n)), (Multiplicative.toAdd x).val < 2 ^ n :=
    fun x => ZMod.val_lt _
  have hinj : (Multiplicative.toAdd e).val = (Multiplicative.toAdd c).val → e = c := fun h =>
    Multiplicative.toAdd.injective (ZMod.val_injective _ h)
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · apply hinj
    apply five_pow_injective (hlt e) (hlt c)
    rw [he, h']
  · exfalso
    apply five_pow_ne_neg_five_pow n (Multiplicative.toAdd e).val (Multiplicative.toAdd c).val
    rw [he, h']
    push_cast
    ring
  · exfalso
    apply five_pow_ne_neg_five_pow n (Multiplicative.toAdd c).val (Multiplicative.toAdd e).val
    rw [he, h']
    push_cast
    ring
  · apply hinj
    apply five_pow_injective (hlt e) (hlt c)
    rw [he, h']

/-- `5^{k mod 2^n} = 5^k` in `ℤ/2^{n+2}`. -/
theorem five_pow_mod (n k : ℕ) : (5 : ZMod (2 ^ (n + 2))) ^ (k % 2 ^ n) = 5 ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k (2 ^ n), pow_add, pow_mul, five_pow_two_pow, one_pow,
    mul_one]

/-- **The projection is a group homomorphism** (PROVED). -/
noncomputable def cycProjHom (n : ℕ) : (ZMod (2 ^ (n + 2)))ˣ →* Multiplicative (ZMod (2 ^ n)) where
  toFun := cycProj n
  map_one' := by
    symm
    apply cycProj_unique (ε := 1) (Or.inl rfl)
    simp
  map_mul' u v := by
    symm
    obtain ⟨ε, hε, hu⟩ := cycProj_spec n u
    obtain ⟨ε', hε', hv⟩ := cycProj_spec n v
    apply cycProj_unique (ε := ε * ε')
    · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
    · set x := cycProj n u
      set y := cycProj n v
      have hval : (Multiplicative.toAdd (x * y)).val =
          ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % 2 ^ n := by
        rw [toAdd_mul, ZMod.val_add]
      calc (5 : ZMod (2 ^ (n + 2))) ^ (Multiplicative.toAdd (x * y)).val
          = 5 ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) :=
            (congrArg (fun k => (5 : ZMod (2 ^ (n + 2))) ^ k) hval).trans (five_pow_mod n _)
        _ = 5 ^ (Multiplicative.toAdd x).val * 5 ^ (Multiplicative.toAdd y).val := pow_add _ _ _
        _ = ((ε : ZMod (2 ^ (n + 2))) * u) * ((ε' : ZMod (2 ^ (n + 2))) * v) := by rw [hu, hv]
        _ = ((ε * ε' : ℤ) : ZMod (2 ^ (n + 2))) * ((u * v : (ZMod (2 ^ (n + 2)))ˣ) :
              ZMod (2 ^ (n + 2))) := by
            push_cast
            ring

theorem cycProjHom_apply (n : ℕ) (u : (ZMod (2 ^ (n + 2)))ˣ) : cycProjHom n u = cycProj n u :=
  rfl

end ZInQ.Manuscript.RC.Even

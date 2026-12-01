import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCharEmb
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# App E control step, character bookkeeping (E2): `ψ(q) = (h/q)`

Let `s ∈ ℚ(ζ_D)` be a nonzero square root of `h ∈ ℤ`, and let `q` be an odd prime with `q ∤ D` and `q ∤ h`.
The automorphism `σ_q = cycSigma D (q mod D)`, `ζ_D ↦ ζ_D^q`, acts on `s` by the Legendre symbol:
`cycQuadChar D s hs h hs2 (q mod D) = (h/q)` (`cycQuadChar_unitOfCoprime_eq_legendreSym`, PROVED).

Proof (classical, all steps PROVED here):
* Frobenius congruence `ctrlChar_frob_congr`: for every ring map `σ` with `σ z = z^q`, every `x ∈ ℤ[z]` satisfies
  `σ x = x^q + q y` with `y ∈ ℤ[z]` (induction on `ℤ[z]`, Fermat for integers, `exists_add_pow_prime_eq`);
* `s` is integral over `ℤ` (`s² = h`), and `ℤ[ζ_D]` is the integral closure of `ℤ` in `ℚ(ζ_D)` (Mathlib,
  `IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton`), so `s ∈ ℤ[ζ_D]`;
* Euler's criterion (Mathlib, `legendreSym.eq_pow`): `h^{(q-1)/2} = (h/q) + q k`, so
  `s^q = s · h^{(q-1)/2} = (h/q) s + q k s`;
* with `σ_q s = ε s`, `ε = cycQuadChar(q) = ±1`: `(ε − (h/q)) s = q z`, `z` integral. If `ε ≠ (h/q)`, squaring gives
  `4h = q² z²`, so `4h/q²` is a rational algebraic integer, hence an integer, and `q ∣ 4h`: impossible.

No hypothesis is introduced.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Polynomial

/-! ## Fermat and the Frobenius congruence -/

/-- **Fermat**: `r = r^q + q m` for some integer `m` (PROVED, `ZMod.pow_card`). -/
theorem ctrlChar_fermat (q : ℕ) [Fact q.Prime] (r : ℤ) : ∃ m : ℤ, r = r ^ q + q * m := by
  have h : ((r : ZMod q)) = ((r ^ q : ℤ) : ZMod q) := by
    push_cast
    exact (ZMod.pow_card (r : ZMod q)).symm
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r (r ^ q) q).mp h
  exact ⟨-m, by linear_combination -hm⟩

/-- **Frobenius congruence on `ℤ[z]`** (PROVED): if a ring map `σ` sends `z` to `z^q` (`q` prime), then every
`x ∈ ℤ[z]` satisfies `σ x = x^q + q y` for some `y ∈ ℤ[z]`. -/
theorem ctrlChar_frob_congr {K : Type u} [CommRing K] (q : ℕ) [hq : Fact q.Prime] (σ : K →+* K)
    (z : K) (hσ : σ z = z ^ q) {x : K} (hx : x ∈ Algebra.adjoin ℤ ({z} : Set K)) :
    ∃ y ∈ Algebra.adjoin ℤ ({z} : Set K), σ x = x ^ q + q * y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, zero_mem _, by rw [hσ, mul_zero, add_zero]⟩
  | algebraMap r =>
    obtain ⟨m, hm⟩ := ctrlChar_fermat q r
    refine ⟨(m : K), intCast_mem _ m, ?_⟩
    rw [eq_intCast (algebraMap ℤ K) r, map_intCast]
    have h2 := congrArg (Int.cast : ℤ → K) hm
    push_cast at h2
    exact h2
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha, hxa⟩ := ihx
    obtain ⟨b, hb, hyb⟩ := ihy
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hq.out
      (⟨x, hx⟩ : Algebra.adjoin ℤ ({z} : Set K)) (⟨y, hy⟩ : Algebra.adjoin ℤ ({z} : Set K))
    have hr' := congrArg Subtype.val hr
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_mul] at hr'
    have hqc : ((q : Algebra.adjoin ℤ ({z} : Set K)) : K) = (q : K) :=
      map_natCast (Algebra.adjoin ℤ ({z} : Set K)).val q
    rw [hqc] at hr'
    refine ⟨a + b - x * y * (r : K), ?_, ?_⟩
    · exact sub_mem (add_mem ha hb) (mul_mem (mul_mem hx hy) r.2)
    · rw [map_add, hxa, hyb, hr']
      ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha, hxa⟩ := ihx
    obtain ⟨b, hb, hyb⟩ := ihy
    refine ⟨a * y ^ q + x ^ q * b + q * a * b, ?_, ?_⟩
    · exact add_mem (add_mem (mul_mem ha (pow_mem hy q)) (mul_mem (pow_mem hx q) hb))
        (mul_mem (mul_mem (natCast_mem _ q) ha) hb)
    · rw [map_mul, hxa, hyb]
      ring

/-! ## The value of `cycQuadChar` at a prime -/

/-- **`σ_q` acts on `√h` by the Legendre symbol** (PROVED): for an odd prime `q` with `q ∤ D`, `q ∤ h`,
`cycQuadChar D s hs h hs2 (q mod D) = (h/q)`. -/
theorem cycQuadChar_unitOfCoprime_eq_legendreSym {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ}
    (hs : s ≠ 0) {h : ℤ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ))
    {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hqD : Nat.Coprime q D) (hqh : ¬ (q : ℤ) ∣ h) :
    ((cycQuadChar D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℚˣ) : ℚ) =
      ((legendreSym q h : ℤ) : ℚ) := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  have _inst3 : IsIntegralClosure (Algebra.adjoin ℤ ({cycZeta D} : Set (CyclotomicField D ℚ))) ℤ
      (CyclotomicField D ℚ) :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ
  -- `σ_q ζ = ζ^q`
  have hσζ : cycSigma D (ZMod.unitOfCoprime q hqD) (cycZeta D) = cycZeta D ^ q := by
    rw [cycSigma_zeta, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div q D, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  -- `s² = h` in `ℚ(ζ_D)`, and `s` is integral
  have hs2' : s ^ 2 = ((h : ℤ) : CyclotomicField D ℚ) := by rw [hs2, map_intCast]
  have hsint : IsIntegral ℤ s := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hs2', ← eq_intCast (algebraMap ℤ (CyclotomicField D ℚ)) h]
    exact isIntegral_algebraMap
  -- `s ∈ ℤ[ζ_D]`
  have hsA : s ∈ Algebra.adjoin ℤ ({cycZeta D} : Set (CyclotomicField D ℚ)) := by
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff
      (A := Algebra.adjoin ℤ ({cycZeta D} : Set (CyclotomicField D ℚ)))).mp hsint
    rw [← hy]
    exact y.2
  -- Frobenius congruence for `s`
  obtain ⟨y, hyA, hy⟩ := ctrlChar_frob_congr q
    (cycSigma D (ZMod.unitOfCoprime q hqD)).toRingEquiv.toRingHom (cycZeta D) hσζ hsA
  have hy' : cycSigma D (ZMod.unitOfCoprime q hqD) s = s ^ q + q * y := hy
  have hyint : IsIntegral ℤ y := adjoin_le_integralClosure (hζ.isIntegral (NeZero.pos D)) hyA
  -- Euler's criterion
  have hhq : ((h : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    exact hqh ((ZMod.intCast_zmod_eq_zero_iff_dvd h q).mp h0)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, h ^ (q / 2) = legendreSym q h + q * k := by
    have e' : ((legendreSym q h : ℤ) : ZMod q) = ((h ^ (q / 2) : ℤ) : ZMod q) := by
      push_cast
      exact legendreSym.eq_pow q h
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp e'
    exact ⟨k, by linear_combination hk⟩
  have hodd : Odd q := hq.out.eq_two_or_odd'.resolve_left hq2
  have hsq : s ^ q = s * ((h ^ (q / 2) : ℤ) : CyclotomicField D ℚ) := by
    have hq' : 2 * (q / 2) + 1 = q := Nat.two_mul_div_two_add_one_of_odd hodd
    calc s ^ q = s ^ (2 * (q / 2) + 1) := by rw [hq']
      _ = (s ^ 2) ^ (q / 2) * s := by rw [pow_succ, pow_mul]
      _ = s * ((h ^ (q / 2) : ℤ) : CyclotomicField D ℚ) := by rw [hs2']; push_cast; ring
  have hkK : ((h ^ (q / 2) : ℤ) : CyclotomicField D ℚ) =
      ((legendreSym q h : ℤ) : CyclotomicField D ℚ) + (q : CyclotomicField D ℚ) * (k : CyclotomicField D ℚ) := by
    rw [hk]
    push_cast
    ring
  -- `σ_q s = ε s`
  have hεs : cycSigma D (ZMod.unitOfCoprime q hqD) s =
      ((((cycQuadChar D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℚˣ) : ℚ) : CyclotomicField D ℚ)) * s := by
    rcases cycSigma_sqrt_eq_or (ZMod.unitOfCoprime q hqD) hs2 with hb | hb
    · rw [ctrlChar_cycQuadChar_of_eq hs hs2 hb, hb]
      simp
    · rw [ctrlChar_cycQuadChar_of_eq_neg hs hs2 hb, hb]
      simp
  -- `(ε − (h/q)) s = q (k s + y)`
  have hkey : ((((cycQuadChar D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℚˣ) : ℚ) : CyclotomicField D ℚ) -
      ((legendreSym q h : ℤ) : CyclotomicField D ℚ)) * s =
      (q : CyclotomicField D ℚ) * ((k : CyclotomicField D ℚ) * s + y) := by
    linear_combination -hεs + hy' + hsq + s * hkK
  have hkint : IsIntegral ℤ ((k : ℤ) : CyclotomicField D ℚ) := by
    rw [← eq_intCast (algebraMap ℤ (CyclotomicField D ℚ)) k]
    exact isIntegral_algebraMap
  have hzint : IsIntegral ℤ ((k : CyclotomicField D ℚ) * s + y) := (hkint.mul hsint).add hyint
  -- conclude by contradiction
  by_contra hne
  have hsq4 : ((((cycQuadChar D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℚˣ) : ℚ)) -
      ((legendreSym q h : ℤ) : ℚ)) ^ 2 = 4 := by
    rcases ctrlChar_cycQuadChar_val hs hs2 (ZMod.unitOfCoprime q hqD) with h1 | h1 <;>
      rcases legendreSym.eq_one_or_neg_one q hhq with h2 | h2
    · exact absurd (by rw [h1, h2]; norm_num) hne
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact absurd (by rw [h1, h2]; norm_num) hne
  have hsq4K : (((((cycQuadChar D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℚˣ) : ℚ) :
      CyclotomicField D ℚ)) - ((legendreSym q h : ℤ) : CyclotomicField D ℚ)) ^ 2 = 4 := by
    have e := congrArg (Rat.cast : ℚ → CyclotomicField D ℚ) hsq4
    push_cast at e
    exact e
  have h4 : 4 * ((h : ℤ) : CyclotomicField D ℚ) =
      (q : CyclotomicField D ℚ) ^ 2 * ((k : CyclotomicField D ℚ) * s + y) ^ 2 := by
    linear_combination
      (((((cycQuadChar D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℚˣ) : ℚ) : CyclotomicField D ℚ) -
        ((legendreSym q h : ℤ) : CyclotomicField D ℚ)) * s +
        (q : CyclotomicField D ℚ) * ((k : CyclotomicField D ℚ) * s + y)) * hkey -
      ((h : ℤ) : CyclotomicField D ℚ) * hsq4K -
      ((((cycQuadChar D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℚˣ) : ℚ) : CyclotomicField D ℚ) -
        ((legendreSym q h : ℤ) : CyclotomicField D ℚ)) ^ 2 * hs2'
  have hQK : (q : CyclotomicField D ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  have hw : algebraMap ℚ (CyclotomicField D ℚ) (4 * (h : ℚ) / (q : ℚ) ^ 2) =
      ((k : CyclotomicField D ℚ) * s + y) ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_natCast, map_intCast, map_ofNat,
      div_eq_iff (pow_ne_zero 2 hQK)]
    linear_combination h4
  have hrint : IsIntegral ℤ (4 * (h : ℚ) / (q : ℚ) ^ 2) := by
    have e : IsIntegral ℤ (algebraMap ℚ (CyclotomicField D ℚ) (4 * (h : ℚ) / (q : ℚ) ^ 2)) := by
      rw [hw]
      exact hzint.pow 2
    exact isIntegral_algebraMap_iff.mp e
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrint
  have hQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  have hm' : (m : ℚ) * (q : ℚ) ^ 2 = 4 * (h : ℚ) := by
    rw [eq_intCast (algebraMap ℤ ℚ) m] at hm
    rw [hm]
    field_simp
  have hmZ : m * (q : ℤ) ^ 2 = 4 * h := by exact_mod_cast hm'
  have hdvd : (q : ℤ) ∣ 4 * h := ⟨m * q, by rw [← hmZ]; ring⟩
  rcases (Nat.prime_iff_prime_int.mp hq.out).dvd_mul.mp hdvd with h4q | hqh'
  · have h4q' : q ∣ 2 ^ 2 := by exact_mod_cast h4q
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp (hq.out.dvd_of_dvd_pow h4q'))
  · exact hqh hqh'

/-- **The `ℤˣ`-valued version**: `ψ(q mod D) = (h/q)` (PROVED). -/
theorem ctrlCharPsi_unitOfCoprime_eq_legendreSym {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ}
    (hs : s ≠ 0) {h : ℤ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ))
    {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hqD : Nat.Coprime q D) (hqh : ¬ (q : ℤ) ∣ h) :
    ((ctrlCharPsi D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD) : ℤˣ) : ℤ) = legendreSym q h := by
  have e := ctrlCharPsi_cast D s hs (h : ℚ) hs2 (ZMod.unitOfCoprime q hqD)
  rw [cycQuadChar_unitOfCoprime_eq_legendreSym hs hs2 hq2 hqD hqh] at e
  exact_mod_cast e

end ZInQ.Manuscript.RC.Even.ExpStar

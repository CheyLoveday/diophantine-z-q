import ZInQKernel.Contrib.OneProof.RC.ElkikMD.QuadraticFourier

/-!
# Fourier weights of the quadratic twist characters

For an odd squarefree integer `c`, the function `n ↦ (c/n)` on odd `n` agrees with a primitive
quadratic Dirichlet character `χ_c`: of modulus `|c|` when `c ≡ 1 (mod 4)` and of modulus
`4|c|` when `c ≡ 3 (mod 4)`. In both cases `χ_c(-1)` is the sign of `c`. The finite Fourier
transform of a primitive quadratic character divided by its modulus is the character divided by
a Gauss sum `τ` with `τ² = χ(-1) · m`. Provenance (c): finite Fourier analysis only.
-/

noncomputable section

open Complex
open scoped ZMod

namespace ZInQ.Manuscript.RC.BirchManin

/-! ## Primitive quadratic characters -/

/-- **Fourier weights of a primitive quadratic character.** The Fourier transform divided by
the modulus is `χ / τ`, where the Gauss sum `τ` satisfies `τ² = χ(-1) m`. -/
theorem primitive_quadratic_fourier {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hp : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ τ : ℂ, τ ^ 2 = χ (-1) * m ∧ ∀ a : ZMod m, (m : ℂ)⁻¹ * ZMod.dft χ a = χ a / τ := by
  set τ := gaussSum χ ZMod.stdAddChar with hτdef
  set e : ℂ := χ (-1) with hedef
  have he2 : e ^ 2 = 1 := by
    rw [hedef, ← map_pow, neg_one_sq, map_one]
  have hD : ZMod.dft (χ : ZMod m → ℂ) = fun a => (e * τ) * χ a := by
    funext a
    rw [hp.fourierTransform_eq_inv_mul_gaussSum, hquad.inv, ← neg_one_mul a, map_mul]
    ring
  have hτ : τ ^ 2 = e * m := by
    have heq := congrFun (ZMod.dft_dft (χ : ZMod m → ℂ)) 1
    rw [hD] at heq
    have hc : ZMod.dft (fun a => (e * τ) * χ a) = fun b => (e * τ) * ZMod.dft (χ : ZMod m → ℂ) b :=
      ZMod.dft_const_mul (e * τ) _
    rw [hc, hD] at heq
    simp only [map_one, mul_one, smul_eq_mul] at heq
    have h2 : (e * τ) * (e * τ) = e ^ 2 * τ ^ 2 := by ring
    rw [h2, he2, one_mul] at heq
    rw [heq, hedef]
    ring
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hτ0 : τ ≠ 0 := by
    intro hz
    rw [hz] at hτ
    have he0 : e ≠ 0 := by
      intro h0
      rw [h0] at he2
      norm_num at he2
    exact mul_ne_zero he0 hm (by simpa using hτ.symm)
  refine ⟨τ, hτ, fun a => ?_⟩
  rw [hD]
  field_simp
  linear_combination (χ a) * e * hτ + (χ a) * m * he2

/-! ## The character modulo `4M` -/

private theorem natCast_val_castHom {n k : ℕ} [NeZero n] (h : k ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod k) = ZMod.castHom h (ZMod k) a := by
  rw [ZMod.castHom_apply, ZMod.natCast_val]

private theorem jacobi_congr_nat {M : ℕ} {a b : ℕ} (h : (a : ZMod M) = (b : ZMod M)) :
    jacobiSym a M = jacobiSym b M := by
  apply jacobiSym.mod_left'
  exact (ZMod.intCast_eq_intCast_iff' (a : ℤ) (b : ℤ) M).mp (by simpa using h)

private theorem four_mul_ne_zero (M : ℕ) [NeZero M] : 4 * M ≠ 0 :=
  mul_ne_zero (by norm_num) (NeZero.ne M)

/-- The character `n ↦ χ₄(n) (n/M)` modulo `4M`, including its zero values on nonunits. -/
def kronFour (M : ℕ) [NeZero M] : DirichletCharacter ℂ (4 * M) :=
  haveI : NeZero (4 * M) := ⟨four_mul_ne_zero M⟩
  { toFun := fun a => ((ZMod.χ₄ ((a.val : ℕ) : ZMod 4) * jacobiSym a.val M : ℤ) : ℂ)
    map_one' := by
      have h4 : (((1 : ZMod (4 * M)).val : ℕ) : ZMod 4) = 1 := by
        rw [natCast_val_castHom (dvd_mul_right 4 M), map_one]
      have hM : jacobiSym ((1 : ZMod (4 * M)).val : ℕ) M = 1 := by
        rw [jacobi_congr_nat (b := 1) (by rw [natCast_val_castHom (dvd_mul_left M 4), map_one,
          Nat.cast_one]), Nat.cast_one, jacobiSym.one_left]
      rw [h4, hM, map_one, mul_one, Int.cast_one]
    map_mul' := fun a b => by
      have h4 : (((a * b).val : ℕ) : ZMod 4) = ((a.val : ℕ) : ZMod 4) * ((b.val : ℕ) : ZMod 4) := by
        simp only [natCast_val_castHom (dvd_mul_right 4 M), map_mul]
      have hM : jacobiSym ((a * b).val : ℕ) M =
          jacobiSym (a.val : ℕ) M * jacobiSym (b.val : ℕ) M := by
        rw [jacobi_congr_nat (b := a.val * b.val) (by
          simp only [natCast_val_castHom (dvd_mul_left M 4), map_mul, Nat.cast_mul]),
          Nat.cast_mul, jacobiSym.mul_left]
      rw [h4, hM, map_mul]
      push_cast
      ring
    map_nonunit' := fun a ha => by
      have hnc : ¬ a.val.Coprime (4 * M) := by
        intro hc
        exact ha (by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc)
      by_cases h4 : a.val.Coprime 4
      · have hM : ¬ a.val.Coprime M := fun hM => hnc (Nat.Coprime.mul_right h4 hM)
        have h := jacobiSym.eq_zero_iff_not_coprime (a := (a.val : ℤ)) (b := M)
        have hg : (a.val : ℤ).gcd M ≠ 1 := by simpa only [Int.gcd, Int.natAbs_natCast] using hM
        rw [h.mpr hg, mul_zero, Int.cast_zero]
      · have h2 : 2 ∣ a.val := by
          by_contra h2
          apply h4
          have : Nat.Coprime a.val 2 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
            Nat.prime_two).mpr h2))
          simpa using Nat.Coprime.pow_right 2 this
        have hz : ZMod.χ₄ ((a.val : ℕ) : ZMod 4) = 0 := by
          rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (Nat.even_iff.mp (even_iff_two_dvd.mpr h2))]
        rw [hz, zero_mul, Int.cast_zero] }

/-- `kronFour` at a natural number. -/
theorem kronFour_natCast (M : ℕ) [NeZero M] (n : ℕ) :
    kronFour M n = ((ZMod.χ₄ (n : ZMod 4) * jacobiSym n M : ℤ) : ℂ) := by
  have : NeZero (4 * M) := ⟨four_mul_ne_zero M⟩
  change ((ZMod.χ₄ (((n : ZMod (4 * M)).val : ℕ) : ZMod 4) *
    jacobiSym ((n : ZMod (4 * M)).val : ℕ) M : ℤ) : ℂ) = _
  have h4 : (((n : ZMod (4 * M)).val : ℕ) : ZMod 4) = (n : ZMod 4) := by
    rw [natCast_val_castHom (dvd_mul_right 4 M), map_natCast]
  have hM : jacobiSym (((n : ZMod (4 * M)).val : ℕ) : ℤ) M = jacobiSym (n : ℤ) M :=
    jacobi_congr_nat (by rw [natCast_val_castHom (dvd_mul_left M 4), map_natCast])
  rw [h4, hM]

/-- `kronFour` at `-1`. -/
theorem kronFour_neg_one (M : ℕ) [NeZero M] (hM : Odd M) :
    kronFour M (-1) = -((ZMod.χ₄ (M : ZMod 4) : ℤ) : ℂ) := by
  have : NeZero (4 * M) := ⟨four_mul_ne_zero M⟩
  change ((ZMod.χ₄ ((((-1 : ZMod (4 * M))).val : ℕ) : ZMod 4) *
    jacobiSym (((-1 : ZMod (4 * M))).val : ℕ) M : ℤ) : ℂ) = _
  have h4 : ((((-1 : ZMod (4 * M))).val : ℕ) : ZMod 4) = -1 := by
    rw [natCast_val_castHom (dvd_mul_right 4 M), map_neg, map_one]
  have hJ : jacobiSym ((((-1 : ZMod (4 * M))).val : ℕ) : ℤ) M = jacobiSym (-1) M := by
    apply jacobiSym.mod_left'
    have hc : (((((-1 : ZMod (4 * M))).val : ℕ) : ℤ) : ZMod M) = ((-1 : ℤ) : ZMod M) := by
      rw [Int.cast_natCast, natCast_val_castHom (dvd_mul_left M 4), map_neg, map_one]
      simp
    exact (ZMod.intCast_eq_intCast_iff' _ _ M).mp hc
  rw [h4, hJ, jacobiSym.at_neg_one hM]
  have : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  rw [this]
  push_cast
  ring

/-- At an odd squarefree `M`, `kronFour M` is primitive. For each prime of `4M`, the Chinese
remainder theorem gives a residue that is one modulo the complementary factor but on which the
character is `-1`. -/
theorem kronFour_isPrimitive {M : ℕ} [NeZero M] (hM : Odd M) (hsq : Squarefree M) :
    (kronFour M).IsPrimitive := by
  have : NeZero (4 * M) := ⟨four_mul_ne_zero M⟩
  set χ := kronFour M with hχ
  change χ.conductor = 4 * M
  obtain ⟨k, hk⟩ := χ.conductor_dvd_level
  by_contra hneq
  have hk1 : k ≠ 1 := by intro h; apply hneq; simpa [h] using hk.symm
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd hk1
  set q := χ.conductor * t with hq
  have hMprod : 4 * M = p * q := by
    rw [hk, ht, hq]
    ring
  have hqM : q ∣ 4 * M := hMprod ▸ dvd_mul_left q p
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero (four_mul_ne_zero M) hqM
  have hfac := χ.factorsThrough_conductor.mono χ (show χ.conductor ∣ q from dvd_mul_right _ _) hqM
  have hcop4M : Nat.Coprime 4 M := by
    have : Nat.Coprime 2 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (fun h => (Nat.not_even_iff_odd.mpr hM) (even_iff_two_dvd.mpr h))
    simpa using Nat.Coprime.pow_left 2 this
  -- a residue `r`, one modulo `q`, with `χ r = -1`
  obtain ⟨r, hrq, hχr⟩ : ∃ r : ℕ, (r : ZMod q) = 1 ∧ χ r = -1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hq2 : q = 2 * M := by omega
      let r := Nat.chineseRemainder hcop4M 3 1
      have hr4 : r.val % 4 = 3 := by
        have := r.property.1
        unfold Nat.ModEq at this
        simpa using this
      have hrM : r.val ≡ 1 [MOD M] := r.property.2
      have hr2 : r.val ≡ 1 [MOD 2] := by
        unfold Nat.ModEq
        omega
      have hcop2M : Nat.Coprime 2 M := Nat.Coprime.coprime_dvd_left (by norm_num) hcop4M
      have hr2M : r.val ≡ 1 [MOD 2 * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2M).mp ⟨hr2, hrM⟩
      refine ⟨r.val, ?_, ?_⟩
      · rw [hq2]
        have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr2M
        simpa using this
      · rw [hχ, kronFour_natCast]
        have h4 : ZMod.χ₄ ((r.val : ℕ) : ZMod 4) = -1 := by
          rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hJ : jacobiSym (r.val : ℤ) M = 1 := by
          have hc : ((r.val : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
            have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hrM
            simpa using this
          rw [jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ M).mp hc), jacobiSym.one_left]
        rw [h4, hJ]
        norm_num
    · -- an odd prime of `M`
      have hpM : p ∣ M := by
        have hp4 : Nat.Coprime p 4 := by
          have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
          simpa using Nat.Coprime.pow_right 2 this
        exact hp4.dvd_of_dvd_mul_left (hMprod ▸ dvd_mul_right p q)
      obtain ⟨M', hM'⟩ := hpM
      have hq4 : q = 4 * M' := by
        have : p * q = p * (4 * M') := by rw [← hMprod, hM']; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      have hpM' : Nat.Coprime p M' := hp.coprime_iff_not_dvd.mpr fun h =>
        (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (hM' ▸ by
          simpa [pow_two] using mul_dvd_mul_left p h)
      have hp4 : Nat.Coprime p 4 := by
        have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
        simpa using Nat.Coprime.pow_right 2 this
      have hp4M' : Nat.Coprime p (4 * M') := Nat.Coprime.mul_right hp4 hpM'
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p)
        (by simpa [ZMod.ringChar_zmod_n] using hp2)
      let r := Nat.chineseRemainder hp4M' a.val 1
      have hrp : ((r.val : ℕ) : ZMod p) = a := by
        have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr r.property.1
        simpa only [ZMod.natCast_zmod_val] using h
      have hrq : ((r.val : ℕ) : ZMod (4 * M')) = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr r.property.2
        simpa only [Nat.cast_one] using h
      have hr4 : ((r.val : ℕ) : ZMod 4) = 1 := by
        have h := congrArg (ZMod.castHom (dvd_mul_right 4 M') (ZMod 4)) hrq
        simpa only [map_natCast, map_one] using h
      have hrM' : jacobiSym (r.val : ℤ) M' = 1 := by
        have h := congrArg (ZMod.castHom (dvd_mul_left M' 4) (ZMod M')) hrq
        have hc : ((r.val : ℤ) : ZMod M') = ((1 : ℤ) : ZMod M') := by
          simpa only [map_natCast, map_one, Int.cast_natCast, Int.cast_one] using h
        rw [jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ M').mp hc), jacobiSym.one_left]
      have hM'0 : M' ≠ 0 := by
        rintro rfl
        exact NeZero.ne M (by simpa using hM')
      refine ⟨r.val, by rw [hq4]; exact hrq, ?_⟩
      rw [hχ, kronFour_natCast, hr4, hM', jacobiSym.mul_right' _ hp.ne_zero hM'0, hrM', mul_one,
        ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
      have : ((r.val : ℤ) : ZMod p) = a := by simpa using hrp
      rw [this, ha]
      simp
  have hrUnit : IsUnit ((r : ℕ) : ZMod (4 * M)) := by
    apply (MulChar.apply_ne_zero_iff (χ := χ)).mp
    rw [hχr]
    norm_num
  have heq : χ (r : ZMod (4 * M)) = 1 := by
    have hcop : IsCoprime (r : ℤ) (4 * M : ℕ) := isCoprime_comm.mp
      ((ZMod.coe_int_isUnit_iff_isCoprime (r : ℤ) (4 * M)).mp
        (by simpa only [Int.cast_natCast] using hrUnit))
    have hrq' : ((r : ℤ) : ZMod q) = 1 := by simpa using hrq
    rw [hfac.eq_changeLevel, ← Int.cast_natCast,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' hfac.χ₀ hfac.dvd hcop, hrq', map_one]
  rw [heq] at hχr
  norm_num at hχr

/-! ## Reciprocity in the four sign and residue cases -/

private theorem chi4_nat_one {n : ℕ} (h : n % 4 = 1) : ZMod.χ₄ (n : ZMod 4) = 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega), ite_eq_left h]

private theorem chi4_nat_three {n : ℕ} (h : n % 4 = 3) : ZMod.χ₄ (n : ZMod 4) = -1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem odd_mod_four {n : ℕ} (hn : Odd n) : n % 4 = 1 ∨ n % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hn
  omega

/-- `(M/n) = χ₄(n) (n/M)` for `M ≡ 3 (mod 4)`. -/
theorem jacobiSym_pos_three {M n : ℕ} (hM : M % 4 = 3) (hn : Odd n) :
    jacobiSym M n = ZMod.χ₄ (n : ZMod 4) * jacobiSym n M := by
  have hMo : Odd M := Nat.odd_iff.mpr (by omega)
  rcases odd_mod_four hn with h | h
  · rw [chi4_nat_one h, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four h hMo]
  · rw [chi4_nat_three h, jacobiSym.quadratic_reciprocity_three_mod_four hM h]
    ring

/-- `(-M/n) = (n/M)` for `M ≡ 3 (mod 4)`. -/
theorem jacobiSym_neg_three {M n : ℕ} (hM : M % 4 = 3) (hn : Odd n) :
    jacobiSym (-(M : ℤ)) n = jacobiSym n M := by
  rw [jacobiSym.neg _ hn, jacobiSym_pos_three hM hn, ← mul_assoc]
  rcases odd_mod_four hn with h | h
  · rw [chi4_nat_one h]; ring
  · rw [chi4_nat_three h]; ring

/-- `(-M/n) = χ₄(n) (n/M)` for `M ≡ 1 (mod 4)`. -/
theorem jacobiSym_neg_one {M n : ℕ} (hM : M % 4 = 1) (hn : Odd n) :
    jacobiSym (-(M : ℤ)) n = ZMod.χ₄ (n : ZMod 4) * jacobiSym n M := by
  rw [jacobiSym.neg _ hn, jacobiSym.quadratic_reciprocity_one_mod_four hM hn]

/-! ## The twist character of an odd squarefree integer -/

/-- A primitive quadratic Dirichlet character realizing `n ↦ (c/n)` on odd `n`, of modulus `|c|`
or `4|c|`, with `χ(-1)` the sign of `c`. -/
structure TwistCharacter (c : ℤ) where
  m : ℕ
  neZero : NeZero m
  χ : DirichletCharacter ℂ m
  m_eq : m = c.natAbs ∨ m = 4 * c.natAbs
  isPrimitive : χ.IsPrimitive
  isQuadratic : χ.IsQuadratic
  neg_one : χ (-1) = if 0 < c then 1 else -1
  odd_val : ∀ n : ℕ, Odd n → χ n = ((jacobiSym c n : ℤ) : ℂ)

private theorem jacobiCharacter_isQuadratic (M : ℕ) [NeZero M] :
    (ElkikMD.jacobiCharacter M).IsQuadratic := by
  intro a
  change ((jacobiSym a.val M : ℤ) : ℂ) = 0 ∨ ((jacobiSym a.val M : ℤ) : ℂ) = 1 ∨
    ((jacobiSym a.val M : ℤ) : ℂ) = -1
  rcases jacobiSym.trichotomy (a.val : ℤ) M with ha | ha | ha <;> rw [ha] <;> norm_num

private theorem kronFour_isQuadratic (M : ℕ) [NeZero M] : (kronFour M).IsQuadratic := by
  have : NeZero (4 * M) := ⟨four_mul_ne_zero M⟩
  intro a
  rw [← ZMod.natCast_zmod_val a, kronFour_natCast]
  rcases ZMod.isQuadratic_χ₄ ((a.val : ℕ) : ZMod 4) with h | h | h <;>
    rcases jacobiSym.trichotomy (a.val : ℤ) M with hj | hj | hj <;> rw [h, hj] <;> norm_num

private theorem jacobiCharacter_neg_one (M : ℕ) [NeZero M] (hM : Odd M) :
    ElkikMD.jacobiCharacter M (-1) = ((ZMod.χ₄ (M : ZMod 4) : ℤ) : ℂ) := by
  have h := ElkikMD.jacobiCharacter_intCast M (-1)
  rw [jacobiSym.at_neg_one hM] at h
  simpa only [Int.cast_neg, Int.cast_one] using h

private theorem jacobiCharacter_natCast (M : ℕ) [NeZero M] (n : ℕ) :
    ElkikMD.jacobiCharacter M n = ((jacobiSym n M : ℤ) : ℂ) := by
  simpa only [Int.cast_natCast] using ElkikMD.jacobiCharacter_intCast M n

/-- **Every odd squarefree `c` has a twist character.** -/
theorem nonempty_twistCharacter {c : ℤ} (hodd : Odd c) (hsq : Squarefree c) :
    Nonempty (TwistCharacter c) := by
  have hMo : Odd c.natAbs := Int.natAbs_odd.mpr hodd
  have hMs : Squarefree c.natAbs := Int.squarefree_natAbs.mpr hsq
  have hM0 : c.natAbs ≠ 0 := by
    intro h
    rw [h] at hMo
    exact (Nat.not_odd_zero) hMo
  have : NeZero c.natAbs := ⟨hM0⟩
  obtain ⟨M, hcM⟩ := Int.eq_nat_or_neg c
  have hMabs : c.natAbs = M := by rcases hcM with rfl | rfl <;> simp
  have hMpos : 0 < M := by omega
  have hcases : (c % 4 = 1) ∨ (c % 4 = 3) := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  rcases hcases with h1 | h3
  · -- `c ≡ 1 (mod 4)`: the Jacobi character modulo `|c|`
    refine ⟨⟨c.natAbs, inferInstance, ElkikMD.jacobiCharacter c.natAbs, Or.inl rfl,
      ElkikMD.jacobiCharacter_isPrimitive hMo hMs, jacobiCharacter_isQuadratic _, ?_, ?_⟩⟩
    · rw [jacobiCharacter_neg_one _ hMo, hMabs]
      rcases hcM with rfl | rfl
      · have hM4 : M % 4 = 1 := by omega
        rw [chi4_nat_one hM4, ite_eq_left (by omega)]
        norm_num
      · have hM4 : M % 4 = 3 := by omega
        rw [chi4_nat_three hM4, ite_eq_right (by omega)]
        norm_num
    · intro n hn
      rw [jacobiCharacter_natCast, hMabs]
      rcases hcM with rfl | rfl
      · have hM4 : M % 4 = 1 := by omega
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hM4 hn]
      · have hM4 : M % 4 = 3 := by omega
        rw [jacobiSym_neg_three hM4 hn]
  · -- `c ≡ 3 (mod 4)`: the character `χ₄ · (·/|c|)` modulo `4|c|`
    have : NeZero (4 * c.natAbs) := ⟨four_mul_ne_zero _⟩
    refine ⟨⟨4 * c.natAbs, inferInstance, kronFour c.natAbs, Or.inr rfl,
      kronFour_isPrimitive hMo hMs, kronFour_isQuadratic _, ?_, ?_⟩⟩
    · rw [kronFour_neg_one _ hMo, hMabs]
      rcases hcM with rfl | rfl
      · have hM4 : M % 4 = 3 := by omega
        rw [chi4_nat_three hM4, ite_eq_left (by omega)]
        norm_num
      · have hM4 : M % 4 = 1 := by omega
        rw [chi4_nat_one hM4, ite_eq_right (by omega)]
        norm_num
    · intro n hn
      rw [kronFour_natCast, hMabs]
      rcases hcM with rfl | rfl
      · have hM4 : M % 4 = 3 := by omega
        rw [jacobiSym_pos_three hM4 hn]
      · have hM4 : M % 4 = 1 := by omega
        rw [jacobiSym_neg_one hM4 hn]

namespace TwistCharacter

variable {c : ℤ} (T : TwistCharacter c)

/-- The twist character takes integer values. -/
theorem int_val (a : ZMod T.m) : ∃ k : ℤ, T.χ a = k := by
  rcases T.isQuadratic a with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

/-- **The Fourier weights of the twist character**: `m⁻¹ 𝓕χ = χ / τ` with `τ² = sign(c) · m`. -/
theorem fourier : ∃ τ : ℂ, τ ^ 2 = (if 0 < c then 1 else -1) * T.m ∧
    ∀ a : ZMod T.m, ((T.m : ℂ))⁻¹ * (haveI := T.neZero; ZMod.dft T.χ a) = T.χ a / τ := by
  have := T.neZero
  obtain ⟨τ, hτ, hD⟩ := primitive_quadratic_fourier T.isPrimitive T.isQuadratic
  exact ⟨τ, by rw [hτ, T.neg_one], hD⟩

end TwistCharacter

end ZInQ.Manuscript.RC.BirchManin

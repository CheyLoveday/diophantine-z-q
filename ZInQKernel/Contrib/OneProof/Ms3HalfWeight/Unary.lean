import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Operators
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.QSeries

/-!
# Twisted unary theta series of weight `3/2`

Manuscript tex 9618–9625: "`Θ_J = ∑_{m>0, (m,S)=1} η(m) χ₋₄(m)^i m q^{J m²}`. Poisson summation
gives this genuine unary weight-`3/2` form. Its scalar character is `η χ₋₄^i (−J/·)` and every
`p ∣ J` enters the level at exponent one."

* `unaryCoeffs ψ`: the coefficients of `∑_{m ≥ 1} ψ(m) m q^{m²}`.
* `ShimuraUnaryTheta` — **PRINTED LEAF, UNREAD.** For a primitive odd character `ψ` modulo `r`,
  `θ(z; ψ) = ∑_{m ≥ 1} ψ(m) m e(m² z)` (half of `∑_{n ∈ ℤ} ψ(n) n e(n² z)`) is a holomorphic
  form of weight `3/2` on `Γ₀(4r²)` with character `ψ χ₋₄` in the normalization of `Wt32`
  (multiplier `j(γ,z)³`). Source: G. Shimura, Ann. of Math. 97 (1973), §2 (the theta series
  `θ(z; ψ)` of a primitive character, `ν = 1`); the locator and Shimura's way of writing the
  character were not checked against the printed page.
* `exists_unary` (PROVED from the leaf): for every odd Dirichlet character `ψ` modulo `M`, not
  necessarily primitive, `∑_{m ≥ 1} ψ(m) m q^{m²}` is a form of `Wt32 (M²)` with character
  `ψ χ₋₄`: Möbius inversion over the primes `d ∣ M` prime to the conductor writes it as
  `∑_d μ(d) ψ*(d) d V_{d²} θ(·; ψ*)`, each term of level `4 r² d² ∣ 4 M²` and character
  `ψ* χ₋₄ (d²/·)`, and `(d²/·)` is trivial on the units.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane

/-- The character `χ₋₄` modulo `4`, with complex values. -/
def chiM4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

open Classical in
/-- The coefficients of `∑_{m ≥ 1} ψ(m) m q^{m²}`. -/
def unaryCoeffs {M : ℕ} (ψ : DirichletCharacter ℂ M) (n : ℕ) : ℂ :=
  if IsSquare n ∧ n ≠ 0 then ψ (Nat.sqrt n : ZMod M) * (Nat.sqrt n : ℂ) else 0

theorem dvd_four_mul_sq (r : ℕ) : r ∣ 4 * r ^ 2 := ⟨4 * r, by ring⟩

theorem four_dvd_four_mul (n : ℕ) : 4 ∣ 4 * n := dvd_mul_right 4 n

/-- **PRINTED LEAF (UNREAD): the unary theta series of a primitive odd character** (Shimura,
Ann. of Math. 97 (1973), §2). -/
def ShimuraUnaryTheta : Prop :=
  ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive → ψ.Odd →
    ∃ f : Wt32 (r ^ 2) (DirichletCharacter.changeLevel (dvd_four_mul_sq r) ψ *
        DirichletCharacter.changeLevel (four_dvd_four_mul (r ^ 2)) chiM4),
      HasQSeries f.toFun (unaryCoeffs ψ)

open DirichletCharacter

theorem sum_divisors_moebius_eq (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

theorem changeLevel_apply_natCast_of_coprime {r M : ℕ} (χ : DirichletCharacter ℂ r) (h : r ∣ M)
    (m : ℕ) (hm : m.Coprime M) : changeLevel h χ (m : ZMod M) = χ (m : ZMod r) := by
  have hu : IsUnit (m : ZMod M) := (ZMod.isUnit_iff_coprime m M).2 hm
  have h1 := changeLevel_eq_cast_of_dvd χ h hu.unit
  rw [IsUnit.unit_spec] at h1
  rw [h1, ZMod.cast_natCast h]

theorem changeLevel_apply_neg_one {r M : ℕ} (χ : DirichletCharacter ℂ r) (h : r ∣ M) :
    changeLevel h χ (-1 : ZMod M) = χ (-1) := by
  have h1 := changeLevel_eq_cast_of_dvd χ h (-1)
  simp only [Units.val_neg, Units.val_one] at h1
  rw [h1]
  congr 1
  have h2 : (ZMod.castHom h (ZMod r)) (-1) = -1 := by rw [map_neg, map_one]
  rw [ZMod.castHom_apply] at h2
  exact h2

theorem jacChar_sq_unit (d : ℕ) [NeZero d] (v : (ZMod (4 * d ^ 2))ˣ) :
    jacChar (d ^ 2) (v : ZMod (4 * d ^ 2)) = 1 := by
  have hcop := ZMod.val_coe_unit_coprime v
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpos : 0 < (v : ZMod (4 * d ^ 2)).val := by
    rcases Nat.eq_zero_or_pos (v : ZMod (4 * d ^ 2)).val with h | h
    · exfalso
      rw [h, Nat.coprime_zero_left] at hcop
      have : 4 ≤ 4 * d ^ 2 := Nat.le_mul_of_pos_right 4 (by positivity)
      omega
    · exact h
  have hic : IsCoprime ((v : ZMod (4 * d ^ 2)).val : ℤ) (4 * ((d ^ 2 : ℕ) : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * ((d ^ 2 : ℕ) : ℤ)) = ((4 * d ^ 2 : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  have h1 := jacChar_apply (d ^ 2) ((v : ZMod (4 * d ^ 2)).val : ℤ) (by exact_mod_cast hpos) hic
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
  rw [h1, Int.toNat_natCast]
  have hg : Int.gcd (d : ℤ) ((v : ZMod (4 * d ^ 2)).val : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.Coprime.coprime_dvd_right (Dvd.intro_left (4 * d) (by ring)) hcop).symm
  rw [Nat.cast_pow, jacobiSym.sq_one' hg, Int.cast_one]

theorem changeLevel_jacChar_sq {N : ℕ} (d : ℕ) [NeZero d] (h : 4 * d ^ 2 ∣ N) :
    changeLevel h (jacChar (d ^ 2)) = 1 := by
  apply MulChar.ext
  intro v
  rw [changeLevel_eq_cast_of_dvd, MulChar.one_apply_coe]
  have hu : IsUnit ((v : ZMod N).cast : ZMod (4 * d ^ 2)) := by
    have := v.isUnit.map (ZMod.castHom h (ZMod (4 * d ^ 2)))
    simpa [ZMod.castHom_apply] using this
  rw [← hu.unit_spec]
  exact jacChar_sq_unit d hu.unit

theorem exists_wt32_sum {N : ℕ} {χ : DirichletCharacter ℂ (4 * N)} (h0 : χ (-1) = 1) {ι : Type*}
    (s : Finset ι) (B : ι → ℕ → ℂ) (hB : ∀ i ∈ s, ∃ f : Wt32 N χ, HasQSeries f.toFun (B i)) :
    ∃ f : Wt32 N χ, HasQSeries f.toFun (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Wt32.zero h0, by rw [Finset.sum_empty]; exact HasQSeries.zero⟩
  | @insert a s ha ih =>
    obtain ⟨f, hf⟩ := hB a (Finset.mem_insert_self a s)
    obtain ⟨g, hg⟩ := ih (fun i hi => hB i (Finset.mem_insert_of_mem hi))
    exact ⟨f.add g, by rw [Finset.sum_insert ha]; exact hf.add hg⟩

theorem exists_unary_term {M r : ℕ} [NeZero M] [NeZero r] (ψ : DirichletCharacter ℂ M)
    (ψs : DirichletCharacter ℂ r) (hr : r ∣ M) (hψ : ψ = changeLevel hr ψs)
    (θ : Wt32 (r ^ 2) (changeLevel (dvd_four_mul_sq r) ψs *
      changeLevel (four_dvd_four_mul (r ^ 2)) chiM4))
    {b : ℕ → ℂ} (hθ : HasQSeries θ.toFun b) (d : ℕ) (hdM : d ∣ M) (hdr : d.Coprime r) :
    ∃ f : Wt32 (M ^ 2) (changeLevel (dvd_four_mul_sq M) ψ *
        changeLevel (four_dvd_four_mul (M ^ 2)) chiM4),
      HasQSeries f.toFun (degenC b (d ^ 2)) := by
  have : NeZero d := ⟨fun h => by subst h; exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hdM)⟩
  have hlev : r ^ 2 * d ^ 2 ∣ M ^ 2 := by
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hdr.symm hr hdM) 2
  refine ⟨Wt32.ofEq ?_ ((θ.V (d ^ 2)).levelRaise hlev), ?_⟩
  · subst hψ
    simp only [map_mul, ← changeLevel_trans]
    rw [changeLevel_jacChar_sq, mul_one]
  · exact hθ.vOp (d ^ 2)

theorem unary_mobius_part {M r : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
    (ψs : DirichletCharacter ℂ r) (hr : r ∣ M) (hψ : ψ = changeLevel hr ψs) (m : ℕ) :
    (∑ d ∈ M.divisors.filter (fun d => d.Coprime r ∧ d ∣ m),
      (ArithmeticFunction.moebius d : ℂ)) * ψs (m : ZMod r) = ψ (m : ZMod M) := by
  by_cases hmr : m.Coprime r
  · have hS : M.divisors.filter (fun d => d.Coprime r ∧ d ∣ m) = (Nat.gcd m M).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdM, hM0⟩, _, hdm⟩
        exact ⟨⟨hdm, hdM⟩, (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hM0)).ne'⟩
      · rintro ⟨⟨hdm, hdM⟩, _⟩
        exact ⟨⟨hdM, NeZero.ne M⟩, Nat.Coprime.coprime_dvd_left hdm hmr, hdm⟩
    rw [hS, sum_divisors_moebius_eq]
    by_cases hmM : m.Coprime M
    · have hg : Nat.gcd m M = 1 := hmM
      simp only [hg, ↓reduceIte, one_mul]
      rw [hψ, changeLevel_apply_natCast_of_coprime ψs hr m hmM]
    · have hg : ¬ Nat.gcd m M = 1 := hmM
      simp only [hg, ↓reduceIte, zero_mul]
      rw [MulChar.map_nonunit]
      rwa [ZMod.isUnit_iff_coprime]
  · rw [MulChar.map_nonunit ψs (by rwa [ZMod.isUnit_iff_coprime]), mul_zero, MulChar.map_nonunit ψ]
    rw [ZMod.isUnit_iff_coprime]
    exact fun h => hmr (Nat.Coprime.coprime_dvd_right hr h)

theorem unary_coeff_identity {M r : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
    (ψs : DirichletCharacter ℂ r) (hr : r ∣ M) (hψ : ψ = changeLevel hr ψs) :
    (∑ d ∈ M.divisors.filter (fun d => d.Coprime r),
      ((ArithmeticFunction.moebius d : ℂ) * ψs (d : ZMod r) * (d : ℂ)) •
        degenC (unaryCoeffs ψs) (d ^ 2)) = unaryCoeffs ψ := by
  funext n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hn : IsSquare n ∧ n ≠ 0
  · obtain ⟨⟨m, rfl⟩, hn0⟩ := hn
    have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
    have hterm : ∀ d ∈ M.divisors.filter (fun d => d.Coprime r),
        (ArithmeticFunction.moebius d : ℂ) * ψs (d : ZMod r) * (d : ℂ) *
          degenC (unaryCoeffs ψs) (d ^ 2) (m * m)
          = if d ∣ m then (ArithmeticFunction.moebius d : ℂ) * (ψs (m : ZMod r) * m) else 0 := by
      intro d hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp at hd
      by_cases hdm : d ∣ m
      · obtain ⟨k, rfl⟩ := hdm
        have hk0 : k ≠ 0 := by rintro rfl; simp at hm0
        have h1 : d ^ 2 ∣ d * k * (d * k) := ⟨k * k, by ring⟩
        have h2 : d * k * (d * k) / d ^ 2 = k * k := by
          rw [show d * k * (d * k) = d ^ 2 * (k * k) by ring]
          exact Nat.mul_div_cancel_left _ (by positivity)
        have h3 : IsSquare (k * k) := ⟨k, rfl⟩
        have h4 : k * k ≠ 0 := mul_ne_zero hk0 hk0
        have hdk : d ∣ d * k := dvd_mul_right d k
        simp only [degenC, h1, h2, unaryCoeffs, h3, h4, hdk, Nat.sqrt_eq, ↓reduceIte, ne_eq,
          not_false_eq_true, and_self]
        push_cast
        rw [map_mul]
        ring
      · have h1 : ¬ d ^ 2 ∣ m * m := by
          intro h
          apply hdm
          rw [← sq] at h
          exact (Nat.pow_dvd_pow_iff two_ne_zero).1 h
        simp only [degenC, h1, hdm, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.sum_mul, Finset.filter_filter]
    have h3 : IsSquare (m * m) := ⟨m, rfl⟩
    simp only [unaryCoeffs, h3, hn0, Nat.sqrt_eq, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte]
    rw [← unary_mobius_part ψ ψs hr hψ m]
    ring
  · simp only [unaryCoeffs, hn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro d hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    have hz : degenC (unaryCoeffs ψs) (d ^ 2) n = 0 := by
      unfold degenC
      split_ifs with h
      · obtain ⟨j, rfl⟩ := h
        have hj : d ^ 2 * j / d ^ 2 = j := Nat.mul_div_cancel_left _ (by positivity)
        rw [hj]
        unfold unaryCoeffs
        split_ifs with hj2
        · exfalso
          obtain ⟨⟨k, rfl⟩, hk0⟩ := hj2
          apply hn
          refine ⟨⟨d * k, by ring⟩, ?_⟩
          have : k ≠ 0 := by rintro rfl; simp at hk0
          positivity
        · rfl
      · rfl
    rw [hz, mul_zero]

/-- **The unary series of an odd character, primitive or not** (PROVED from the leaf). -/
theorem exists_unary (hU : ShimuraUnaryTheta) (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hψ : ψ.Odd) :
    ∃ f : Wt32 (M ^ 2) (DirichletCharacter.changeLevel (dvd_four_mul_sq M) ψ *
        DirichletCharacter.changeLevel (four_dvd_four_mul (M ^ 2)) chiM4),
      HasQSeries f.toFun (unaryCoeffs ψ) := by
  classical
  have : NeZero ψ.conductor := ⟨conductor_ne_zero ψ⟩
  have hr : ψ.conductor ∣ M := conductor_dvd_level ψ
  have hψeq : ψ = changeLevel hr ψ.primitiveCharacter := (factorsThrough_conductor ψ).eq_changeLevel
  have hodd : ψ.primitiveCharacter.Odd := by
    have h1 : ψ (-1) = -1 := hψ
    rw [hψeq, changeLevel_apply_neg_one] at h1
    exact h1
  obtain ⟨θ, hθ⟩ := hU ψ.conductor ψ.primitiveCharacter (primitiveCharacter_isPrimitive ψ) hodd
  have hterm : ∀ d ∈ M.divisors.filter (fun d => d.Coprime ψ.conductor),
      ∃ f : Wt32 (M ^ 2) (changeLevel (dvd_four_mul_sq M) ψ *
          changeLevel (four_dvd_four_mul (M ^ 2)) chiM4),
        HasQSeries f.toFun (((ArithmeticFunction.moebius d : ℂ) *
          ψ.primitiveCharacter (d : ZMod ψ.conductor) * (d : ℂ)) •
            degenC (unaryCoeffs ψ.primitiveCharacter) (d ^ 2)) := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨f, hf⟩ := exists_unary_term ψ ψ.primitiveCharacter hr hψeq θ hθ d hd.1.1 hd.2
    exact ⟨f.smul _, hf.smul _⟩
  have h1 : (1 : ℕ) ∈ M.divisors.filter (fun d => d.Coprime ψ.conductor) := by
    simp [NeZero.ne M]
  obtain ⟨f1, -⟩ := hterm 1 h1
  obtain ⟨f, hf⟩ := exists_wt32_sum f1.even (M.divisors.filter (fun d => d.Coprime ψ.conductor))
    (fun d => ((ArithmeticFunction.moebius d : ℂ) *
          ψ.primitiveCharacter (d : ZMod ψ.conductor) * (d : ℂ)) •
            degenC (unaryCoeffs ψ.primitiveCharacter) (d ^ 2)) hterm
  refine ⟨f, ?_⟩
  convert hf using 1
  exact (unary_coeff_identity ψ ψ.primitiveCharacter hr hψeq).symm

end ZInQ.Contrib.OneProof.Ms3HalfWeight

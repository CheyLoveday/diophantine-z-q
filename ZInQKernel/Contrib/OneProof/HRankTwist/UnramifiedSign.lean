import Mathlib

/-!
# Unramified characters of `Gal(ℚ̄_p/ℚ_p)` with values `±1`

Let `G = Gal(ℚ̄_p/ℚ_p)`, where `ℚ̄_p` is Mathlib's `PadicAlgCl p` with its spectral norm and `G`
carries the Krull topology. Call `σ ∈ G`
* *residually trivial* if `‖σ x - x‖ < 1` for every `‖x‖ ≤ 1` (`σ` acts trivially on the residue
  field, i.e. `σ` lies in the inertia group), and
* a *residual Frobenius* if `‖σ x - x ^ p‖ < 1` for every `‖x‖ ≤ 1` (`σ` acts on the residue
  field as `x ↦ x ^ p`, i.e. `σ` is an arithmetic Frobenius element).

Main result, `exists_unramifiedChar_of_eq_one_or_eq_neg_one`: for `u = 1` or `u = -1` in a ring
`R` with a topology for which multiplication is continuous, there is a continuous homomorphism
`χ : G → Rˣ` that is trivial on every residually trivial element and takes the value `u` at every
residual Frobenius. For `u = 1` this is `χ = 1`. For `u = -1` it is `signChar`: `χ(σ) = 1` if `σ`
fixes a root `β` of a monic quadratic `X² + aX + b ∈ ℤ[X]` that is irreducible modulo `p`, and
`χ(σ) = -1` otherwise. (Remark, not used in the proofs: `ℚ_p(β)` is the unramified quadratic
extension, so `χ(σ) = 1` exactly when the residue action of `σ` fixes `𝔽_{p²} = 𝔽_p(β̄)`.)

* The quadratic: `X² + X + 1` for `p = 2`, and `X² - d` with `d` a quadratic non-residue modulo
  `p` for odd `p` (`exists_quadratic_generator`).
* Every `σ` sends `β` to `β` or to `-a - β` (`apply_eq_or`), so `signChar` is multiplicative.
* Continuity: `signChar` is trivial on the stabilizer of `β`, which is open
  (`continuous_of_forall_fix`).
* Inertia: `‖(-a - β) - β‖ = ‖2β + a‖ = 1`, so a residually trivial `σ` fixes `β`.
* Frobenius: `‖β ^ p - β‖ = 1`, so a residual Frobenius moves `β`.
-/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist.UnramSign

variable {p : ℕ} [Fact p.Prime]

/-! ### Integers in `ℚ̄_p` -/

/-- An integer has norm at most `1` in `ℚ̄_p`. -/
theorem norm_intCast_le_one (n : ℤ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  have h := PadicAlgCl.norm_extends p (n : ℚ_[p])
  rw [map_intCast] at h
  rw [h]
  exact Padic.norm_int_le_one n

/-- An integer prime to `p` has norm `1` in `ℚ̄_p`. -/
theorem norm_intCast_eq_one {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  have h := PadicAlgCl.norm_extends p (n : ℚ_[p])
  rw [map_intCast] at h
  rw [h]
  exact le_antisymm (Padic.norm_int_le_one n)
    (not_lt.1 fun hlt => hn (Padic.norm_intCast_lt_one_iff.1 hlt))

/-- A root of a monic quadratic with integer coefficients has norm at most `1`. -/
theorem norm_le_one_of_root {a b : ℤ} {β : PadicAlgCl p} (h : β ^ 2 + a * β + b = 0) :
    ‖β‖ ≤ 1 := by
  refine not_lt.1 fun hlt => ?_
  have hsq : β ^ 2 = -((a : PadicAlgCl p) * β + b) := by linear_combination h
  have h1 : ‖β‖ ^ 2 ≤ max (‖(a : PadicAlgCl p)‖ * ‖β‖) ‖(b : PadicAlgCl p)‖ := by
    rw [← norm_pow, hsq, norm_neg, ← norm_mul]
    exact IsUltrametricDist.norm_add_le_max _ _
  have ha := norm_intCast_le_one (p := p) a
  have hb := norm_intCast_le_one (p := p) b
  have h2 : ‖(a : PadicAlgCl p)‖ * ‖β‖ ≤ ‖β‖ := by nlinarith [norm_nonneg β]
  have h3 : max (‖(a : PadicAlgCl p)‖ * ‖β‖) ‖(b : PadicAlgCl p)‖ ≤ ‖β‖ :=
    max_le h2 (hb.trans hlt.le)
  nlinarith [norm_nonneg β]

/-! ### An explicit generator of the unramified quadratic extension -/

/-- **A generator of the unramified quadratic extension of `ℚ_p`.** There are integers `a, b` and
a root `β ∈ ℚ̄_p` of `X² + aX + b` with `‖2β + a‖ = 1` (the discriminant `a² - 4b` is prime to
`p`) and `‖β ^ p - β‖ = 1` (the reduction of `β` does not lie in `𝔽_p`). For `p = 2` the
quadratic is `X² + X + 1`; for odd `p` it is `X² - d` with `d` a quadratic non-residue modulo
`p` (Euler's criterion gives `d ^ ((p - 1) / 2) ≡ -1`). -/
theorem exists_quadratic_generator :
    ∃ (a b : ℤ) (β : PadicAlgCl p), β ^ 2 + a * β + b = 0 ∧ ‖2 * β + a‖ = 1 ∧
      ‖β ^ p - β‖ = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with hp | hp
  · subst hp
    obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((-3 : ℤ) : PadicAlgCl 2)
    have h3 : ‖((-3 : ℤ) : PadicAlgCl 2)‖ = 1 := norm_intCast_eq_one (by norm_num)
    have hs1 : ‖s‖ = 1 := by
      rw [hs, norm_mul] at h3
      exact (mul_self_eq_one_iff.1 h3).resolve_right fun h' => by linarith [norm_nonneg s]
    push_cast at hs
    refine ⟨1, 1, (s - 1) / 2, ?_, ?_, ?_⟩
    · push_cast
      linear_combination (-1 / 4 : PadicAlgCl 2) * hs
    · have e : 2 * ((s - 1) / 2) + ((1 : ℤ) : PadicAlgCl 2) = s := by
        push_cast
        ring
      rw [e, hs1]
    · have e : ((s - 1) / 2) ^ 2 - (s - 1) / 2 = -s := by
        linear_combination (-1 / 4 : PadicAlgCl 2) * hs
      rw [e, norm_neg, hs1]
  · have hp2 : p ≠ 2 := by
      rintro rfl
      norm_num at hp
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare hchar
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hc IsSquare.zero
    have hpow : c ^ (p / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one p hc0 with h | h
      · exact absurd ((ZMod.euler_criterion p hc0).2 h) hc
      · exact h
    obtain ⟨d, rfl⟩ := ZMod.intCast_surjective c
    have hd : ¬ (p : ℤ) ∣ d := fun h => hc0 ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).2 h)
    have h2 : ¬ (p : ℤ) ∣ 2 := by
      intro h
      have h4 : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
      have h5 := (Fact.out : p.Prime).two_le
      exact hp2 (by omega)
    have hd' : ¬ (p : ℤ) ∣ d ^ (p / 2) - 1 := by
      intro h
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
      push_cast at h1
      rw [hpow] at h1
      have h6 : ((2 : ℤ) : ZMod p) = 0 := by
        push_cast
        linear_combination -h1
      exact h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).1 h6)
    obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((d : ℤ) : PadicAlgCl p)
    have hs1 : ‖s‖ = 1 := by
      have h7 := norm_intCast_eq_one (p := p) hd
      rw [hs, norm_mul] at h7
      exact (mul_self_eq_one_iff.1 h7).resolve_right fun h' => by linarith [norm_nonneg s]
    refine ⟨0, -d, s, ?_, ?_, ?_⟩
    · push_cast
      linear_combination -hs
    · have e : 2 * s + ((0 : ℤ) : PadicAlgCl p) = ((2 : ℤ) : PadicAlgCl p) * s := by
        push_cast
        ring
      rw [e, norm_mul, norm_intCast_eq_one h2, hs1, one_mul]
    · have hsp : s ^ p = s * (s * s) ^ (p / 2) := by
        have e : p = 2 * (p / 2) + 1 := (Nat.two_mul_div_two_add_one_of_odd hp).symm
        calc s ^ p = s ^ (2 * (p / 2) + 1) := congrArg (s ^ ·) e
          _ = s * (s * s) ^ (p / 2) := by ring
      have e : s ^ p - s = s * ((d ^ (p / 2) - 1 : ℤ) : PadicAlgCl p) := by
        rw [hsp]
        push_cast
        rw [hs]
        ring
      rw [e, norm_mul, hs1, norm_intCast_eq_one hd', one_mul]

/-! ### The sign character -/

section Sign

variable {a b : ℤ} {β : PadicAlgCl p}

/-- Every `σ ∈ Gal(ℚ̄_p/ℚ_p)` sends a root `β` of `X² + aX + b` to `β` or to the other root
`-a - β`. -/
theorem apply_eq_or (h : β ^ 2 + a * β + b = 0) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    σ β = β ∨ σ β = -a - β := by
  have h1 : (σ β) ^ 2 + a * σ β + b = 0 := by
    have := congrArg σ h
    simpa only [map_add, map_mul, map_pow, map_intCast, map_zero] using this
  have h2 : (σ β - β) * (σ β - (-a - β)) = 0 := by linear_combination h1 - h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Or.inl (sub_eq_zero.1 h3)
  · exact Or.inr (sub_eq_zero.1 h3)

/-- `σ (-a - β) = -a - σ β`. -/
theorem apply_neg_sub (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    σ (-(a : PadicAlgCl p) - β) = -a - σ β := by
  rw [map_sub, map_neg, map_intCast]

/-- The two roots differ when `‖2β + a‖ = 1`. -/
theorem neg_sub_ne (hd : ‖2 * β + a‖ = 1) : -(a : PadicAlgCl p) - β ≠ β := by
  intro h
  have h0 : 2 * β + a = 0 := by linear_combination -h
  rw [h0, norm_zero] at hd
  exact zero_ne_one hd

open Classical in
/-- **The sign character** of `Gal(ℚ̄_p/ℚ_p)` attached to a root `β` of `X² + aX + b` with
`‖2β + a‖ = 1`, with values in `Rˣ`: `1` on the elements fixing `β`, `-1` on the others. -/
def signChar (R : Type*) [Ring R] (h : β ^ 2 + a * β + b = 0) (hd : ‖2 * β + a‖ = 1) :
    (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* Rˣ :=
  MonoidHom.mk' (fun σ => if σ β = β then 1 else -1) fun σ τ => by
    have hne := neg_sub_ne hd
    rcases apply_eq_or h τ with hτ | hτ
    · simp [AlgEquiv.mul_apply, hτ]
    · rcases apply_eq_or h σ with hσ | hσ
      · have e : (σ * τ) β = -a - β := by rw [AlgEquiv.mul_apply, hτ, apply_neg_sub, hσ]
        simp [e, hτ, hσ, hne]
      · have e : (σ * τ) β = β := by
          rw [AlgEquiv.mul_apply, hτ, apply_neg_sub, hσ]
          ring
        simp [e, hτ, hσ, hne]

theorem signChar_apply_of_fix (R : Type*) [Ring R] (h : β ^ 2 + a * β + b = 0)
    (hd : ‖2 * β + a‖ = 1) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : σ β = β) :
    signChar R h hd σ = 1 := by
  simp [signChar, hσ]

theorem signChar_apply_of_not_fix (R : Type*) [Ring R] (h : β ^ 2 + a * β + b = 0)
    (hd : ‖2 * β + a‖ = 1) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : σ β ≠ β) :
    signChar R h hd σ = -1 := by
  simp [signChar, hσ]

/-- A residually trivial `σ` fixes `β` (inertia acts trivially on `𝔽_p(β̄)`). -/
theorem fix_of_residually_trivial (h : β ^ 2 + a * β + b = 0) (hd : ‖2 * β + a‖ = 1)
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) : σ β = β := by
  rcases apply_eq_or h σ with h1 | h1
  · exact h1
  · have h2 := hσ β (norm_le_one_of_root h)
    have e : -(a : PadicAlgCl p) - β - β = -(2 * β + a) := by ring
    rw [h1, e, norm_neg, hd] at h2
    exact absurd h2 (lt_irrefl 1)

/-- A residual Frobenius moves `β` (`x ↦ x ^ p` is not the identity on `𝔽_p(β̄)`). -/
theorem not_fix_of_residual_frobenius (h : β ^ 2 + a * β + b = 0) (hf : ‖β ^ p - β‖ = 1)
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1) : σ β ≠ β := by
  intro h1
  have h2 := hσ β (norm_le_one_of_root h)
  rw [h1, norm_sub_rev, hf] at h2
  exact lt_irrefl 1 h2

end Sign

/-! ### Continuity -/

/-- A homomorphism `Gal(ℚ̄_p/ℚ_p) → Mˣ` that is `1` on the stabilizer of one element `β` is
continuous: the stabilizer is the fixing subgroup of the finite extension `ℚ_p(β)`, which is open
in the Krull topology. -/
theorem continuous_of_forall_fix {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    (χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* Mˣ) (β : PadicAlgCl p)
    (hχ : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ β = β → χ σ = 1) : Continuous χ := by
  have hint : IsIntegral ℚ_[p] β := (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {β}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hU := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin ℚ_[p] {β})
  refine continuous_of_continuousAt_one χ
    ((continuousAt_const : ContinuousAt
      (fun _ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p => (1 : Mˣ)) 1).congr ?_)
  refine Filter.eventuallyEq_of_mem (hU.mem_nhds (Subgroup.one_mem _)) fun σ hσ => ?_
  have hσβ : σ β = β := (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ β
    (IntermediateField.mem_adjoin_simple_self _ β)
  exact (hχ σ hσβ).symm

/-! ### The main result -/

/-- **Unramified characters with values `±1`.** For `u = 1` or `u = -1` in a ring `R` with a
topology making multiplication continuous, there is a continuous homomorphism
`χ : Gal(ℚ̄_p/ℚ_p) → Rˣ` that is `1` at every residually trivial `σ` (`‖σ x - x‖ < 1` for
`‖x‖ ≤ 1`) and equals `u` at every residual Frobenius `σ` (`‖σ x - x ^ p‖ < 1` for `‖x‖ ≤ 1`). For
`u = -1` it is `signChar` for the generator of `exists_quadratic_generator`. -/
theorem exists_unramifiedChar_of_eq_one_or_eq_neg_one {R : Type*} [Ring R] [TopologicalSpace R]
    [ContinuousMul R] (u : R) (hu : u = 1 ∨ u = -1) :
    ∃ χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* Rˣ, Continuous χ ∧
      (∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → χ σ = 1) ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1) → (χ σ : R) = u := by
  rcases hu with rfl | rfl
  · exact ⟨1, continuous_of_forall_fix 1 0 fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨a, b, β, h, hd, hf⟩ := exists_quadratic_generator (p := p)
    refine ⟨signChar R h hd,
      continuous_of_forall_fix _ β fun σ hσ => signChar_apply_of_fix R h hd hσ,
      fun σ hσ => signChar_apply_of_fix R h hd (fix_of_residually_trivial h hd hσ),
      fun σ hσ => ?_⟩
    rw [signChar_apply_of_not_fix R h hd (not_fix_of_residual_frobenius h hf hσ),
      Units.val_neg, Units.val_one]

/-- **The case `u ^ 2 = 1` in a field.** -/
theorem exists_unramifiedChar_of_sq_eq_one {F : Type*} [Field F] [TopologicalSpace F]
    [ContinuousMul F] (u : F) (hu : u ^ 2 = 1) :
    ∃ χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* Fˣ, Continuous χ ∧
      (∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → χ σ = 1) ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1) → (χ σ : F) = u :=
  exists_unramifiedChar_of_eq_one_or_eq_neg_one u (mul_self_eq_one_iff.1 (by rw [← sq, hu]))

end ZInQ.Manuscript.PoleS12.HRankTwist.UnramSign

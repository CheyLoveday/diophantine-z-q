import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Data.ZMod.Units
import ZInQKernel.Contrib.OneProof.RC.Even.CycProjection

/-!
# Theorem 5.3, Lane RC11-even: the cyclotomic character `κ : G_ℚ → Γ_n`, and quadratic characters

Mathlib plus `CycProjection.lean`. Appendix E uses the quotient map `κ : G_ℚ → Γ ⊂ Λ^×` to the real
cyclotomic Galois group, and the inverse deck action of `G_ℚ` on the group-ring coefficients
(tex 6835–6838). At level `n`, `Γ_n` is `Multiplicative (ZMod 2ⁿ)` via `a ↦ 5^a`
(`CycFrobenius.lean`), and `κ_n` is the mod-`2^{n+2}` cyclotomic character followed by the projection
`(ℤ/2^{n+2})^× → Γ_n` (`cycProjHom`). All PROVED:

* `cycCharMod Qbar n : Gal(Qbar/ℚ) →* (ZMod (2^{n+2}))ˣ`, the mod-`2^{n+2}` cyclotomic character, from
  Mathlib's `cyclotomicCharacter`. `cycCharMod_spec`: `σ ζ = ζ^{κ(σ)}` for `ζ^{2^{n+2}} = 1`.
* `cycCharLevel Qbar n := cycProjHom n ∘ cycCharMod Qbar n`, i.e. `κ_n`;
* `cycCharMod_eq_of_frob`, `cycCharLevel_eq_cycFrob`: if `Φ ζ = ζ^q` for a primitive `2^{n+2}`-th
  root `ζ`, then `κ_n(Φ) = cycFrob q n`;
* `isOpen_ker_cycCharMod`, `isOpen_ker_cycCharLevel`: the kernels are open, for `Qbar` an algebraic
  closure of `ℚ`;
* `quadChar s hs : Gal(Qbar/ℚ) →* ℤˣ`: the quadratic character of `ℚ(s)`, `s² = h`, with
  `σ s = quadChar s σ • s`, and `isOpen_ker_quadChar`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open scoped Pointwise

attribute [local instance] Nat.fact_prime_two

variable (Qbar : Type*) [Field Qbar] [CharZero Qbar] [IsAlgClosed Qbar]

/-! ## The cyclotomic character mod `2^{n+2}` -/

/-- **The mod-`2^{n+2}` cyclotomic character of `Gal(Qbar/ℚ)`.** -/
def cycCharMod (n : ℕ) : Gal(Qbar/ℚ) →* (ZMod (2 ^ (n + 2)))ˣ :=
  (Units.map (PadicInt.toZModPow (n + 2) : ℤ_[2] →+* ZMod (2 ^ (n + 2))).toMonoidHom).comp
    ((cyclotomicCharacter Qbar 2).comp (MulSemiringAction.toRingAut Gal(Qbar/ℚ) Qbar))

omit [IsAlgClosed Qbar] in
theorem cycCharMod_coe (n : ℕ) (σ : Gal(Qbar/ℚ)) :
    ((cycCharMod Qbar n σ : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) =
      PadicInt.toZModPow (n + 2) ((cyclotomicCharacter Qbar 2 (MulSemiringAction.toRingAut _ _ σ) :
        ℤ_[2]ˣ) : ℤ_[2]) :=
  rfl

/-- **`σ ζ = ζ^{κ(σ)}`** for every `2^{n+2}`-th root of unity `ζ` (PROVED). -/
theorem cycCharMod_spec (n : ℕ) (σ : Gal(Qbar/ℚ)) {ζ : Qbar} (hζ : ζ ^ 2 ^ (n + 2) = 1) :
    σ ζ = ζ ^ ((cycCharMod Qbar n σ : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))).val := by
  rw [cycCharMod_coe]
  exact cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut Gal(Qbar/ℚ) Qbar σ) ζ hζ

/-- **`κ_n`, the cyclotomic character to `Γ_n`.** -/
def cycCharLevel (n : ℕ) : Gal(Qbar/ℚ) →* Multiplicative (ZMod (2 ^ n)) :=
  (cycProjHom n).comp (cycCharMod Qbar n)

/-- **The cyclotomic character at a Frobenius-type element** (PROVED): if `Φ ζ = ζ^q` for a primitive
`2^{n+2}`-th root of unity `ζ`, then `κ(Φ) = q` in `ZMod (2^{n+2})`. -/
theorem cycCharMod_eq_of_frob (n : ℕ) (Φ : Gal(Qbar/ℚ)) {ζ : Qbar}
    (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) (q : ℕ) (hΦ : Φ ζ = ζ ^ q) :
    ((cycCharMod Qbar n Φ : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) = (q : ZMod (2 ^ (n + 2))) := by
  have h1 := cycCharMod_spec Qbar n Φ hζ.pow_eq_one
  rw [hΦ] at h1
  set c := ((cycCharMod Qbar n Φ : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) with hc
  have hpos : 0 < 2 ^ (n + 2) := by positivity
  have h2 : ζ ^ (q % 2 ^ (n + 2)) = ζ ^ c.val := by
    rw [← h1]
    conv_rhs => rw [← Nat.mod_add_div q (2 ^ (n + 2)), pow_add, pow_mul, hζ.pow_eq_one, one_pow,
      mul_one]
  have h3 := hζ.pow_inj (Nat.mod_lt _ hpos) (ZMod.val_lt c) h2
  rw [← ZMod.natCast_zmod_val c, ← h3, ZMod.natCast_mod]

/-- **`κ_n(Φ) = cycFrob q n`** at a Frobenius-type element (PROVED). -/
theorem cycCharLevel_eq_cycFrob (n : ℕ) (Φ : Gal(Qbar/ℚ)) {ζ : Qbar}
    (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) (q : ℕ) (hq : Odd (q : ℤ)) (hΦ : Φ ζ = ζ ^ q) :
    cycCharLevel Qbar n Φ = cycFrob (q : ℤ) hq n := by
  have hκ := cycCharMod_eq_of_frob Qbar n Φ hζ q hΦ
  symm
  apply cycProj_unique (ε := cycSign (q : ℤ))
  · unfold cycSign
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [cycFrob_spec, hκ]
    push_cast
    ring

/-! ## Openness of the kernels -/

variable [Algebra.IsIntegral ℚ Qbar]

/-- **The kernel of the mod-`2^{n+2}` cyclotomic character is open** (PROVED): it contains the
stabilizer of a primitive `2^{n+2}`-th root of unity. -/
theorem isOpen_ker_cycCharMod (n : ℕ) : IsOpen ((cycCharMod Qbar n).ker : Set Gal(Qbar/ℚ)) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar (2 ^ (n + 2))
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(Qbar/ℚ) ζ) ?_
    (stabilizer_isOpen_of_isIntegral ζ)
  intro σ hσ
  rw [MonoidHom.mem_ker]
  have hσ' : σ ζ = ζ ^ (1 : ℕ) := by rw [pow_one]; exact hσ
  have h := cycCharMod_eq_of_frob Qbar n σ hζ 1 hσ'
  exact Units.ext (by rw [h, Nat.cast_one, Units.val_one])

/-- **The kernel of `κ_n` is open** (PROVED). -/
theorem isOpen_ker_cycCharLevel (n : ℕ) : IsOpen ((cycCharLevel Qbar n).ker : Set Gal(Qbar/ℚ)) :=
  Subgroup.isOpen_mono (fun σ hσ => by
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [cycCharLevel, MonoidHom.comp_apply, hσ, map_one]) (isOpen_ker_cycCharMod Qbar n)

/-! ## Quadratic characters -/

variable {Qbar}

omit [IsAlgClosed Qbar] [Algebra.IsIntegral ℚ Qbar] in
theorem sq_eq_sq_of_galois {s : Qbar} (σ : Gal(Qbar/ℚ)) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) :
    σ s = s ∨ σ s = -s := by
  have h1 : (σ s) ^ 2 = s ^ 2 := by
    rw [← map_pow, hs]
    exact σ.commutes h
  rcases sq_eq_sq' h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr h2
where
  sq_eq_sq' {a b : Qbar} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
    have : (a - b) * (a + b) = 0 := by ring_nf; rw [h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr (eq_neg_of_add_eq_zero_left h')

open Classical in
/-- **The quadratic character of `ℚ(s)`, `s² = h`, `s ≠ 0`.** -/
def quadChar (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) :
    Gal(Qbar/ℚ) →* ℤˣ where
  toFun σ := if σ s = s then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hneg : ∀ x : Qbar, x ≠ 0 → -x ≠ x := fun x hx h => hx (by
      have : (2 : Qbar) * x = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
    rcases sq_eq_sq_of_galois σ hs with hσ | hσ <;> rcases sq_eq_sq_of_galois τ hs with hτ | hτ
    · simp [AlgEquiv.mul_apply, hσ, hτ]
    · have : (σ * τ) s = -s := by rw [AlgEquiv.mul_apply, hτ, map_neg, hσ]
      simp [this, hτ, hσ, hneg s hs0]
    · have : (σ * τ) s = -s := by rw [AlgEquiv.mul_apply, hτ, hσ]
      simp [this, hτ, hσ, hneg s hs0]
    · have : (σ * τ) s = s := by rw [AlgEquiv.mul_apply, hτ, map_neg, hσ, neg_neg]
      simp [this, hτ, hσ, hneg s hs0]

omit [IsAlgClosed Qbar] [Algebra.IsIntegral ℚ Qbar] in
/-- **`σ s = χ(σ) s`** (PROVED). -/
theorem quadChar_smul (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0)
    (σ : Gal(Qbar/ℚ)) : σ s = ((quadChar s hs hs0 σ : ℤˣ) : ℤ) • s := by
  classical
  rcases sq_eq_sq_of_galois σ hs with hσ | hσ
  · simp [quadChar, hσ]
  · have hne : -s ≠ s := by
      intro h'
      have : (2 : Qbar) * s = 0 := by linear_combination -h'
      exact hs0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
    simp [quadChar, hσ, hne]

omit [IsAlgClosed Qbar] in
/-- **The kernel of a quadratic character is open** (PROVED): it is the stabilizer of `s`. -/
theorem isOpen_ker_quadChar (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) :
    IsOpen ((quadChar s hs hs0).ker : Set Gal(Qbar/ℚ)) := by
  classical
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(Qbar/ℚ) s) ?_
    (stabilizer_isOpen_of_isIntegral s)
  intro σ hσ
  rw [MonoidHom.mem_ker]
  have : σ s = s := hσ
  simp [quadChar, this]

end ZInQ.Manuscript.RC.Even

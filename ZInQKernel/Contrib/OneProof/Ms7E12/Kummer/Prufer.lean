import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Prüfer `2`-groups from a generating sequence

A **Prüfer sequence** in an additive group `D` is a sequence `c : ℕ → D` with `2 c_{n+1} = c_n`,
which generates `D` (every element is `a c_n` for some `a : ℤ`, `n : ℕ`) and whose relations are
exactly `a c_n = 0 ↔ 2^n ∣ a`. Any two groups with a Prüfer sequence are isomorphic
(`PruferSeq.equiv`), and `ℚ₂/ℤ₂` has one (`pruferSeqQ2Z2`, `c_n = [2^{-n}]`). This is the
group-theoretic input to the rank-one Kummer statement: the image of `A(ℚ) ⊗ ℚ₂/ℤ₂` in the Selmer
group has a Prüfer sequence (the classes of compatible `2^n`-division points of a generator).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

/-- **A Prüfer `2`-sequence** in `D`: `2 c_{n+1} = c_n`, every element is `a c_n`, and
`a c_n = 0 ↔ 2^n ∣ a`. Kind: definition (data). -/
structure PruferSeq (D : Type*) [AddCommGroup D] where
  /-- the generators -/
  c : ℕ → D
  /-- halving -/
  step : ∀ n, (2 : ℤ) • c (n + 1) = c n
  /-- generation -/
  span : ∀ d : D, ∃ (a : ℤ) (n : ℕ), d = a • c n
  /-- the relations -/
  ker : ∀ (a : ℤ) (n : ℕ), a • c n = 0 ↔ (2 : ℤ) ^ n ∣ a

namespace PruferSeq

variable {D D' : Type*} [AddCommGroup D] [AddCommGroup D'] (S : PruferSeq D) (S' : PruferSeq D')

/-- Lifting along the sequence: `c_n = 2^k c_{n+k}`. PROVED. -/
theorem c_lift (n k : ℕ) : S.c n = ((2 : ℤ) ^ k) • S.c (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, ← Nat.add_assoc, ← S.step (n + k), smul_smul, pow_succ]

/-- `a c_n` rewritten at the index `n + m`. PROVED. -/
theorem smul_c_lift (a : ℤ) (n m : ℕ) : a • S.c n = (a * 2 ^ m) • S.c (n + m) := by
  rw [S.c_lift n m, smul_smul]

/-- **Equality of two multiples**, in terms of integers only. PROVED. -/
theorem smul_c_eq_iff (a a' : ℤ) (n n' : ℕ) :
    a • S.c n = a' • S.c n' ↔ (2 : ℤ) ^ (n + n') ∣ a * 2 ^ n' - a' * 2 ^ n := by
  rw [S.smul_c_lift a n n', S.smul_c_lift a' n' n, Nat.add_comm n' n, ← sub_eq_zero, ← sub_smul,
    S.ker]

/-- The chosen coefficient of an element. -/
def coef (d : D) : ℤ := Classical.choose (S.span d)

/-- The chosen index of an element. -/
def idx (d : D) : ℕ := Classical.choose (Classical.choose_spec (S.span d))

theorem coef_spec (d : D) : d = S.coef d • S.c (S.idx d) :=
  Classical.choose_spec (Classical.choose_spec (S.span d))

/-- The transfer map `D → D'`, `a c_n ↦ a c'_n`, as a function. -/
def toFun' (d : D) : D' := S.coef d • S'.c (S.idx d)

/-- The transfer map on a representative. PROVED. -/
theorem toFun'_spec {d : D} {a : ℤ} {n : ℕ} (h : d = a • S.c n) : S.toFun' S' d = a • S'.c n := by
  have e : S.coef d • S.c (S.idx d) = a • S.c n := (S.coef_spec d).symm.trans h
  exact (S'.smul_c_eq_iff _ _ _ _).2 ((S.smul_c_eq_iff _ _ _ _).1 e)

/-- **The transfer homomorphism** `D → D'`, `a c_n ↦ a c'_n`. Kind: definition. -/
def transfer : D →+ D' where
  toFun := S.toFun' S'
  map_zero' := by
    rw [S.toFun'_spec S' (a := 0) (n := 0) (by rw [zero_smul]), zero_smul]
  map_add' d₁ d₂ := by
    obtain ⟨a₁, n₁, rfl⟩ := S.span d₁
    obtain ⟨a₂, n₂, rfl⟩ := S.span d₂
    have h₁ := S.smul_c_lift a₁ n₁ n₂
    have h₂ := S.smul_c_lift a₂ n₂ n₁
    rw [Nat.add_comm n₂ n₁] at h₂
    rw [S.toFun'_spec S' h₁, S.toFun'_spec S' h₂,
      S.toFun'_spec S' (show a₁ • S.c n₁ + a₂ • S.c n₂ =
        (a₁ * 2 ^ n₂ + a₂ * 2 ^ n₁) • S.c (n₁ + n₂) by rw [h₁, h₂, add_smul]), add_smul]

theorem transfer_apply (a : ℤ) (n : ℕ) : S.transfer S' (a • S.c n) = a • S'.c n :=
  S.toFun'_spec S' rfl

/-- **Two groups with Prüfer sequences are isomorphic.** Kind: definition. PROVED. -/
def equiv : D ≃+ D' where
  toFun := S.transfer S'
  invFun := S'.transfer S
  left_inv d := by
    obtain ⟨a, n, rfl⟩ := S.span d
    rw [transfer_apply, transfer_apply]
  right_inv d := by
    obtain ⟨a, n, rfl⟩ := S'.span d
    rw [transfer_apply, transfer_apply]
  map_add' := (S.transfer S').map_add

end PruferSeq

/-! ### `ℚ₂/ℤ₂` -/

/-- `ℚ₂/ℤ₂`, spelled as the quotient of `ℚ₂` by the additive subgroup of `ℤ₂`. -/
abbrev Q2Z2' : Type := ℚ_[2] ⧸ (PadicInt.subring 2).toAddSubgroup

theorem norm_two_padic : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  have := Padic.norm_p (p := 2)
  exact_mod_cast this

theorem norm_mul_two_pow_inv (x : ℚ_[2]) (n : ℕ) :
    ‖x * ((2 : ℚ_[2]) ^ n)⁻¹‖ = ‖x‖ * (2 : ℝ) ^ n := by
  rw [norm_mul, norm_inv, norm_pow, norm_two_padic, inv_pow, inv_inv]

/-- `mk x = 0` in `ℚ₂/ℤ₂` iff `‖x‖ ≤ 1`. PROVED. -/
theorem mk_eq_zero_iff (x : ℚ_[2]) :
    (QuotientAddGroup.mk x : Q2Z2') = 0 ↔ ‖x‖ ≤ 1 := by
  rw [QuotientAddGroup.eq_zero_iff]
  exact PadicInt.mem_subring_iff 2

/-- **The Prüfer sequence of `ℚ₂/ℤ₂`**: `c_n = [2^{-n}]`. Kind: definition. PROVED. -/
def pruferSeqQ2Z2 : PruferSeq Q2Z2' where
  c n := QuotientAddGroup.mk (((2 : ℚ_[2]) ^ n)⁻¹)
  step n := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    congr 1
    rw [pow_succ, mul_inv]
    push_cast
    field_simp
  span d := by
    induction d using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
      have hy : ‖x * (2 : ℚ_[2]) ^ n‖ ≤ 1 := by
        rw [norm_mul, norm_pow, norm_two_padic, inv_pow]
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hn.le
      set y : ℤ_[2] := ⟨x * (2 : ℚ_[2]) ^ n, hy⟩ with hydef
      refine ⟨(PadicInt.appr y n : ℤ), n, ?_⟩
      have hspec := PadicInt.appr_spec n y
      rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hspec
      rw [← QuotientAddGroup.mk_zsmul, eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
        mk_eq_zero_iff]
      have hcoe : (((y - (PadicInt.appr y n : ℤ_[2]) : ℤ_[2])) : ℚ_[2]) =
          x * (2 : ℚ_[2]) ^ n - (PadicInt.appr y n : ℚ_[2]) := by
        rw [PadicInt.coe_sub, PadicInt.coe_natCast]
      have e : ((PadicInt.appr y n : ℤ) • ((2 : ℚ_[2]) ^ n)⁻¹ - x) =
          -((x * (2 : ℚ_[2]) ^ n - (PadicInt.appr y n : ℚ_[2])) * ((2 : ℚ_[2]) ^ n)⁻¹) := by
        rw [zsmul_eq_mul]
        push_cast
        field_simp
        ring
      rw [e, norm_neg, norm_mul_two_pow_inv, ← hcoe, PadicInt.norm_coe]
      calc ‖y - (PadicInt.appr y n : ℤ_[2])‖ * (2 : ℝ) ^ n
          ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := by
            gcongr
            exact_mod_cast hspec
        _ = 1 := by
            rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  ker a n := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mk_eq_zero_iff, norm_mul_two_pow_inv]
    have h : ((2 : ℤ) ^ n ∣ a) ↔ ‖(a : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      have h0 := Padic.norm_int_le_pow_iff_dvd (p := 2) a n
      push_cast at h0
      exact h0.symm
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    rw [h, zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ hpos]

/-- `ℚ₂/ℤ₂` is divisible: divide a representative in the field `ℚ₂`. Kind: definition. -/
instance divisibleByQ2Z2' : DivisibleBy Q2Z2' ℤ where
  div q n := QuotientAddGroup.mk (Quotient.out q / (n : ℚ_[2]))
  div_zero q := by simp
  div_cancel {n} q hn := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]
    exact Quotient.out_eq q

/-- **`ℚ₂/ℤ₂` is an injective `ℤ`-module** (Baer's criterion for divisible groups). PROVED. -/
theorem injective_Q2Z2' : Module.Injective ℤ Q2Z2' :=
  (Module.Baer.of_divisible Q2Z2').injective

end ZInQ.Contrib.OneProof.Ms7E12

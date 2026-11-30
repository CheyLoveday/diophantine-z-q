import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3Final
import ZInQKernel.Contrib.OneProof.RC.Even.CycConjSign

/-!
# Theorem 5.3, Lane RC11-even: the period sign link `χ_h(−1) = sign h` (PROVED)

`ZD.KatoSignLink χ h` (lane (d)) asks that `χ(−1) = sign h` for the Dirichlet character `χ` of
the quadratic field `ℚ(√h)`, read through a `ℚ`-valued character `χK` on `(ℤ/D)ˣ` and a square root
`s ∈ ℚ(ζ_D)` of `h` with `σ_{−1}(s) = χK(−1) · s`. Here `σ_{−1} = cycSigma D (−1)` inverts `ζ_D`,
so through any embedding `ℚ(ζ_D) → ℂ` it is complex conjugation (`CycSign.comp_eq_conj_of_inv`),
and `σ_{−1}(√h) = sign(h) · √h` (`CycSign.smul_eq_sign_of_inv`). This removes `KatoSignLink` as a
binder.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-- `σ_b ζ = ζ ^ b` (PROVED). -/
theorem cycSigma_zeta (m : ℕ) [NeZero m] (b : (ZMod m)ˣ) :
    cycSigma m b (cycZeta m) = cycZeta m ^ ((b : ZMod m)).val := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hζ : IsPrimitiveRoot (cycZeta m) m :=
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  rw [← hζ.autToPow_spec ℚ (cycSigma m b)]
  congr 3
  have hb := (IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m)))).apply_symm_apply b
  rw [IsCyclotomicExtension.autEquivPow_apply] at hb
  exact hb

/-- A primitive `m`-th root to the power `val (−1)` is its inverse (PROVED). -/
theorem pow_val_neg_one_eq_inv {m : ℕ} [NeZero m] {L : Type*} [Field L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) : ζ ^ (((-1 : (ZMod m)ˣ) : ZMod m)).val = ζ⁻¹ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  have hdvd : m ∣ (((-1 : (ZMod m)ˣ) : ZMod m)).val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id, Units.val_neg, Units.val_one]
    ring
  have h1 : ζ ^ (((-1 : (ZMod m)ˣ) : ZMod m)).val * ζ = 1 := by
    rw [← pow_succ]
    exact (hζ.pow_eq_one_iff_dvd _).mpr hdvd
  exact eq_inv_of_mul_eq_one_left h1

/-- `σ_{−1} ζ = ζ⁻¹` (PROVED). -/
theorem cycSigma_neg_one_zeta (m : ℕ) [NeZero m] :
    cycSigma m (-1) (cycZeta m) = (cycZeta m)⁻¹ := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  rw [cycSigma_zeta]
  exact pow_val_neg_one_eq_inv (IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ))

/-- **The period sign link** (PROVED): if `χ` is `χK` read in `ℂ`, `s² = h ≠ 0` and
`σ_{−1}(s) = χK(−1) · s`, then `χ(−1) = sign h`. -/
theorem ZD.katoSignLink_of_quad {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (χK : (ZMod D)ˣ →* ℚˣ) (hχ : ∀ b : (ZMod D)ˣ, χ b = (((χK b : ℚˣ) : ℚ) : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) {s : CyclotomicField D ℚ} (hs : s ≠ 0) {h : ℤ}
    (hh : h ≠ 0) (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (hσ : cycSigma D (-1) s = ((χK (-1) : ℚˣ) : ℚ) • s) : ZD.KatoSignLink χ h := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  have hc := CycSign.smul_eq_sign_of_inv hζ (cycSigma D (-1)).toAlgHom
    (cycSigma_neg_one_zeta D) ι hs (h := (h : ℚ)) (by exact_mod_cast hh)
    (by rw [hs2]; simp) hσ
  have h1 : χ (-1) = (((χK (-1) : ℚˣ) : ℚ) : ℂ) := by
    have := hχ (-1)
    simpa using this
  unfold ZD.KatoSignLink
  rw [h1, hc]
  by_cases hp : 0 < h
  · have hq : (0 : ℚ) < h := by exact_mod_cast hp
    simp [hp, hq]
  · have hq : ¬ (0 : ℚ) < h := by exact_mod_cast hp
    simp [hp, hq]

/-- `σ_b s = ± s` for a square root `s` of a rational number (PROVED). -/
theorem cycSigma_sqrt_eq_or {D : ℕ} [NeZero D] (b : (ZMod D)ˣ) {s : CyclotomicField D ℚ} {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) :
    cycSigma D b s = s ∨ cycSigma D b s = -s := by
  have h1 : (cycSigma D b s) ^ 2 = s ^ 2 := by
    rw [← map_pow, hs2, AlgEquiv.commutes]
  have h2 : (cycSigma D b s - s) * (cycSigma D b s + s) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Or.inl (sub_eq_zero.mp h3)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h3)

open Classical in
/-- **The quadratic character of `s`** on `(ℤ/D)ˣ`: `σ_b s = χ(b) · s` (`s² ∈ ℚ`, `s ≠ 0`). -/
def cycQuadChar (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) : (ZMod D)ˣ →* ℚˣ where
  toFun b := if cycSigma D b s = s then 1 else -1
  map_one' := by
    have : cycSigma D 1 s = s := by simp [cycSigma]
    simp [this]
  map_mul' b b' := by
    have hneg : -s ≠ s := by
      intro h
      apply hs
      have : (2 : CyclotomicField D ℚ) * s = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
    have hmul : cycSigma D (b * b') s = cycSigma D b (cycSigma D b' s) := by
      simp [cycSigma, map_mul]
    rcases cycSigma_sqrt_eq_or b hs2 with h1 | h1 <;>
    rcases cycSigma_sqrt_eq_or b' hs2 with h2 | h2
    · simp [hmul, h1, h2]
    · simp [hmul, h1, h2, map_neg, hneg]
    · simp [hmul, h1, h2, hneg]
    · simp [hmul, h1, h2, map_neg, hneg]

/-- `σ_b s = χ(b) · s` for the quadratic character of `s` (PROVED). -/
theorem cycSigma_eq_cycQuadChar_smul {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0)
    {q : ℚ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (b : (ZMod D)ˣ) :
    cycSigma D b s = (((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ)) • s := by
  classical
  rcases cycSigma_sqrt_eq_or b hs2 with h1 | h1
  · simp only [cycQuadChar, h1, MonoidHom.coe_mk, OneHom.coe_mk, ite_true, Units.val_one]
    exact (one_smul ℚ s).symm
  · have hneg : -s ≠ s := by
      intro h
      apply hs
      have : (2 : CyclotomicField D ℚ) * s = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
    simp only [cycQuadChar, h1, hneg, MonoidHom.coe_mk, OneHom.coe_mk, ite_false, Units.val_neg,
      Units.val_one]
    exact (neg_one_smul ℚ s).symm

/-- The `ℂ`-valued Dirichlet character of `cycQuadChar`. -/
def cycQuadDirichlet (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) : DirichletCharacter ℂ D :=
  MulChar.ofUnitHom ((Units.map (Rat.castHom ℂ).toMonoidHom).comp (cycQuadChar D s hs q hs2))

/-- `χ(b) = χK(b)` read in `ℂ` (PROVED). -/
theorem cycQuadDirichlet_apply {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (b : (ZMod D)ˣ) :
    cycQuadDirichlet D s hs q hs2 b = (((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) : ℂ) := by
  simp [cycQuadDirichlet]

/-- **`KatoSignLink` for the quadratic character of `s`** (PROVED): for `s ∈ ℚ(ζ_D)` with
`s² = h ≠ 0`, `χ := cycQuadDirichlet D s` satisfies `χ(−1) = sign h`. -/
theorem ZD.katoSignLink_cycQuad {D : ℕ} [NeZero D] (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ)
    {s : CyclotomicField D ℚ} (hs : s ≠ 0) {h : ℤ} (hh : h ≠ 0)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) (h : ℚ)) :
    ZD.KatoSignLink (cycQuadDirichlet D s hs (h : ℚ) hs2) h :=
  ZD.katoSignLink_of_quad (cycQuadDirichlet D s hs (h : ℚ) hs2) (cycQuadChar D s hs (h : ℚ) hs2)
    (cycQuadDirichlet_apply hs hs2) ι hs hh (by rw [hs2]; simp)
    (cycSigma_eq_cycQuadChar_smul hs hs2 (-1))

end ZInQ.Manuscript.RC.Even.ExpStar

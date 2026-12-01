import ZInQKernel.Contrib.OneProof.RC.CMField2.Diagonal
import ZInQKernel.Contrib.OneProof.RC.CMField2.Lattices
import ZInQKernel.Contrib.OneProof.RC.CMField2.Integrality
import ZInQKernel.Contrib.OneProof.RC.CMField2.Cyclic

/-!
# A lattice with a non-integral multiplier has an integral `j`-invariant

If `α ∉ ℤ` and `α Λ ⊆ Λ` for a period lattice `Λ`, then `j(Λ)` is an algebraic integer.

Proof. Write `α ω₁ = a ω₁ + b ω₂`, `α ω₂ = c ω₁ + d ω₂`. Since `α ∉ ℤ`, `b ≠ 0`, and
`τ = ω₂ / ω₁` is a non-real root of `b X² + (a - d) X - c`, whose discriminant
`D = (a - d)² + 4 b c` is therefore negative. Put `β = k + α - a` with `k = 1 + b² M` and `M` large.
Then `β Λ ⊆ Λ`, `β ω₁ = k ω₁ + b ω₂` has coprime coordinates (so `Λ / β Λ` is cyclic), and
`[Λ : β Λ] = |β|² = k² + (d - a) k - b c`, which lies strictly between two consecutive squares
because `4 [Λ : β Λ] = (2k + d - a)² - D` with `0 < -D ≤ 2k + d - a`. The cyclic self-isogeny
criterion `isIntegral_jLattice_of_cyclicSelf` (non-square index, `j(β Λ) = j(Λ)`) concludes.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R6b

open PeriodPair

/-- The first period of a period pair is nonzero. -/
theorem omega1_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

/-- The period ratio `ω₂ / ω₁` is not real. -/
theorem ratio_im_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro him
  have hω₁ := omega1_ne_zero L
  have key : (L.ω₂ / L.ω₁).re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    have hre : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := by
      apply Complex.ext <;> simp [him]
    rw [Complex.real_smul, Complex.real_smul, hre]
    field_simp
    push_cast
    ring
  have := (LinearIndependent.pair_iff.mp L.indep) _ _ key
  norm_num at this

/-- Integer coordinates with respect to `ω₁, ω₂` are unique. -/
theorem coords_unique (L : PeriodPair) {m n m' n' : ℤ}
    (h : (m : ℂ) * L.ω₁ + n * L.ω₂ = m' * L.ω₁ + n' * L.ω₂) : m = m' ∧ n = n' := by
  have key : ((m - m' : ℤ) : ℝ) • L.ω₁ + ((n - n' : ℤ) : ℝ) • L.ω₂ = 0 := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h
  have := (LinearIndependent.pair_iff.mp L.indep) _ _ key
  constructor
  · have h1 : ((m - m' : ℤ) : ℝ) = 0 := this.1
    exact_mod_cast (sub_eq_zero.mp (by exact_mod_cast h1))
  · have h2 : ((n - n' : ℤ) : ℝ) = 0 := this.2
    exact_mod_cast (sub_eq_zero.mp (by exact_mod_cast h2))

/-- A non-real root of an integral quadratic `b X² + e X + f` with `b ≠ 0` has negative
discriminant. -/
theorem disc_neg_of_root {b e f : ℤ} (hb : b ≠ 0) {τ : ℂ} (hτ : τ.im ≠ 0)
    (hq : (b : ℂ) * τ ^ 2 + (e : ℂ) * τ + (f : ℂ) = 0) : e ^ 2 - 4 * b * f < 0 := by
  by_contra hD0
  have hD := not_lt.mp hD0
  set w : ℂ := 2 * b * τ + e with hw
  have hw2 : w ^ 2 = ((e ^ 2 - 4 * b * f : ℤ) : ℂ) := by
    push_cast
    have : w ^ 2 = 4 * b * ((b : ℂ) * τ ^ 2 + (e : ℂ) * τ + (f : ℂ)) + e ^ 2 - 4 * b * f := by
      rw [hw]; ring
    rw [this, hq]; ring
  have him : w.im = 2 * b * τ.im := by rw [hw]; simp
  have hwim : w.im ≠ 0 := by
    rw [him]
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    positivity
  have h_im := congrArg Complex.im hw2
  have h_re := congrArg Complex.re hw2
  simp only [sq, Complex.mul_im, Complex.mul_re, Complex.intCast_im, Complex.intCast_re]
    at h_im h_re
  have hre0 : w.re = 0 := by
    rcases mul_eq_zero.mp (by linarith : w.re * w.im = 0) with h | h
    · exact h
    · exact absurd h hwim
  rw [hre0] at h_re
  have hpos : 0 < w.im * w.im := mul_self_pos.mpr hwim
  have : ((e ^ 2 - 4 * b * f : ℤ) : ℝ) ≥ 0 := by exact_mod_cast hD
  push_cast at this h_re
  nlinarith

/-- If `0 < -D ≤ s` then `s² - D` is not four times a square. -/
theorem not_four_mul_sq {s D r : ℤ} (hD : D < 0) (hs : -D ≤ s) (h : 4 * r ^ 2 = s ^ 2 - D) :
    False := by
  have hs0 : 0 < s := by linarith
  have hr2 : s ^ 2 < (2 * |r|) ^ 2 := by
    have : (2 * |r|) ^ 2 = 4 * r ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith
  have hlt : s < 2 * |r| := by
    have h2 : 0 ≤ 2 * |r| := by positivity
    nlinarith [abs_nonneg r]
  have hle : s + 1 ≤ 2 * |r| := by linarith
  have : (s + 1) ^ 2 ≤ (2 * |r|) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) hle
  have hsq : (2 * |r|) ^ 2 = 4 * r ^ 2 := by rw [mul_pow, sq_abs]; ring
  nlinarith

/-- **A period lattice with a non-integral multiplier has an integral `j`-invariant.** -/
theorem isIntegral_jLattice_of_multiplier (L : PeriodPair) (α : ℂ)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hαZ : ∀ n : ℤ, α ≠ n) :
    IsIntegral ℤ L.jLattice := by
  have hω₁ := omega1_ne_zero L
  obtain ⟨a, b, h1⟩ := mem_lattice.1 (hα _ L.ω₁_mem_lattice)
  obtain ⟨c, d, h2⟩ := mem_lattice.1 (hα _ L.ω₂_mem_lattice)
  have hτ := ratio_im_ne_zero L
  set τ := L.ω₂ / L.ω₁ with hτdef
  have hω₂ : L.ω₂ = τ * L.ω₁ := by rw [hτdef]; field_simp
  -- `b ≠ 0`, otherwise `α = a`
  have hb : b ≠ 0 := by
    intro hb0
    subst hb0
    simp at h1
    rcases h1 with h | h
    · exact hαZ a h.symm
    · exact hω₁ h
  have hα1 : α = a + b * τ := by
    rw [hω₂] at h1
    apply mul_right_cancel₀ hω₁
    rw [← h1]; ring
  have hα2 : α * τ = c + d * τ := by
    rw [hω₂] at h2
    apply mul_right_cancel₀ hω₁
    rw [mul_assoc, ← h2]; ring
  have hq : (b : ℂ) * τ ^ 2 + ((a - d : ℤ) : ℂ) * τ + ((-c : ℤ) : ℂ) = 0 := by
    rw [hα1] at hα2
    push_cast
    linear_combination hα2
  -- the discriminant `D = (a - d)² + 4 b c` is negative
  set D : ℤ := (a - d) ^ 2 - 4 * b * (-c) with hDdef
  have hD : D < 0 := disc_neg_of_root hb hτ hq
  set e : ℤ := d - a with hedef
  -- the auxiliary integer `k`
  set M : ℤ := |e| + |D| + 1 with hMdef
  set k : ℤ := 1 + b ^ 2 * M with hkdef
  have hb2 : 1 ≤ b ^ 2 := by
    have : 0 < b ^ 2 := by positivity
    linarith
  have hM : 1 ≤ M := by rw [hMdef]; have := abs_nonneg e; have := abs_nonneg D; linarith
  have hkM : M + 1 ≤ k := by
    rw [hkdef]; nlinarith
  have hs : -D ≤ 2 * k + e := by
    have h1' : -D ≤ |D| := neg_le_abs D
    have h2' : -|e| ≤ e := neg_abs_le e
    rw [hMdef] at hkM
    linarith
  -- the multiplier `β = k + α - a`
  set β : ℂ := k + α - a with hβdef
  have hβτ : β = k + b * τ := by rw [hβdef, hα1]; ring
  have hβim : β.im = b * τ.im := by rw [hβτ]; simp
  have hβ0 : β ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    rw [hβim] at this
    simp at this
    rcases this with h | h
    · exact hb (by exact_mod_cast h)
    · exact hτ h
  have hβmul : ∀ l ∈ L.lattice, β * l ∈ L.lattice := by
    intro l hl
    have e1 : β * l = (k - a : ℤ) • l + α * l := by
      rw [hβdef, zsmul_eq_mul]; push_cast; ring
    rw [e1]
    have hsm : (k - a : ℤ) • l ∈ L.lattice := L.lattice.smul_mem (k - a) hl
    exact L.lattice.add_mem hsm (hα l hl)
  set u : ℂˣ := Units.mk0 β hβ0 with hudef
  set L' : PeriodPair := L.scale u with hL'def
  have hu : (u : ℂ) = β := rfl
  -- `β Λ ⊆ Λ`
  have hsub : L'.lattice ≤ L.lattice := by
    intro x hx
    obtain ⟨m, n, hmn⟩ := mem_lattice.1 hx
    have hx' : x = β * ((m : ℂ) * L.ω₁ + n * L.ω₂) := by
      rw [← hmn, hL'def, scale_ω₁, scale_ω₂, hu]; ring
    rw [hx']
    exact hβmul _ (mem_lattice.2 ⟨m, n, rfl⟩)
  -- `|β|² = k² + e k - b c`
  have hnorm : Complex.normSq β = ((k ^ 2 + e * k - b * c : ℤ) : ℝ) := by
    have hqre := congrArg Complex.re hq
    have hqim := congrArg Complex.im hq
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.zero_re, Complex.zero_im, zero_mul,
      add_zero, sub_zero] at hqre hqim
    have hecast : (e : ℝ) = (d : ℝ) - (a : ℝ) := by rw [hedef]; push_cast; ring
    have hx : 2 * (b : ℝ) * τ.re = (e : ℝ) := by
      have : τ.im * (2 * b * τ.re + ((a : ℝ) - d)) = 0 := by
        push_cast at hqim
        linear_combination hqim
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hτ
      · rw [hecast]; linarith
    rw [Complex.normSq_apply, hβτ]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_add]
    push_cast at hqre ⊢
    linear_combination ((k : ℝ) + b * τ.re) * hx - (b : ℝ) * hqre + (b : ℝ) * τ.re * hecast
  -- the index
  set N : ℕ := L.sublatticeIndex L' with hNdef
  have hNcast : (N : ℝ) = Complex.normSq β := by
    rw [hNdef, hL'def]
    exact ZInQ.Manuscript.RC.CMField2.cast_sublatticeIndex_scale L u hsub
  have hNint : (N : ℤ) = k ^ 2 + e * k - b * c := by
    have : ((N : ℤ) : ℝ) = ((k ^ 2 + e * k - b * c : ℤ) : ℝ) := by
      rw [← hnorm, ← hNcast]; push_cast; rfl
    exact_mod_cast this
  have h4N : 4 * (N : ℤ) = (2 * k + e) ^ 2 - D := by
    rw [hNint, hDdef, hedef]; ring
  have hNpos : 0 < N := by
    have : 0 < 4 * (N : ℤ) := by rw [h4N]; nlinarith
    omega
  have : NeZero N := ⟨hNpos.ne'⟩
  have hNsq : ¬ IsSquare N := by
    rintro ⟨r, hr⟩
    have hr' : 4 * (r : ℤ) ^ 2 = (2 * k + e) ^ 2 - D := by
      rw [← h4N, hr]; push_cast; ring
    exact not_four_mul_sq hD hs hr'
  -- `Λ / β Λ` is cyclic: `β ω₁ = k ω₁ + b ω₂` has coprime coordinates
  have hβω₁ : β * L.ω₁ = (k : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ := by
    rw [hβdef, hα1, hω₂]; ring
  have hcyc : IsAddCyclic (L.sublatticeQuotient L') := by
    apply ZInQ.Manuscript.RC.CMField2.isAddCyclic_sublatticeQuotient_of_primitive L L' hsub
    intro k₀ hk₀ hall
    obtain ⟨y, hy, hxy⟩ := hall L'.ω₁ L'.ω₁_mem_lattice
    obtain ⟨m, n, hmn⟩ := mem_lattice.1 hy
    have hL'ω₁ : L'.ω₁ = β * L.ω₁ := by rw [hL'def, scale_ω₁, hu]
    have heq : (k : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ =
        ((k₀ * m : ℤ) : ℂ) * L.ω₁ + ((k₀ * n : ℤ) : ℂ) * L.ω₂ := by
      rw [← hβω₁, ← hL'ω₁, hxy, ← hmn]
      simp only [zsmul_eq_mul]
      push_cast; ring
    obtain ⟨hk1, hb1⟩ := coords_unique L heq
    have hdvd_k : (k₀ : ℤ) ∣ k := ⟨m, hk1⟩
    have hdvd_b : (k₀ : ℤ) ∣ b := ⟨n, hb1⟩
    have hdvd_1 : (k₀ : ℤ) ∣ 1 := by
      have : (k₀ : ℤ) ∣ b ^ 2 * M := Dvd.dvd.mul_right (Dvd.dvd.pow hdvd_b two_ne_zero) M
      have h' : (1 : ℤ) = k - b ^ 2 * M := by rw [hkdef]; ring
      rw [h']
      exact dvd_sub hdvd_k this
    have : (k₀ : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd_1
    omega
  have hj : L'.jLattice = L.jLattice := by
    rw [hL'def]
    exact ZInQ.Manuscript.RC.CMField2.jLattice_scale L u
  exact ZInQ.Manuscript.RC.CMField2.isIntegral_jLattice_of_cyclicSelf N hNsq L L'
    (fun x hx => hsub hx) rfl hcyc hj

/-- Contrapositive: a lattice whose `j`-invariant is not an algebraic integer has only integral
multipliers. -/
theorem multiplier_int_of_not_isIntegral (L : PeriodPair) (hj : ¬ IsIntegral ℤ L.jLattice)
    (α : ℂ) (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) : ∃ n : ℤ, α = n := by
  by_contra h
  exact hj (isIntegral_jLattice_of_multiplier L α hα (fun n hn => h ⟨n, hn⟩))

end ZInQ.Contrib.OneProof.Ms7Mx.R6b

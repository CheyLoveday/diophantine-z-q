import ZInQKernel.Contrib.CloudB3RC53.Calibration.EdixhovenModel
import ZInQKernel.Contrib.CloudB3RC53.Calibration.Bookkeeping
import ZInQKernel.Contrib.OneProof.Eq35Leaf.Pinned

/-!
# The canonical component numbers at the primes of the companion (`hcB`)

Manuscript `diophantine_zq.tex`, tex 4000–4001, 4036–4040, 4117–4140: at a prime `p ∣ k` of the
companion the component number `c_B(p)` of `ℬ = E^{(h)} × E^{(hk)}` is `|Ẽ^{(h)}(𝔽_p)[2]| = 4`.
The reduction of the integral model `y² = x(x − hℓ)(x + 3hℓ)` (`E0Z`) at `p ∤ 6hℓ` has the three
distinct roots `0, hℓ, −3hℓ`, so its two-torsion has four points.

* `card_twoTorsion_E0Z_red` (PROVED): `|Ẽ(𝔽_p)[2]| = 4` for that reduction;
* `cBcanonical_eq_four` (PROVED): `cBcanonical ℓ h p = 2²` at `p ∤ 6hℓ`;
* `not_dvd_six_mul_of_rough` (PROVED): a prime of a rough companion `k` does not divide `6hℓ`,
  when the fixed support contains `S₀(ℓ) = {2, 3} ∪ primes(ℓ)`;
* **`hcB_of_rough`**, **`hcB_ringInstance`** (PROVED): the field `hcB` of the ring-instance
  calibration inputs at every rough companion, under that support condition.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MG

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Calibration WeierstrassCurve
open ZInQ.Manuscript.RC.Wiring

/-- A prime `p ∤ 6hℓ` divides none of `hℓ`, `2`, `3`. Kind: PROVED. -/
theorem not_dvd_of_not_dvd_six_mul {ℓ : ℕ} {h : ℤ} {p : ℕ} (hp6 : ¬ (p : ℤ) ∣ 6 * h * ℓ) :
    ¬ (p : ℤ) ∣ h * ℓ ∧ ¬ (p : ℤ) ∣ 2 ∧ ¬ (p : ℤ) ∣ 3 := by
  refine ⟨fun hd => hp6 ?_, fun hd => hp6 ?_, fun hd => hp6 ?_⟩
  · exact hd.trans ⟨6, by ring⟩
  · exact hd.trans ⟨3 * h * ℓ, by ring⟩
  · exact hd.trans ⟨2 * h * ℓ, by ring⟩

/-- **The two-torsion of the reduction of `E0Z` at `p ∤ 6hℓ` has four points** (the roots
`0, hℓ, −3hℓ` of `x(x − hℓ)(x + 3hℓ)` are distinct mod `p`). Kind: PROVED. -/
theorem card_twoTorsion_E0Z_red (ℓ : ℕ) (h : ℤ) {p : ℕ} (hp : p.Prime)
    (hp6 : ¬ (p : ℤ) ∣ 6 * h * ℓ) :
    have := Fact.mk hp
    Nat.card (AddSubgroup.torsionBy (goodModelE0 ℓ h hp hp6).red.toAffine.Point (2 : ℕ)) = 4 := by
  intro this
  classical
  obtain ⟨hhl, h2, h3⟩ := not_dvd_of_not_dvd_six_mul hp6
  set W := (goodModelE0 ℓ h hp hp6).red with hW
  have : W.IsElliptic := isElliptic_red _
  have hz : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → ((n : ZMod p)) ≠ 0 := fun n hn h0 =>
    hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
  have hu2 : ((2 : ℤ) : ZMod p) ≠ 0 := hz 2 h2
  have hu3 : ((3 : ℤ) : ZMod p) ≠ 0 := hz 3 h3
  have huhl : ((h * ℓ : ℤ) : ZMod p) ≠ 0 := hz _ hhl
  have h2' : (2 : ZMod p) ≠ 0 := by simpa using hu2
  have h3' : (3 : ZMod p) ≠ 0 := by simpa using hu3
  have hhl' : (h : ZMod p) * (ℓ : ZMod p) ≠ 0 := by simpa using huhl
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  -- the coefficients of the reduction
  have ha₁ : W.a₁ = 0 := by simp [hW, GoodModelAt.red, goodModelE0, E0Z]
  have ha₂ : W.a₂ = 2 * (h : ZMod p) * (ℓ : ZMod p) := by
    simp [hW, GoodModelAt.red, goodModelE0, E0Z]
  have ha₃ : W.a₃ = 0 := by simp [hW, GoodModelAt.red, goodModelE0, E0Z]
  have ha₄ : W.a₄ = -3 * (h : ZMod p) ^ 2 * (ℓ : ZMod p) ^ 2 := by
    simp [hW, GoodModelAt.red, goodModelE0, E0Z]
  have ha₆ : W.a₆ = 0 := by simp [hW, GoodModelAt.red, goodModelE0, E0Z]
  -- the three roots of the two-torsion polynomial
  have hroot : ∀ x : ZMod p, x * (x - (h : ZMod p) * ℓ) * (x + 3 * (h : ZMod p) * ℓ) = 0 →
      (WeierstrassCurve.twoTorsionPolynomial W.toAffine).toPoly.IsRoot x := by
    intro x hx
    simp only [Polynomial.IsRoot, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    change 4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 + 2 * (2 * W.a₄ + W.a₁ * W.a₃) * x +
      (W.a₃ ^ 2 + 4 * W.a₆) = 0
    rw [ha₁, ha₂, ha₃, ha₄, ha₆]
    linear_combination 4 * hx
  have pt : ∀ x : ZMod p, x * (x - (h : ZMod p) * ℓ) * (x + 3 * (h : ZMod p) * ℓ) = 0 →
      ∃ P : AddSubgroup.torsionBy W.toAffine.Point (2 : ℕ), ∃ y, ∃ hy : W.toAffine.Nonsingular x y,
        (P : W.toAffine.Point) = WeierstrassCurve.Affine.Point.some x y hy := by
    intro x hx
    obtain ⟨y, hy, h2P⟩ :=
      (WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_iff (W := W.toAffine) ⟨h2'⟩ hΔ
        x).mp (hroot x hx)
    refine ⟨⟨WeierstrassCurve.Affine.Point.some x y hy, ?_⟩, y, hy, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff, two_nsmul]
    exact h2P
  obtain ⟨P₀, y₀, hy₀, hP₀⟩ := pt 0 (by ring)
  obtain ⟨P₁, y₁, hy₁, hP₁⟩ := pt ((h : ZMod p) * ℓ) (by ring)
  obtain ⟨P₂, y₂, hy₂, hP₂⟩ := pt (-3 * (h : ZMod p) * ℓ) (by ring)
  have hne01 : (0 : ZMod p) ≠ (h : ZMod p) * ℓ := fun e => hhl' e.symm
  have hne02 : (0 : ZMod p) ≠ -3 * (h : ZMod p) * ℓ := by
    intro e
    apply hhl'
    have : (3 : ZMod p) * ((h : ZMod p) * ℓ) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 h3'
    · exact h0
  have hne12 : (h : ZMod p) * ℓ ≠ -3 * (h : ZMod p) * ℓ := by
    intro e
    apply hhl'
    have : (2 : ZMod p) * (2 * ((h : ZMod p) * ℓ)) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 h2'
    · rcases mul_eq_zero.mp h0 with h0' | h0'
      · exact absurd h0' h2'
      · exact h0'
  -- four distinct elements of the two-torsion
  have hsome : ∀ (P : AddSubgroup.torsionBy W.toAffine.Point (2 : ℕ)) x y hy,
      (P : W.toAffine.Point) = WeierstrassCurve.Affine.Point.some x y hy → P ≠ 0 := by
    intro P x y hy hP h0
    rw [h0] at hP
    exact WeierstrassCurve.Affine.Point.some_ne_zero hy hP.symm
  have hx : ∀ (P Q : AddSubgroup.torsionBy W.toAffine.Point (2 : ℕ)) x y hy x' y' hy',
      (P : W.toAffine.Point) = WeierstrassCurve.Affine.Point.some x y hy →
      (Q : W.toAffine.Point) = WeierstrassCurve.Affine.Point.some x' y' hy' → x ≠ x' → P ≠ Q := by
    intro P Q x y hy x' y' hy' hP hQ hxx e
    rw [e, hQ] at hP
    exact hxx (WeierstrassCurve.Affine.Point.some.inj hP).1.symm
  have n0 := hsome _ _ _ _ hP₀
  have n1 := hsome _ _ _ _ hP₁
  have n2 := hsome _ _ _ _ hP₂
  have n01 := hx _ _ _ _ _ _ _ _ hP₀ hP₁ hne01
  have n02 := hx _ _ _ _ _ _ _ _ hP₀ hP₂ hne02
  have n12 := hx _ _ _ _ _ _ _ _ hP₁ hP₂ hne12
  let f : Fin 4 → AddSubgroup.torsionBy W.toAffine.Point (2 : ℕ) := ![0, P₀, P₁, P₂]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact absurd hij.symm n0 | exact absurd hij.symm n1 | exact absurd hij.symm n2
      | exact absurd hij n0 | exact absurd hij n1 | exact absurd hij n2
      | exact absurd hij n01 | exact absurd hij n02 | exact absurd hij n12
      | exact absurd hij.symm n01 | exact absurd hij.symm n02 | exact absurd hij.symm n12
  obtain ⟨t, ht, hcard⟩ := card_twoTorsion_eq_two_pow W (isUnit_iff_ne_zero.mpr h2')
  have hfin : Finite (AddSubgroup.torsionBy W.toAffine.Point (2 : ℕ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ two_ne_zero)
  have h4 : 4 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℕ)) := by
    have := Nat.card_le_card_of_injective f hf
    simpa using this
  rw [hcard] at h4 ⊢
  interval_cases t <;> simp_all

/-- **The canonical component number at `p ∤ 6hℓ` is `4`** (tex 4117–4140). Kind: PROVED. -/
theorem cBcanonical_eq_four (ℓ : ℕ) (h : ℤ) {p : ℕ} (hp : p.Prime)
    (hp6 : ¬ (p : ℤ) ∣ 6 * h * ℓ) : cBcanonical ℓ (h : ℚ) p = 2 ^ 2 := by
  have := Fact.mk hp
  have hM : Nonempty (GoodModelIso (qtwist (Ecurve ℓ) (h : ℚ)) p) :=
    ⟨(goodModelE0 ℓ h hp hp6).toIso⟩
  unfold cBcanonical
  split_ifs
  rw [card_twoTorsion_red_eq_of_iso _ (goodModelE0 ℓ h hp hp6).toIso]
  exact (card_twoTorsion_E0Z_red ℓ h hp hp6).trans (by norm_num)

/-- **A prime of a rough companion does not divide `6hℓ`** when the support contains
`S₀(ℓ) = {2, 3} ∪ primes(ℓ)` (tex 2343–2347, 2381, 2407). Kind: PROVED. -/
theorem not_dvd_six_mul_of_rough {ℓ : ℕ} (hℓ : 0 < ℓ) {W : WData ℓ} (hS0 : S0 ℓ ⊆ W.S)
    {h k : ℤ} (hr : W.IsRoughCompanion h k) (hh : h ≠ 0) {p : ℕ}
    (hp : p ∈ k.natAbs.primeFactors) : ¬ (p : ℤ) ∣ 6 * h * ℓ := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpk : (p : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hS : ∀ q ∈ W.S ∪ h.natAbs.primeFactors, ¬ (q : ℤ) ∣ k := fun q hq => (hr.2.2.2.1 q hq).2
  intro hd
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have h6 : (6 : ℤ) * h * ℓ = 2 * 3 * h * ℓ := by ring
  rw [h6] at hd
  rcases hpi.dvd_or_dvd hd with hd | hd
  · rcases hpi.dvd_or_dvd hd with hd | hd
    · rcases hpi.dvd_or_dvd hd with hd | hd
      · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (by exact_mod_cast hd)
        exact hS p (Finset.mem_union_left _ (hS0 (by simp [S0, this]))) hpk
      · have : p = 3 :=
          (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (by exact_mod_cast hd)
        exact hS p (Finset.mem_union_left _ (hS0 (by simp [S0, this]))) hpk
    · have : p ∈ h.natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hh⟩
      exact hS p (Finset.mem_union_right _ this) hpk
  · have : p ∈ ℓ.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpp, by exact_mod_cast hd, hℓ.ne'⟩
    exact hS p (Finset.mem_union_left _ (hS0 (by simp [S0, this]))) hpk

/-- **The field `hcB` at a rough companion** (tex 4000–4001, 4117–4140): every prime of `k` has
canonical component number `2²`. Kind: PROVED (under `S₀(ℓ) ⊆ W.S`). -/
theorem hcB_of_rough {ℓ : ℕ} (hℓ : 0 < ℓ) {W : WData ℓ} (hS0 : S0 ℓ ⊆ W.S) {h k : ℤ}
    (hr : W.IsRoughCompanion h k) (hh : h ≠ 0) :
    ∀ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p = 2 ^ 2 := fun _ hp =>
  cBcanonical_eq_four ℓ h (Nat.prime_of_mem_primeFactors hp)
    (not_dvd_six_mul_of_rough hℓ hS0 hr hh hp)

/-- **The field `hcB` at a ring instance** (PROVED, under `S₀(ℓ) ⊆ W.S`). -/
theorem hcB_ringInstance {ℓ : ℕ} (hℓ : 0 < ℓ) {W : WData ℓ} (hS0 : S0 ℓ ⊆ W.S)
    (r : Eq35Leaf.RingInstance W) (hne : r.h ≠ 0) :
    ∀ p ∈ r.k.natAbs.primeFactors, cBcanonical ℓ (r.h : ℚ) p = 2 ^ 2 :=
  hcB_of_rough hℓ hS0 r.rough hne

end ZInQ.Contrib.OneProof.Ms7Mx.MG

import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLFun

/-!
# App E, lane (d): the Euler factor on a model minimal at the odd primes

The twist model `⟨0, 2ℓh, 0, −3ℓ²h², 0⟩` of `E^h` is not minimal at an odd prime `p` with
`v_p(ℓh) ≥ 2`: this happens for `p ∣ gcd(ℓ, h)`, and for `p² ∣ ℓ`, since `ℓ` need not be squarefree.
At such `p ∈ S` the curve `E^h` can have good or multiplicative reduction while that model reduces
to a cusp, so its point count does not give the local `L`-factor. The Euler factor `P` of the
`L`-function identity is therefore computed on the model of the squarefree part:
write `ℓh = c·m²` with `c` squarefree (`exists_squarefree_mul_sq`, keeping the sign); then
`twistModel c = ⟨0, 2c, 0, −3c², 0⟩` is isomorphic over `ℚ` to the model of `ℓh` via
`(x, y) ↦ (m²x, m³y)` (`twistModel_variableChange`, PROVED).

PROVED here:
* `twistModel_Δ`: `Δ(twistModel c) = 2304 c⁶ = 2⁸ 3² c⁶`;
* `padicValInt_twistModel_Δ_lt`: `v_p(Δ) ≤ 8 < 12` at every odd prime `p` when `c` is squarefree. So
  the model is minimal at every odd prime, and its nonsingular point counts give exactly
  `L_p(E^h, 1)⁻¹`: `(p + 1 − a_p)/p` at good primes, `(p ∓ 1)/p` at multiplicative primes, `1` at
  additive primes;
* `twistModel_variableChange`: the `ℚ`-isomorphism with the model of `c·m²`;
* `exists_squarefree_mul_sq`: every nonzero integer is `c·m²` with `c` squarefree;
* `dvd_kernel_of_dvd`: for squarefree `h` and `ℓh = c·m²`, a prime dividing `h` but not `ℓ` divides `c`;
* `eulerAtS_twistModel_pos` (`P > 0`) and `abs_padicValRat_eulerAtS_twistModel_le`: the uniform
  bound `|v₂ P| ≤ Σ_{p ∈ S_fix}(log₂(p² + 1) + 1)` for `S ⊆ S_fix ∪ {p ∣ h}` with `prime(ℓ) ⊆ S_fix`.
  At `p ∣ h` with `p ∤ ℓ`, `p ∣ c` and the model reduces to the cusp, whose local factor is `p/p = 1`.

At `p = 2` (docstring only): every model with `a₁ = a₃ = 0` is singular modulo `2`. For `c` even,
`twistModel c ≡ y² = x³` is the cusp, with `2` points (`natCard_point_cusp`). For `c` odd,
`twistModel c ≡ y² = x³ + x` has the singular point `(1, 0)`, the nonsingular point `(0, 0)` and the
point at infinity, so again `2` points. The local factor is `2/2 = 1`. This matches `E^h` at `2`: the
reduction is bad because `v₂(Δ) ≡ 8 + 6 v₂(ℓh) ≢ 0 (mod 12)`, and not multiplicative because
`v₂(j) ≥ 0`, so it is additive, with local `L`-factor `1`.

Notation: `S` is the set of primes omitted from Kato's `L_S`, `prime(2ND)` with `D` the level. Kato's
smoothing integers `c, d` are prime to `S`, by the hypothesis `hcdS` of the value identity.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-- **The quadratic-twist model** `y² = x³ + 2c x² − 3c² x` (the receivers' model of `E^h` with
`2ℓh` replaced by `2c`). -/
def twistModel (c : ℤ) : WeierstrassCurve ℤ := ⟨0, 2 * c, 0, -3 * c ^ 2, 0⟩

/-- `twistModel c` is the receivers' twist model with `ℓ = 1`, `h = c`. -/
theorem twistModel_eq (c : ℤ) :
    twistModel c = (⟨0, 2 * ((1 : ℕ) : ℤ) * c, 0, -3 * ((1 : ℕ) : ℤ) ^ 2 * c ^ 2, 0⟩ :
      WeierstrassCurve ℤ) := by
  simp [twistModel]

/-- The receivers' model of `ℓh` is `twistModel (ℓh)`. -/
theorem ecurveTwist_eq_twistModel (ℓ : ℕ) (h : ℤ) :
    (⟨0, 2 * ℓ * h, 0, -3 * ℓ ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ) = twistModel (ℓ * h) := by
  simp only [twistModel]
  congr 1 <;> ring

/-- **`Δ(twistModel c) = 2304 c⁶`** (PROVED). -/
theorem twistModel_Δ (c : ℤ) : (twistModel c).Δ = 2304 * c ^ 6 := by
  simp only [twistModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- For a squarefree natural number `n` and a prime `p`, `v_p(n) ≤ 1`. -/
theorem padicValNat_le_one_of_squarefree {n p : ℕ} [hp : Fact p.Prime] (hn : Squarefree n) :
    padicValNat p n ≤ 1 := by
  by_contra hlt
  have h2 : p ^ 2 ∣ n := (pow_dvd_pow p (by omega)).trans pow_padicValNat_dvd
  have hu := hn p (by rw [← pow_two]; exact h2)
  exact hp.out.one_lt.ne' (Nat.isUnit_iff.mp hu)

/-- `v_p(2304) ≤ 2` for an odd prime `p`. -/
theorem padicValNat_2304_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    padicValNat p 2304 ≤ 2 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  rw [e, padicValNat.mul (by positivity) (by positivity), padicValNat.pow, padicValNat.pow,
    padicValNat_primes hp2, mul_zero, zero_add]
  by_cases hp3 : p = 3
  · subst hp3
    rw [padicValNat_self]
  · rw [padicValNat_primes hp3]
    omega

/-- **`v_p(Δ(twistModel c)) < 12` at every odd prime `p`** for squarefree `c` (PROVED): the model
is minimal at every odd prime. -/
theorem padicValInt_twistModel_Δ_lt (c : ℤ) (hc : Squarefree c) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) : padicValInt p (twistModel c).Δ < 12 := by
  have _inst : Fact p.Prime := ⟨hp⟩
  have hc0 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc.ne_zero
  have hcs : Squarefree c.natAbs := Int.squarefree_natAbs.mpr hc
  have hnat : ((twistModel c).Δ).natAbs = 2304 * c.natAbs ^ 6 := by
    rw [twistModel_Δ, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have hv : padicValInt p (twistModel c).Δ = padicValNat p 2304 + 6 * padicValNat p c.natAbs := by
    rw [padicValInt, hnat, padicValNat.mul (by norm_num) (pow_ne_zero _ hc0), padicValNat.pow]
  have h1 := padicValNat_le_one_of_squarefree (p := p) hcs
  have h2 := padicValNat_2304_le (p := p) hp2
  omega

/-- **The `ℚ`-isomorphism `(x, y) ↦ (m²x, m³y)`** between the models of `c·m²` and `c` (PROVED). -/
theorem twistModel_variableChange (c m : ℤ) (hm : m ≠ 0) :
    (⟨Units.mk0 (m : ℚ) (by exact_mod_cast hm), 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) •
        (twistModel (c * m ^ 2)).baseChange ℚ = (twistModel c).baseChange ℚ := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  ext <;> simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆] <;>
    simp [twistModel, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> field_simp

/-- **Every nonzero integer is `c·m²` with `c` squarefree** (PROVED; the sign is kept in `c`). -/
theorem exists_squarefree_mul_sq (n : ℤ) (hn : n ≠ 0) :
    ∃ c m : ℤ, Squarefree c ∧ m ≠ 0 ∧ n = c * m ^ 2 := by
  obtain ⟨a, b, -, hb, hab, ha⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hn)
  have haZ : Squarefree (a : ℤ) := Int.squarefree_natCast.mpr ha
  refine ⟨n.sign * a, b, ?_, by exact_mod_cast hb.ne', ?_⟩
  · rcases lt_or_gt_of_ne hn with hneg | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg, neg_one_mul]
      intro x hx
      exact haZ x (by rwa [dvd_neg] at hx)
    · rw [Int.sign_eq_one_of_pos hpos, one_mul]
      exact haZ
  · conv_lhs => rw [← Int.sign_mul_natAbs n, ← hab]
    push_cast
    ring

/-- **A prime dividing `h` but not `ℓ` divides the squarefree part `c` of `ℓh`** (PROVED; `h`
squarefree). -/
theorem dvd_kernel_of_dvd (ℓ h c m : ℤ) (hsq : Squarefree h) (hm : ℓ * h = c * m ^ 2) (p : ℕ)
    (hp : p.Prime) (hph : (p : ℤ) ∣ h) (hpl : ¬ (p : ℤ) ∣ ℓ) : (p : ℤ) ∣ c := by
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_contra hpc
  have hpm2 : (p : ℤ) ∣ m ^ 2 := by
    have : (p : ℤ) ∣ c * m ^ 2 := by
      rw [← hm]
      exact dvd_mul_of_dvd_right hph ℓ
    exact (hP.dvd_or_dvd this).resolve_left hpc
  have hpm : (p : ℤ) ∣ m := hP.dvd_of_dvd_pow hpm2
  obtain ⟨m', rfl⟩ := hpm
  obtain ⟨h', rfl⟩ := hph
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- `p · (ℓ h') = p² (c m'²)`, so `p ∣ ℓ h'`, so `p ∣ h'`
  have heq : (p : ℤ) * (ℓ * h') = (p : ℤ) * ((p : ℤ) * (c * m' ^ 2)) := by
    linear_combination hm
  have heq' : ℓ * h' = (p : ℤ) * (c * m' ^ 2) := mul_left_cancel₀ hp0 heq
  have hph' : (p : ℤ) ∣ h' := by
    have : (p : ℤ) ∣ ℓ * h' := ⟨c * m' ^ 2, heq'⟩
    exact (hP.dvd_or_dvd this).resolve_left hpl
  obtain ⟨h'', rfl⟩ := hph'
  have hu := hsq (p : ℤ) ⟨h'', by ring⟩
  exact hP.not_isUnit hu

/-- **`P > 0`** for the squarefree-part model (PROVED). -/
theorem eulerAtS_twistModel_pos (c : ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < eulerAtS (twistModel c) S :=
  eulerAtS_pos (twistModel c) S hS

/-- **The `2`-adic valuation of the Euler factors on the squarefree-part model is bounded uniformly
in `h`** (PROVED): for squarefree `h`, `ℓh = c·m²`, `prime(ℓ) ⊆ S_fix` and `S ⊆ S_fix ∪ {p ∣ h}`,
`|v₂ (eulerAtS (twistModel c) S)| ≤ Σ_{p ∈ S_fix} (log₂(p² + 1) + 1)`. -/
theorem abs_padicValRat_eulerAtS_twistModel_le (ℓ h c m : ℤ) (hsq : Squarefree h)
    (hm : ℓ * h = c * m ^ 2) (S Sfix : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hℓ : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ ℓ → p ∈ Sfix)
    (hcover : ∀ p ∈ S, p ∈ Sfix ∨ (p : ℤ) ∣ h) :
    |padicValRat 2 (eulerAtS (twistModel c) S)| ≤
      ∑ p ∈ Sfix, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) := by
  set Wc : WeierstrassCurve ℤ := twistModel c with hWc
  have hne : ∀ p ∈ S, (((ellReductionCount Wc p : ℚ) / p : ℚ) : ℚ_[2]) ≠ 0 := by
    intro p hp
    have _inst : Fact p.Prime := ⟨hS p hp⟩
    have hN : 0 < ellReductionCount Wc p := natCard_point_pos Wc
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (hS p hp).pos
    exact_mod_cast (div_pos (by exact_mod_cast hN) hp0).ne'
  have hsum : padicValRat 2 (eulerAtS Wc S) =
      ∑ p ∈ S, ((padicValNat 2 (ellReductionCount Wc p) : ℤ) - padicValNat 2 p) := by
    rw [← Padic.valuation_ratCast, eulerAtS, Rat.cast_prod, valuation_prod S _ hne]
    refine Finset.sum_congr rfl fun p hp => ?_
    have _inst : Fact p.Prime := ⟨hS p hp⟩
    have hN : 0 < ellReductionCount Wc p := natCard_point_pos Wc
    rw [Padic.valuation_ratCast, padicValRat.div (by exact_mod_cast hN.ne')
      (by exact_mod_cast (hS p hp).ne_zero), padicValRat.of_nat, padicValRat.of_nat]
  rw [hsum]
  have hterm : ∀ p ∈ S, |((padicValNat 2 (ellReductionCount Wc p) : ℤ) - padicValNat 2 p)| ≤
      if p ∈ Sfix then ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) else 0 := by
    intro p hp
    have _inst : Fact p.Prime := ⟨hS p hp⟩
    have h1 : padicValNat 2 (ellReductionCount Wc p) ≤ Nat.log 2 (p ^ 2 + 1) :=
      padicValNat_two_card_le Wc p
    have h2 : padicValNat 2 p ≤ 1 := padicValNat_two_prime_le_one p (hS p hp)
    by_cases hfix : p ∈ Sfix
    · rw [show (if p ∈ Sfix then ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) else 0) =
          (Nat.log 2 (p ^ 2 + 1) : ℤ) + 1 from by simp [hfix], abs_le]
      constructor <;> omega
    · have hph : (p : ℤ) ∣ h := (hcover p hp).resolve_left hfix
      have hpl : ¬ (p : ℤ) ∣ ℓ := fun hd => hfix (hℓ p (hS p hp) hd)
      have hpc : (p : ℤ) ∣ c := dvd_kernel_of_dvd ℓ h c m hsq hm p (hS p hp) hph hpl
      have hcount : ellReductionCount Wc p = p := by
        rw [hWc, twistModel_eq]
        exact natCard_point_ecurveTwist_of_dvd 1 c p hpc
      rw [hcount, sub_self, abs_zero]
      simp [hfix]
  calc |∑ p ∈ S, ((padicValNat 2 (ellReductionCount Wc p) : ℤ) - padicValNat 2 p)|
      ≤ ∑ p ∈ S, |((padicValNat 2 (ellReductionCount Wc p) : ℤ) - padicValNat 2 p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (if p ∈ Sfix then ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ p ∈ S ∩ Sfix, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) := by
        rw [Finset.sum_ite_mem]
    _ ≤ ∑ p ∈ Sfix, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ => by positivity)

end ZInQ.Manuscript.RC.Even.ExpStar

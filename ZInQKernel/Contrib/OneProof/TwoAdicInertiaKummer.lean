module

public import ZInQKernel.Contrib.OneProof.TwoAdicFrobenius
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Kummer data for the inertia group of a strictly henselian field

Abstract setting. `K` is a field, `Ω` a separable closure of `K`, and `O` a valuation
subring of `Ω` which is stable under `Gal(Ω/K)`, on whose residue field `Gal(Ω/K)` acts
trivially (so `Gal(Ω/K)` is an inertia group), in which `2` is a unit, and whose valuation
restricted to `K` is discrete with uniformizer `ϖ` (`InertiaValuationData`). This is the
situation of `Ω` a separable closure of the fraction field `Kˢʰ` of a strict henselization
of a discrete valuation ring with residue characteristic `≠ 2` and `O` the integral closure
(Serre, *Local Fields*, I §7 and IV §2).

We fix compatible square-root systems `α k = ϖ ^ (1 / 2 ^ k)` and `ζ (k + 1)`, a primitive
`2 ^ (k + 1)`-th root of unity with `ζ (k + 1) ^ (2 ^ k) = -1`, and define
`kummerStab k`, the stabilizer of `α k`, and `kummerN = ⨅ k, kummerStab k`.
-/

@[expose] public noncomputable section

universe u v

namespace ZInQ.Contrib.TwoAdicInertia

variable (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω]

/-- The valuation-theoretic hypotheses: `O` is a `Gal(Ω/K)`-stable valuation subring of `Ω`,
`Gal(Ω/K)` acts trivially on its residue field, `2` is a unit, and on `K` the valuation is
discrete with uniformizer `ϖ`. -/
structure InertiaValuationData (O : ValuationSubring Ω) (ϖ : K) : Prop where
  stable : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ O, σ x ∈ O
  inertia : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ O, O.valuation (σ x - x) < 1
  two : O.valuation (2 : Ω) = 1
  ne_zero : ϖ ≠ 0
  lt_one : O.valuation (algebraMap K Ω ϖ) < 1
  value : ∀ c : K, c ≠ 0 → ∃ j : ℤ,
    O.valuation (algebraMap K Ω c) = O.valuation (algebraMap K Ω ϖ) ^ j

variable {K Ω}

theorem InertiaValuationData.two_ne_zero {O : ValuationSubring Ω} {ϖ : K}
    (h : InertiaValuationData K Ω O ϖ) : (2 : Ω) ≠ 0 := by
  intro h0
  have := h.two
  rw [h0, map_zero] at this
  exact zero_ne_one this

/-- A unit `b` of `O` cannot be sent to `-b` by an element of `Gal(Ω/K)`: `σ b - b = -2 b`
would lie in the maximal ideal. -/
theorem InertiaValuationData.ne_neg_of_unit {O : ValuationSubring Ω} {ϖ : K}
    (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω) {b : Ω} (hb : O.valuation b = 1) :
    σ b ≠ -b := by
  intro hσ
  have hbO : b ∈ O := (O.valuation_le_one_iff b).1 hb.le
  have h1 := h.inertia σ b hbO
  rw [hσ, show -b - b = (-2) * b by ring, map_mul, Valuation.map_neg, h.two, hb,
    one_mul] at h1
  exact lt_irrefl _ h1

variable (Ω)

/-- A chosen square root in a separably closed field of characteristic `≠ 2`. -/
def sqrtOf [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (x : Ω) : Ω :=
  haveI hne2 : NeZero ((2 : ℕ) : Ω) := ⟨by exact_mod_cast h2⟩
  Classical.choose (IsSepClosed.exists_pow_nat_eq x 2)

theorem sqrtOf_sq [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (x : Ω) : sqrtOf Ω h2 x ^ 2 = x := by
  have hne2 : NeZero ((2 : ℕ) : Ω) := ⟨by exact_mod_cast h2⟩
  exact Classical.choose_spec (IsSepClosed.exists_pow_nat_eq x 2)

/-- The iterated square roots `x, √x, √√x, …`. -/
def sqrtSeq [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (x : Ω) : ℕ → Ω
  | 0 => x
  | k + 1 => sqrtOf Ω h2 (sqrtSeq h2 x k)

variable {Ω}

theorem sqrtSeq_zero [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (x : Ω) : sqrtSeq Ω h2 x 0 = x := rfl

theorem sqrtSeq_succ_sq [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (x : Ω) (k : ℕ) :
    sqrtSeq Ω h2 x (k + 1) ^ 2 = sqrtSeq Ω h2 x k :=
  sqrtOf_sq Ω h2 _

theorem sqrtSeq_pow [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (x : Ω) (k : ℕ) :
    sqrtSeq Ω h2 x k ^ (2 ^ k) = x := by
  induction k with
  | zero => simp [sqrtSeq_zero]
  | succ k ih => rw [pow_succ', pow_mul, sqrtSeq_succ_sq, ih]

variable (K Ω)

/-- `α k`, a `2 ^ k`-th root of the uniformizer, with `α (k + 1) ^ 2 = α k`. -/
def kummerRoot [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) (k : ℕ) : Ω :=
  sqrtSeq Ω h2 (algebraMap K Ω ϖ) k

/-- `ζ k`, a primitive `2 ^ k`-th root of unity, with `ζ 0 = 1`, `ζ 1 = -1`,
`ζ (k + 2) ^ 2 = ζ (k + 1)`. -/
def kummerZeta [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) : ℕ → Ω
  | 0 => 1
  | k + 1 => sqrtSeq Ω h2 (-1) k

/-- The stabilizer of `α k` in `Gal(Ω/K)`. -/
def kummerStab [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) (k : ℕ) : Subgroup (Ω ≃ₐ[K] Ω) :=
  MulAction.stabilizer (Ω ≃ₐ[K] Ω) (kummerRoot K Ω ϖ h2 k)

/-- `N`: the subgroup fixing every `α k`, i.e. fixing `K(ϖ ^ (1 / 2 ^ ∞))`. -/
def kummerN [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) : Subgroup (Ω ≃ₐ[K] Ω) :=
  ⨅ k, kummerStab K Ω ϖ h2 k

variable {K Ω}

theorem kummerRoot_zero [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) :
    kummerRoot K Ω ϖ h2 0 = algebraMap K Ω ϖ := rfl

theorem kummerRoot_succ_sq [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerRoot K Ω ϖ h2 (k + 1) ^ 2 = kummerRoot K Ω ϖ h2 k :=
  sqrtSeq_succ_sq h2 _ k

theorem kummerRoot_pow [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerRoot K Ω ϖ h2 k ^ (2 ^ k) = algebraMap K Ω ϖ :=
  sqrtSeq_pow h2 _ k

theorem kummerZeta_zero [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) : kummerZeta Ω h2 0 = 1 := rfl

theorem kummerZeta_one [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) : kummerZeta Ω h2 1 = -1 := rfl

theorem kummerZeta_succ_succ_sq [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerZeta Ω h2 (k + 2) ^ 2 = kummerZeta Ω h2 (k + 1) :=
  sqrtSeq_succ_sq h2 _ k

theorem kummerZeta_succ_pow [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerZeta Ω h2 (k + 1) ^ (2 ^ k) = -1 :=
  sqrtSeq_pow h2 _ k

theorem kummerZeta_pow [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerZeta Ω h2 k ^ (2 ^ k) = 1 := by
  cases k with
  | zero => simp [kummerZeta_zero]
  | succ k => rw [pow_succ, pow_mul, kummerZeta_succ_pow, neg_one_sq]

theorem mem_kummerStab_iff [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) (k : ℕ)
    (σ : Ω ≃ₐ[K] Ω) : σ ∈ kummerStab K Ω ϖ h2 k ↔ σ (kummerRoot K Ω ϖ h2 k) =
      kummerRoot K Ω ϖ h2 k :=
  Iff.rfl

theorem mem_kummerN_iff [IsSepClosed Ω] (ϖ : K) (h2 : (2 : Ω) ≠ 0) (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ kummerN K Ω ϖ h2 ↔ ∀ k, σ (kummerRoot K Ω ϖ h2 k) = kummerRoot K Ω ϖ h2 k := by
  rw [kummerN, Subgroup.mem_iInf]
  rfl

end ZInQ.Contrib.TwoAdicInertia

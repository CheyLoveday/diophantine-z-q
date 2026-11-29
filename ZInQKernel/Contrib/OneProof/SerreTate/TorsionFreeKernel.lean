import Mathlib

/-!
# Torsion-freeness of the congruence kernel of `Aut(T_l)`

In the proof of Corollary 2 of J.-P. Serre and J. Tate, *Good reduction of abelian varieties*,
Ann. of Math. 88 (1968), p. 497, the following elementary fact is used without proof. Let `l` be
a prime, put `l′ = l` for `l ≥ 3` and `l′ = 4` for `l = 2`, and let `T_l` be a free `ℤ_l`-module of
finite rank. Then the kernel of the reduction map `Aut(T_l) → Aut(T_l / l′ T_l)` has no element
of finite order other than `1`.

This file proves that fact, over `ℤ_[l]`, for every free `ℤ_[l]`-module (the finite rank of
`T_l` is not needed by the argument, but the headline statements carry it to match the source).

## Main statements

* `ZInQ.SerreTate.modulus l` is `l′`: `4` if `l = 2`, and `l` otherwise.
* `ZInQ.SerreTate.eq_one_of_isOfFinOrder`: element form. If `g : M ≃ₗ[ℤ_[l]] M` satisfies
  `g x - x ∈ l′ • ⊤` for all `x` and has finite order, then `g = 1`.
* `ZInQ.SerreTate.reduceAut`: the natural group homomorphism
  `(M ≃ₗ[ℤ_[l]] M) →* ((M ⧸ l′M) ≃ₗ[ℤ_[l]] (M ⧸ l′M))`.
* `ZInQ.SerreTate.eq_one_of_mem_ker_reduceAut` and
  `ZInQ.SerreTate.ker_reduceAut_eq_one_of_isOfFinOrder`: kernel form, literally the statement
  of the source.
* `ZInQ.SerreTate.gl_eq_one_of_isOfFinOrder`: matrix form, for `GL n ℤ_[l]`.
* `ZInQ.SerreTate.end_eq_one_of_isOfFinOrder`: the same for endomorphisms (not necessarily
  invertible) of a free module.

## Proof

Write `f = g - 1`, and say `f` is divisible by `l ^ k` when `f` maps `M` into `l ^ k • M`. The
hypothesis says `f` is divisible by `l ^ e` with `e = 1` (`e = 2` if `l = 2`). Reducing to an
element of prime order `q`, the binomial expansion of `(1 + f) ^ q = 1` gives
`q f = -∑_{2 ≤ j ≤ q} C(q, j) f ^ j`. If `f` is divisible by `l ^ k` with `k ≥ e`, then:

* for `q ≠ l`, the right side is divisible by `l ^ (2k)`, and `q` is prime to `l`, so `f` is
  divisible by `l ^ (k + 1)`;
* for `q = l`, the terms with `j < l` are divisible by `l ^ (2k + 1)` (as `l ∣ C(l, j)`) and
  `f ^ l` by `l ^ (lk)`; since `lk ≥ k + 2` (this needs `k ≥ 2` when `l = 2`), `l f` is
  divisible by `l ^ (k + 2)`, so `f` is divisible by `l ^ (k + 1)`.

By induction `f` is divisible by every power of `l`, so `f = 0` because a free `ℤ_[l]`-module
is `l`-adically separated.

## Sharpness

The choice `l′ = 4` for `l = 2` cannot be replaced by `2`: on `ℤ_[2]`, the automorphism `-1`
satisfies `-x - x ∈ 2 • ⊤` and has order `2` (`ZInQ.SerreTate.sharp_two`). Conversely the
hypothesis is satisfied by elements of infinite order: `1 + l′ N` with `N` a nonzero nilpotent
(`ZInQ.SerreTate.shear_nonvacuous`).
-/

set_option autoImplicit false

open scoped Pointwise

namespace ZInQ.SerreTate

/-- The modulus `l′` of Serre–Tate (Ann. of Math. 88 (1968), p. 497): `4` if `l = 2`, else `l`. -/
def modulus (l : ℕ) : ℕ := if l = 2 then 4 else l

/-- The exponent `e` with `l′ = l ^ e`: `2` if `l = 2`, else `1`. -/
def modulusExp (l : ℕ) : ℕ := if l = 2 then 2 else 1

theorem modulus_eq_pow (l : ℕ) : modulus l = l ^ modulusExp l := by
  unfold modulus modulusExp
  split_ifs with h
  · subst h
    norm_num
  · simp

theorem one_le_modulusExp (l : ℕ) : 1 ≤ modulusExp l := by
  unfold modulusExp
  split_ifs <;> omega

theorem modulusExp_add_two_le {l : ℕ} (hl : l.Prime) : modulusExp l + 2 ≤ l * modulusExp l := by
  have h2 := hl.two_le
  unfold modulusExp
  split_ifs with h
  · subst h
    norm_num
  · omega

variable {l : ℕ} [Fact l.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[l] M]

variable (l) in
/-- `MapsIntoPow l k φ`: the endomorphism `φ` maps `M` into `l ^ k • M`. -/
def MapsIntoPow (k : ℕ) (φ : Module.End ℤ_[l] M) : Prop :=
  ∀ x, ∃ y, φ x = ((l : ℤ_[l]) ^ k) • y

namespace MapsIntoPow

theorem mono {k j : ℕ} {φ : Module.End ℤ_[l] M} (h : MapsIntoPow l k φ) (hjk : j ≤ k) :
    MapsIntoPow l j φ := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨((l : ℤ_[l]) ^ (k - j)) • y, ?_⟩
  rw [hy, smul_smul, ← pow_add, Nat.add_sub_cancel' hjk]

theorem zero_left (φ : Module.End ℤ_[l] M) : MapsIntoPow l 0 φ :=
  fun x => ⟨φ x, by rw [pow_zero, one_smul]⟩

theorem zero (k : ℕ) : MapsIntoPow l k (0 : Module.End ℤ_[l] M) :=
  fun _ => ⟨0, by rw [LinearMap.zero_apply, smul_zero]⟩

theorem add {k : ℕ} {φ ψ : Module.End ℤ_[l] M} (hφ : MapsIntoPow l k φ)
    (hψ : MapsIntoPow l k ψ) : MapsIntoPow l k (φ + ψ) := by
  intro x
  obtain ⟨y, hy⟩ := hφ x
  obtain ⟨z, hz⟩ := hψ x
  exact ⟨y + z, by rw [LinearMap.add_apply, hy, hz, smul_add]⟩

theorem neg {k : ℕ} {φ : Module.End ℤ_[l] M} (h : MapsIntoPow l k φ) :
    MapsIntoPow l k (-φ) := by
  intro x
  obtain ⟨y, hy⟩ := h x
  exact ⟨-y, by rw [LinearMap.neg_apply, hy, smul_neg]⟩

theorem sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Module.End ℤ_[l] M)
    (h : ∀ i ∈ s, MapsIntoPow l k (f i)) : MapsIntoPow l k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (MapsIntoPow l k) (fun _ _ => add) (zero k) h

theorem mul {k j : ℕ} {φ ψ : Module.End ℤ_[l] M} (hφ : MapsIntoPow l k φ)
    (hψ : MapsIntoPow l j ψ) : MapsIntoPow l (k + j) (φ * ψ) := by
  intro x
  obtain ⟨y, hy⟩ := hψ x
  obtain ⟨z, hz⟩ := hφ y
  refine ⟨z, ?_⟩
  rw [Module.End.mul_apply, hy, map_smul, hz, smul_smul]
  congr 1
  ring

theorem pow {k : ℕ} {φ : Module.End ℤ_[l] M} (h : MapsIntoPow l k φ) :
    ∀ m : ℕ, MapsIntoPow l (m * k) (φ ^ m)
  | 0 => fun x => ⟨x, by rw [pow_zero, Module.End.one_apply, zero_mul, pow_zero, one_smul]⟩
  | m + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (pow h m).mul h

theorem mul_natCast {k : ℕ} {φ : Module.End ℤ_[l] M} (h : MapsIntoPow l k φ) (n : ℕ) :
    MapsIntoPow l k (φ * (n : Module.End ℤ_[l] M)) := by
  intro x
  obtain ⟨y, hy⟩ := h x
  exact ⟨n • y, by rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, hy, smul_comm]⟩

theorem mul_natCast_mul {k : ℕ} {φ : Module.End ℤ_[l] M} (h : MapsIntoPow l k φ) (c : ℕ) :
    MapsIntoPow l (k + 1) (φ * ((l * c : ℕ) : Module.End ℤ_[l] M)) := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨(c : ℤ_[l]) • y, ?_⟩
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, hy,
    ← Nat.cast_smul_eq_nsmul ℤ_[l], smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- Cancellation of one factor `l` in a torsion-free module. -/
theorem of_mul_natCast [Module.IsTorsionFree ℤ_[l] M] {k : ℕ} {φ : Module.End ℤ_[l] M}
    (h : MapsIntoPow l (k + 1 + 1) (φ * (l : Module.End ℤ_[l] M))) :
    MapsIntoPow l (k + 1) φ := by
  intro x
  obtain ⟨y, hy⟩ := h x
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℤ_[l]] at hy
  refine ⟨y, ?_⟩
  have hl0 : (l : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  apply smul_right_injective M hl0
  dsimp only
  rw [hy, smul_smul, ← pow_succ']

theorem pow_sub_one {k : ℕ} {φ : Module.End ℤ_[l] M} (h : MapsIntoPow l k (φ - 1)) :
    ∀ n : ℕ, MapsIntoPow l k (φ ^ n - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact zero k
  | n + 1 => by
    have e : φ ^ (n + 1) - 1 = φ ^ n * (φ - 1) + (φ ^ n - 1) := by
      rw [pow_succ, mul_sub, mul_one]
      abel
    rw [e]
    have h1 := (zero_left (φ ^ n)).mul h
    rw [zero_add] at h1
    exact h1.add (pow_sub_one h n)

end MapsIntoPow

/-- An element of `ℤ_[l]` divisible by every power of `l` is zero. -/
theorem padicInt_eq_zero_of_forall_pow_dvd {c : ℤ_[l]} (h : ∀ k : ℕ, (l : ℤ_[l]) ^ k ∣ c) :
    c = 0 := by
  rw [← PadicInt.ext_of_toZModPow]
  intro k
  obtain ⟨d, rfl⟩ := h k
  rw [map_mul, map_pow, map_natCast, map_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- A free `ℤ_[l]`-module is `l`-adically separated: an endomorphism divisible by every power
of `l` is zero. -/
theorem MapsIntoPow.eq_zero_of_forall [Module.Free ℤ_[l] M] {φ : Module.End ℤ_[l] M}
    (h : ∀ k, MapsIntoPow l k φ) : φ = 0 := by
  refine LinearMap.ext fun x => ?_
  let b := Module.Free.chooseBasis ℤ_[l] M
  apply b.repr.injective
  refine Finsupp.ext fun i => ?_
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  apply padicInt_eq_zero_of_forall_pow_dvd
  intro k
  obtain ⟨y, hy⟩ := h k x
  exact ⟨b.repr y i, by rw [hy, map_smul, Finsupp.smul_apply, smul_eq_mul]⟩

/-- The binomial expansion of `(f + 1) ^ q = 1`, with the terms of degree `0` and `1` taken
out. -/
theorem mul_natCast_eq_neg_sum {R : Type*} [Ring R] (f : R) {q : ℕ} (hq : 2 ≤ q)
    (h : (f + 1) ^ q = 1) :
    f * (q : R) =
      -∑ i ∈ Finset.range (q - 1), f ^ (i + 1 + 1) * ((q.choose (i + 1 + 1) : ℕ) : R) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 + 1 := ⟨q - 2, by omega⟩
  have hexp := (Commute.one_right f).add_pow (r + 1 + 1)
  rw [h, Finset.sum_range_succ', Finset.sum_range_succ'] at hexp
  simp only [pow_zero, pow_one, one_pow, mul_one, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one] at hexp
  have hr : r + 1 + 1 - 1 = r + 1 := by omega
  rw [hr, eq_neg_iff_add_eq_zero, add_comm]
  have h2 := hexp.symm
  rwa [add_eq_right] at h2

/-- The inductive step: if `φ ^ q = 1` for a prime `q` and `φ - 1` is divisible by `l ^ k`, where
`k ≥ 1` and `k + 2 ≤ l k`, then `φ - 1` is divisible by `l ^ (k + 1)`. -/
theorem MapsIntoPow.succ_of_pow_prime_eq_one [Module.IsTorsionFree ℤ_[l] M]
    {φ : Module.End ℤ_[l] M} {q : ℕ} (hq : q.Prime) (hφ : φ ^ q = 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k + 2 ≤ l * k) (h : MapsIntoPow l k (φ - 1)) : MapsIntoPow l (k + 1) (φ - 1) := by
  have hl : l.Prime := Fact.out
  have hφ' : (φ - 1 + 1) ^ q = 1 := by rw [sub_add_cancel, hφ]
  have key := mul_natCast_eq_neg_sum (φ - 1) hq.two_le hφ'
  have hpow : ∀ m, MapsIntoPow l (m * k) ((φ - 1) ^ m) := h.pow
  by_cases hql : q = l
  · subst q
    have hS : MapsIntoPow l (k + 1 + 1) ((φ - 1) * (l : Module.End ℤ_[l] M)) := by
      rw [key]
      refine MapsIntoPow.neg (MapsIntoPow.sum _ _ fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rcases Nat.lt_or_ge (i + 1 + 1) l with hlt | hge
      · obtain ⟨c, hc⟩ := hq.dvd_choose_self (by omega) hlt
        rw [hc]
        refine ((hpow (i + 1 + 1)).mul_natCast_mul c).mono ?_
        have : 2 * k ≤ (i + 1 + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      · have hi' : i + 1 + 1 = l := by omega
        rw [hi', Nat.choose_self, Nat.cast_one, mul_one]
        exact (hpow l).mono hk2
    exact hS.of_mul_natCast
  · have hS : MapsIntoPow l (k + 1) ((φ - 1) * (q : Module.End ℤ_[l] M)) := by
      rw [key]
      refine MapsIntoPow.neg (MapsIntoPow.sum _ _ fun i _ => ?_)
      refine ((hpow (i + 1 + 1)).mul_natCast _).mono ?_
      have : 2 * k ≤ (i + 1 + 1) * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hcop : Nat.Coprime q l := (Nat.coprime_primes hq hl).mpr hql
    have hbez : (q : ℤ_[l]) * (q.gcdA l : ℤ_[l]) + (l : ℤ_[l]) * (q.gcdB l : ℤ_[l]) = 1 := by
      have h0 := Nat.gcd_eq_gcd_ab q l
      rw [hcop.gcd_eq_one, Nat.cast_one] at h0
      have h1 := congrArg (Int.cast : ℤ → ℤ_[l]) h0
      push_cast at h1
      exact h1.symm
    intro x
    obtain ⟨y, hy⟩ := hS x
    obtain ⟨z, hz⟩ := h x
    rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℤ_[l]] at hy
    refine ⟨(q.gcdA l : ℤ_[l]) • y + (q.gcdB l : ℤ_[l]) • z, ?_⟩
    calc (φ - 1) x
        = ((q : ℤ_[l]) * (q.gcdA l : ℤ_[l]) + (l : ℤ_[l]) * (q.gcdB l : ℤ_[l])) • (φ - 1) x := by
          rw [hbez, one_smul]
      _ = (q.gcdA l : ℤ_[l]) • ((q : ℤ_[l]) • (φ - 1) x) +
            (q.gcdB l : ℤ_[l]) • ((l : ℤ_[l]) • (φ - 1) x) := by
          module
      _ = ((l : ℤ_[l]) ^ (k + 1)) • ((q.gcdA l : ℤ_[l]) • y + (q.gcdB l : ℤ_[l]) • z) := by
          rw [hy, hz]
          module

/-- The prime-order case, for endomorphisms of a free `ℤ_[l]`-module. -/
theorem end_eq_one_of_pow_prime_eq_one [Module.Free ℤ_[l] M] {φ : Module.End ℤ_[l] M} {q : ℕ}
    (hq : q.Prime) (hφ : φ ^ q = 1) (h : MapsIntoPow l (modulusExp l) (φ - 1)) : φ = 1 := by
  have hl : l.Prime := Fact.out
  have hge : ∀ k, modulusExp l ≤ k → MapsIntoPow l k (φ - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      refine ih.succ_of_pow_prime_eq_one hq hφ (le_trans (one_le_modulusExp l) hk) ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := modulusExp_add_two_le hl
      have h2 : d ≤ l * d := Nat.le_mul_of_pos_left d hl.pos
      rw [Nat.mul_add]
      omega
  have hall : ∀ k, MapsIntoPow l k (φ - 1) := fun k => by
    rcases le_total (modulusExp l) k with hk | hk
    · exact hge k hk
    · exact (hge _ le_rfl).mono hk
  exact sub_eq_zero.mp (MapsIntoPow.eq_zero_of_forall hall)

/-- Endomorphism form: an endomorphism `φ` of a free `ℤ_[l]`-module with `φ ≡ 1 mod l′` and
of finite order is `1`. -/
theorem end_eq_one_of_isOfFinOrder [Module.Free ℤ_[l] M] {φ : Module.End ℤ_[l] M}
    (h : MapsIntoPow l (modulusExp l) (φ - 1)) (hfin : IsOfFinOrder φ) : φ = 1 := by
  by_contra hne
  have hpos := hfin.orderOf_pos
  have hn1 : orderOf φ ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  have hq := Nat.minFac_prime hn1
  have hord := orderOf_pow_orderOf_div hpos.ne' (Nat.minFac_dvd (orderOf φ))
  have h1 : φ ^ (orderOf φ / (orderOf φ).minFac) = 1 :=
    end_eq_one_of_pow_prime_eq_one hq
      (by rw [← pow_mul, Nat.div_mul_cancel (Nat.minFac_dvd _), pow_orderOf_eq_one])
      (h.pow_sub_one _)
  rw [h1, orderOf_one] at hord
  exact hq.one_lt.ne hord

/-- Element form over any free `ℤ_[l]`-module (finite rank not needed). -/
theorem eq_one_of_isOfFinOrder_of_free [Module.Free ℤ_[l] M] {g : M ≃ₗ[ℤ_[l]] M}
    (hg : ∀ x, g x - x ∈ (modulus l : ℤ_[l]) • (⊤ : Submodule ℤ_[l] M))
    (hfin : IsOfFinOrder g) : g = 1 := by
  have hφ : MapsIntoPow l (modulusExp l) ((g : Module.End ℤ_[l] M) - 1) := by
    intro x
    obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hg x)
    refine ⟨b, ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, LinearEquiv.coe_coe, ← hb, modulus_eq_pow,
      Nat.cast_pow]
  have hfin' : IsOfFinOrder (g : Module.End ℤ_[l] M) := by
    rw [← LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply]
    exact MonoidHom.isOfFinOrder _ hfin
  have h1 := end_eq_one_of_isOfFinOrder hφ hfin'
  apply LinearEquiv.toLinearMap_injective
  rw [h1]
  rfl

/-- **Serre–Tate, Ann. of Math. 88 (1968), p. 497, proof of Corollary 2** (element form).
Let `l` be a prime and `M` a free `ℤ_[l]`-module of finite rank. If an automorphism `g` of `M`
satisfies `g x ≡ x mod l′ M` for all `x`, where `l′ = modulus l` (`4` if `l = 2`, else `l`), and
`g` has finite order, then `g = 1`. -/
theorem eq_one_of_isOfFinOrder [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]
    {g : M ≃ₗ[ℤ_[l]] M} (hg : ∀ x, g x - x ∈ (modulus l : ℤ_[l]) • (⊤ : Submodule ℤ_[l] M))
    (hfin : IsOfFinOrder g) : g = 1 :=
  eq_one_of_isOfFinOrder_of_free hg hfin

variable (l M) in
/-- The submodule `l′ M` of `M`, with `l′ = modulus l`. -/
noncomputable def congrSubmodule : Submodule ℤ_[l] M := (modulus l : ℤ_[l]) • ⊤

theorem map_congrSubmodule (g : M ≃ₗ[ℤ_[l]] M) :
    (congrSubmodule l M).map (g : M →ₗ[ℤ_[l]] M) = congrSubmodule l M := by
  rw [congrSubmodule, Submodule.map_pointwise_smul, Submodule.map_top, LinearEquiv.range]

variable (l M) in
/-- The natural reduction map `Aut(M) → Aut(M / l′ M)`. -/
noncomputable def reduceAut :
    (M ≃ₗ[ℤ_[l]] M) →* ((M ⧸ congrSubmodule l M) ≃ₗ[ℤ_[l]] (M ⧸ congrSubmodule l M)) where
  toFun g := Submodule.Quotient.equiv _ _ g (map_congrSubmodule g)
  map_one' := by
    ext x
    exact Submodule.Quotient.induction_on _ x fun _ => rfl
  map_mul' _ _ := by
    ext x
    exact Submodule.Quotient.induction_on _ x fun _ => rfl

theorem reduceAut_apply_mk (g : M ≃ₗ[ℤ_[l]] M) (x : M) :
    reduceAut l M g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) :=
  rfl

theorem mem_ker_reduceAut_iff {g : M ≃ₗ[ℤ_[l]] M} :
    g ∈ (reduceAut l M).ker ↔ ∀ x, g x - x ∈ congrSubmodule l M := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x
    have hx : (Submodule.Quotient.mk (g x) : M ⧸ congrSubmodule l M) =
        Submodule.Quotient.mk x := congrArg (fun e => e (Submodule.Quotient.mk x)) h
    exact (Submodule.Quotient.eq _).mp hx
  · intro h
    ext y
    exact Submodule.Quotient.induction_on _ y fun z => (Submodule.Quotient.eq _).mpr (h z)

/-- **Serre–Tate, Ann. of Math. 88 (1968), p. 497, proof of Corollary 2** (kernel form). The
kernel of `Aut(M) → Aut(M / l′ M)` contains no element of finite order other than `1`. -/
theorem eq_one_of_mem_ker_reduceAut [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]
    {g : M ≃ₗ[ℤ_[l]] M} (hg : g ∈ (reduceAut l M).ker) (hfin : IsOfFinOrder g) : g = 1 :=
  eq_one_of_isOfFinOrder (mem_ker_reduceAut_iff.mp hg) hfin

/-- The kernel of `Aut(M) → Aut(M / l′ M)`, as a group, has no element of finite order other
than `1`. -/
theorem ker_reduceAut_eq_one_of_isOfFinOrder [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]
    (g : (reduceAut l M).ker) (hfin : IsOfFinOrder g) : g = 1 :=
  Subtype.ext (eq_one_of_mem_ker_reduceAut g.2 (MonoidHom.isOfFinOrder (Subgroup.subtype _) hfin))

/-- Matrix form: a matrix `A ∈ GL n ℤ_[l]` with `A ≡ 1 mod l′` and of finite order is `1`. -/
theorem gl_eq_one_of_isOfFinOrder {n : Type*} [Fintype n] [DecidableEq n] {A : GL n ℤ_[l]}
    (hA : ∃ C : Matrix n n ℤ_[l], (A : Matrix n n ℤ_[l]) = 1 + (modulus l : ℤ_[l]) • C)
    (hfin : IsOfFinOrder A) : A = 1 := by
  obtain ⟨C, hC⟩ := hA
  let e : GL n ℤ_[l] ≃* ((n → ℤ_[l]) ≃ₗ[ℤ_[l]] (n → ℤ_[l])) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  have he : ∀ v, e A v = (A : Matrix n n ℤ_[l]).mulVec v := fun _ => rfl
  apply e.injective
  rw [map_one]
  refine eq_one_of_isOfFinOrder (fun x => ?_) (MonoidHom.isOfFinOrder e.toMonoidHom hfin)
  rw [he, hC, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left, Matrix.smul_mulVec]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-! ## Non-vacuity and sharpness -/

/-- The shear `(a, b) ↦ (a + c b, b)` on `ℤ_[l] × ℤ_[l]`, i.e. `1 + c N` with `N` the nilpotent
matrix `!![0, 1; 0, 0]`. -/
noncomputable def shear (c : ℤ_[l]) : (ℤ_[l] × ℤ_[l]) ≃ₗ[ℤ_[l]] (ℤ_[l] × ℤ_[l]) where
  toFun v := (v.1 + c * v.2, v.2)
  invFun v := (v.1 - c * v.2, v.2)
  map_add' v w := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r v := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv v := by
    refine Prod.ext ?_ rfl
    simp only
    ring
  right_inv v := by
    refine Prod.ext ?_ rfl
    simp only
    ring

theorem shear_apply (c : ℤ_[l]) (v : ℤ_[l] × ℤ_[l]) : shear c v = (v.1 + c * v.2, v.2) :=
  rfl

theorem shear_pow_apply (c : ℤ_[l]) (n : ℕ) (v : ℤ_[l] × ℤ_[l]) :
    (shear c ^ n) v = (v.1 + n * c * v.2, v.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, shear_apply]
    refine Prod.ext ?_ rfl
    push_cast
    ring

theorem shear_sub_mem (c : ℤ_[l]) (v : ℤ_[l] × ℤ_[l]) :
    shear c v - v ∈ c • (⊤ : Submodule ℤ_[l] (ℤ_[l] × ℤ_[l])) := by
  have hv : shear c v - v = c • ((v.2, 0) : ℤ_[l] × ℤ_[l]) := by
    rw [shear_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      ring
    · simp
  rw [hv]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

theorem not_isOfFinOrder_shear {c : ℤ_[l]} (hc : c ≠ 0) : ¬IsOfFinOrder (shear c) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h1 := congrArg (fun g => (g ((0, 1) : ℤ_[l] × ℤ_[l])).1) h
  simp only [shear_pow_apply, LinearEquiv.coe_one, id, zero_add, mul_one] at h1
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact hn.ne' (by exact_mod_cast h0)
  · exact hc h0

/-- Non-vacuity: the congruence hypothesis of `eq_one_of_isOfFinOrder` is met by an
automorphism `g ≠ 1` of infinite order, namely `g = 1 + l′ N` with `N` nilpotent. -/
theorem shear_nonvacuous :
    ∃ g : (ℤ_[l] × ℤ_[l]) ≃ₗ[ℤ_[l]] (ℤ_[l] × ℤ_[l]),
      (∀ x, g x - x ∈ (modulus l : ℤ_[l]) • (⊤ : Submodule ℤ_[l] (ℤ_[l] × ℤ_[l]))) ∧
        g ≠ 1 ∧ ¬IsOfFinOrder g := by
  have hc : (modulus l : ℤ_[l]) ≠ 0 := by
    rw [modulus_eq_pow, Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  refine ⟨shear (modulus l : ℤ_[l]), shear_sub_mem _, ?_, not_isOfFinOrder_shear hc⟩
  intro h
  exact not_isOfFinOrder_shear hc (h ▸ isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩)

/-- Sharpness for `l = 2`: with the modulus `2` instead of `l′ = 4`, the statement fails, since
`-1` on `ℤ_[2]` satisfies `-x - x ∈ 2 • ⊤` and has order `2`. -/
theorem sharp_two :
    ∃ g : ℤ_[2] ≃ₗ[ℤ_[2]] ℤ_[2],
      (∀ x, g x - x ∈ (2 : ℤ_[2]) • (⊤ : Submodule ℤ_[2] ℤ_[2])) ∧ g ^ 2 = 1 ∧ g ≠ 1 := by
  refine ⟨LinearEquiv.neg ℤ_[2], fun x => ?_, ?_, ?_⟩
  · have hx : LinearEquiv.neg ℤ_[2] x - x = (2 : ℤ_[2]) • (-x) := by
      rw [LinearEquiv.coe_neg, Pi.neg_apply, id, smul_eq_mul]
      ring
    rw [hx]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · ext x
    rw [pow_two, LinearEquiv.mul_apply, LinearEquiv.coe_neg, Pi.neg_apply, id, Pi.neg_apply, id,
      neg_neg, LinearEquiv.coe_one, id]
  · intro h
    have h1 := congrArg (fun g => g (1 : ℤ_[2])) h
    simp only [LinearEquiv.coe_neg, Pi.neg_apply, id, LinearEquiv.coe_one] at h1
    have h2 : (2 : ℤ_[2]) = 0 := by linear_combination -h1
    exact two_ne_zero h2

end ZInQ.SerreTate

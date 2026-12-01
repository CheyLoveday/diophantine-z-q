import ZInQKernel.Contrib.PAdicHodge.Basic

/-!
# The quotient topologies on `B_dR⁺/tⁿ`

Let `B_dR⁺ = BDeRhamPlus 𝓞_ℂ_p p` (main's de Rham ring) and `m` its maximal ideal, so that
`m = ker θ⁺ = (ξ) = (t)` and `mⁿ = tⁿ B_dR⁺` for Fontaine's `t`. This file puts on each quotient
`B_dR⁺/tⁿ := B_dR⁺/mⁿ` its `ℚ_p`-Banach topology, the one whose unit ball is the image of
`A_inf = W(𝓞_ℂ_p♭)`, and proves that the absolute Galois group `G_{ℚ_p}` (main's `GQp`, with its
Krull topology) acts jointly continuously, given a uniformizer `t` on which it acts through the
cyclotomic character, and that the graded pieces are the Tate twists `ℂ_p(i)`. Such a `t` is the
interface's predicate `IsCycUniformizer p t` (`m = (t)` and `σ t = χ(σ) t` for all `σ`, in
`PAdicHodge/Basic`), taken here as a hypothesis; Fontaine's `t = log [ε]` satisfies it (main proves
both conditions in `DeRhamPrint.BdRT.fontaineT_reading`, which is not imported here).
Topologies are definitions, used as local instances; nothing here is a global instance. No
topology on `B_dR⁺` or `B_dR` themselves is needed or defined.

## Main definitions

* `BdRPlusQuot p n`: `B_dR⁺/mⁿ`.
* `BdRQuot.latt p n k`: the additive subgroup `pᵏ · A_inf` of `B_dR⁺/tⁿ`.
* `instTopologicalSpaceQuot p n`: the topology on `B_dR⁺/tⁿ` with basis of neighbourhoods of `0`
  the subgroups `pᵏ · A_inf` (`hasBasis_nhds_zero_quot`).
* `moduleQuot p n`: the `ℚ_p`-vector space structure on `B_dR⁺/tⁿ` induced by the interface's
  `qpPlusAlgebra p` (a definition, for local use where the algebra structure on `B_dR⁺` should stay
  out of scope).
* `quotTrans p n`: the transition map `B_dR⁺/tⁿ⁺¹ → B_dR⁺/tⁿ`.
* `quotAct p n σ`: the action of `σ ∈ G_{ℚ_p}` on `B_dR⁺/tⁿ`, induced by main's action on `B_dR⁺`.
* `gradedSub p i`: `tⁱB⁺/tⁱ⁺¹B⁺`, the kernel of `B_dR⁺/tⁱ⁺¹ → B_dR⁺/tⁱ`.
* `gradedEmb p hm i : ℂ_p →ₗ[ℚ_p] B_dR⁺/tⁱ⁺¹`, `θ⁺(y) ↦ [tⁱ y]`, for a generator `t` of `m`
  (`hm : m = (t)`).

## Main results

* `isTopologicalRing_quot`, `t2Space_quot`, `continuousSMul_quot`: `B_dR⁺/tⁿ` is a Hausdorff
  topological ring and a topological `ℚ_p`-vector space.
* `continuous_quotTrans`: the transition maps are continuous.
* `quotOneHomeomorph`: at `n = 1`, `θ⁺` is a homeomorphism `B_dR⁺/t ≃ₜ ℂ_p`.
* `continuous_quotAct`, `quotAct_mem_latt`: each `σ` acts continuously (indeed isometrically).
* `continuous_quot_action_of`: for a cyclotomic uniformizer `t`, the action
  `G_{ℚ_p} × B_dR⁺/tⁿ → B_dR⁺/tⁿ` is continuous.
* `continuous_cpAct_action_of`, `continuous_cycPow_one`: the action `G_{ℚ_p} × ℂ_p → ℂ_p` is
  continuous (given a cyclotomic uniformizer), and so is the cyclotomic character `χ`.
* `isClosedEmbedding_gradedEmb`, `range_gradedEmb`, `isClosed_gradedSub`, `quotAct_gradedEmb`:
  `tⁱB⁺/tⁱ⁺¹B⁺` is a closed subspace of `B_dR⁺/tⁱ⁺¹`, and `gradedEmb` is a homeomorphism from `ℂ_p`
  onto it; for a cyclotomic uniformizer, `σ` acts on it as `z ↦ χ(σ)ⁱ σ(z)` on `ℂ_p(i)`.

## The proof of joint continuity

Each `σ` preserves `pᵏ · A_inf`, so it suffices to show that every `x` has `pᵏ`-small orbit under
an open subgroup (`orbitSmall`). This goes by induction on `n`: write a lift `z` of `x` as
`z = y + pᵏ[a] + t z₁`, where `y` is a Hensel lift of an algebraic approximation of `θ⁺(z)`
(`exists_fixed_lift`, fixed by an open subgroup), `[a]` comes from `A_inf`, and `t z₁` is handled by
the induction hypothesis together with the continuity of `χ` (`eventually_cycPow_sub_one`,
`orbitSmall_t_mul`).
-/

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer ZInQ.Contrib.G9.BdrKer.Cp
  DeRhamPrint.TDict
open Topology Filter

namespace ZInQ.Contrib.PAdicHodge

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- `B_dR⁺/tⁿ`: the quotient of Mathlib's `BDeRhamPlus 𝓞_ℂ_[p] p` by the `n`-th power of its
maximal ideal `m = ker θ⁺ = (ξ)`. For any uniformizer `t` of the discrete valuation ring `B_dR⁺`,
`mⁿ = tⁿ B_dR⁺`. -/
abbrev BdRPlusQuot (n : ℕ) : Type :=
  BDeRhamPlus 𝓞_ℂ_[p] p ⧸ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n

namespace BdRQuot

/-- `pᵏ · A_inf` in `B_dR⁺/tⁿ`: the elements `pᵏ · [a]` with `a ∈ A_inf = W(𝓞_ℂ_p♭)`, where
`[a]` is the class of the image of `a` in `B_dR⁺`. -/
def latt (n k : ℕ) : AddSubgroup (BdRPlusQuot p n) where
  carrier := {x | ∃ a : WittVector p (PreTilt 𝓞_ℂ_[p] p),
    (p : BdRPlusQuot p n) ^ k * Ideal.Quotient.mk _ (plus p a) = x}
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [map_add, map_add, mul_add]⟩
  zero_mem' := ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by rw [map_neg, map_neg, mul_neg]⟩

variable {p}

/-- Membership in `latt p n k`: `x = pᵏ · [a]` for some `a ∈ A_inf`. -/
theorem mem_latt {n k : ℕ} {x : BdRPlusQuot p n} :
    x ∈ latt p n k ↔ ∃ a : WittVector p (PreTilt 𝓞_ℂ_[p] p),
      (p : BdRPlusQuot p n) ^ k * Ideal.Quotient.mk _ (plus p a) = x :=
  Iff.rfl

/-- The class of the image of `a ∈ A_inf` lies in `latt p n 0`. -/
theorem mk_plus_mem_latt (n : ℕ) (a : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    Ideal.Quotient.mk _ (plus p a) ∈ latt p n 0 :=
  ⟨a, by rw [pow_zero, one_mul]⟩

/-- `x ∈ pᵏ · A_inf` implies `pʲ x ∈ pʲ⁺ᵏ · A_inf`. -/
theorem pow_mul_mem_latt {n k : ℕ} {x : BdRPlusQuot p n} (hx : x ∈ latt p n k) (j : ℕ) :
    (p : BdRPlusQuot p n) ^ j * x ∈ latt p n (j + k) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a, by rw [pow_add, mul_assoc]⟩

/-- For `k ≤ l`, `pˡ · A_inf ⊆ pᵏ · A_inf`. -/
theorem latt_antitone {n k l : ℕ} (h : k ≤ l) : latt p n l ≤ latt p n k := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ j * a, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, pow_add, mul_assoc]

/-- `x ∈ pᵏ · A_inf` and `y ∈ pˡ · A_inf` imply `x y ∈ pᵏ⁺ˡ · A_inf`. -/
theorem mul_mem_latt {n k l : ℕ} {x y : BdRPlusQuot p n} (hx : x ∈ latt p n k)
    (hy : y ∈ latt p n l) : x * y ∈ latt p n (k + l) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by rw [map_mul, map_mul, pow_add]; ring⟩

variable (p)

/-- `θ⁺([w]) = θ(w)` in `ℂ_p` for `w ∈ A_inf`: on the image of `A_inf`, `θ⁺` is Fontaine's `θ`. -/
theorem thetaPlusCp_plus (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    thetaPlusCp p (plus p w) =
      ((WittVector.fontaineTheta 𝓞_ℂ_[p] p w : 𝓞_ℂ_[p]) : ℂ_[p]) := by
  change awayEquivCp p (thetaPlus p (plus p w)) = _
  rw [thetaPlus_plus, AlgEquiv.commutes]
  rfl

/-- `‖θ⁺([w])‖ ≤ 1` for `w ∈ A_inf`. -/
theorem norm_thetaPlusCp_plus_le (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    ‖thetaPlusCp p (plus p w)‖ ≤ 1 := by
  rw [thetaPlusCp_plus]
  exact (Cp.mem_O_iff p _).1 (WittVector.fontaineTheta 𝓞_ℂ_[p] p w).2

/-- Every `c ∈ ℂ_p` has `‖pᵐ c‖ ≤ 1` for some `m`. -/
theorem exists_pow_mul_norm_le_one (c : ℂ_[p]) : ∃ m : ℕ, ‖(p : ℂ_[p]) ^ m * c‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖c‖ + 1) by positivity)
    (Cp.norm_p_lt_one p)
  refine ⟨m, ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : ‖(p : ℂ_[p])‖ ^ m * (‖c‖ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hm
  nlinarith [norm_nonneg c, pow_nonneg (norm_nonneg (p : ℂ_[p])) m]

/-- An element of `ℂ_p` of norm at most `‖p‖ᵏ` is `pᵏ θ(a)` for some `a ∈ A_inf`. -/
theorem exists_eq_pow_mul_theta {c : ℂ_[p]} {k : ℕ} (hc : ‖c‖ ≤ ‖(p : ℂ_[p])‖ ^ k) :
    ∃ a : WittVector p (PreTilt 𝓞_ℂ_[p] p),
      c = (p : ℂ_[p]) ^ k * thetaPlusCp p (plus p a) := by
  have hp0 : (p : ℂ_[p]) ^ k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hu : ‖c / (p : ℂ_[p]) ^ k‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hc (by positivity)
  obtain ⟨a, ha⟩ := fontaineTheta_surjective p ⟨_, (Cp.mem_O_iff p _).2 hu⟩
  refine ⟨a, ?_⟩
  rw [thetaPlusCp_plus, ha]
  change c = (p : ℂ_[p]) ^ k * (c / (p : ℂ_[p]) ^ k)
  field_simp

/-- For `z ∈ B_dR⁺` there are `m`, `a ∈ A_inf` and `z₁ ∈ B_dR⁺` with `pᵐ z = [a] + [ξ] z₁`. -/
theorem exists_decomp (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    ∃ (m : ℕ) (a : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (z₁ : BDeRhamPlus 𝓞_ℂ_[p] p),
      (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ m * z = plus p a + plus p (xi p) * z₁ := by
  obtain ⟨m, hm⟩ := exists_pow_mul_norm_le_one p (thetaPlusCp p z)
  obtain ⟨a, ha⟩ := fontaineTheta_surjective p ⟨_, (Cp.mem_O_iff p _).2 hm⟩
  have hker : (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ m * z - plus p a ∈ RingHom.ker (thetaPlusCp p) := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast, thetaPlusCp_plus, ha]
    exact sub_self _
  rw [ker_thetaPlusCp, Ideal.mem_span_singleton'] at hker
  obtain ⟨z₁, hz₁⟩ := hker
  exact ⟨m, a, z₁, by rw [plus_xi]; linear_combination -hz₁⟩

/-- For `z ∈ B_dR⁺` and `n` there are `m` and `a ∈ A_inf` with `pᵐ z − [a] ∈ mⁿ`. -/
theorem exists_pow_mul_sub_plus_mem (n : ℕ) (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    ∃ (m : ℕ) (a : WittVector p (PreTilt 𝓞_ℂ_[p] p)),
      (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ m * z - plus p a ∈
        IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
  induction n generalizing z with
  | zero => exact ⟨0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨m₀, a₀, z₁, h₀⟩ := exists_decomp p z
    obtain ⟨m₁, a₁, h₁⟩ := ih z₁
    refine ⟨m₀ + m₁, (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ m₁ * a₀ + xi p * a₁, ?_⟩
    have e : (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ (m₀ + m₁) * z -
        plus p ((p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ m₁ * a₀ + xi p * a₁) =
        plus p (xi p) * ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ m₁ * z₁ - plus p a₁) := by
      rw [map_add, map_mul, map_mul, map_pow, map_natCast, pow_add]
      linear_combination (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ m₁ * h₀
    rw [e, pow_succ']
    exact Ideal.mul_mem_mul (by rw [plus_xi]; exact varpi_mem_max) h₁

/-- Every `x ∈ B_dR⁺/tⁿ` has `pᵐ x ∈ latt p n 0` for some `m`. -/
theorem exists_pow_mul_mem_latt_zero (n : ℕ) (x : BdRPlusQuot p n) :
    ∃ m : ℕ, (p : BdRPlusQuot p n) ^ m * x ∈ latt p n 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨m, a, h⟩ := exists_pow_mul_sub_plus_mem p n z
  refine ⟨m, a, ?_⟩
  rw [pow_zero, one_mul, eq_comm, ← map_natCast (Ideal.Quotient.mk _), ← map_pow, ← map_mul]
  exact Ideal.Quotient.eq.2 h

/-- **Saturation**: if the image of `a ∈ A_inf` in `B_dR⁺` lies in `mⁿ`, then `a ∈ ξⁿ A_inf`. -/
theorem mem_span_xi_pow_of_plus_mem (n : ℕ) (a : WittVector p (PreTilt 𝓞_ℂ_[p] p))
    (ha : plus p a ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n) :
    a ∈ Ideal.span {xi p ^ n} := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h1 : plus p a ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) :=
      Ideal.pow_le_self (Nat.succ_ne_zero n) ha
    rw [plus_mem_max_iff, ← RingHom.mem_ker, ker_fontaineTheta_Cp,
      Ideal.mem_span_singleton'] at h1
    obtain ⟨c, rfl⟩ := h1
    have h2 : plus p c ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
      rw [maximalIdeal_BDeRhamPlus, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha ⊢
      obtain ⟨d, hd⟩ := ha
      refine ⟨d, ?_⟩
      rw [map_mul, plus_xi, pow_succ, ← mul_assoc] at hd
      exact mul_right_cancel₀ varpi_ne_zero hd
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (ih c h2)
    exact Ideal.mem_span_singleton'.2 ⟨e, by rw [← he, pow_succ]; ring⟩

/-- `[ξ]ⁿ y ∈ mⁿ⁺¹` implies `y ∈ m`. -/
theorem mem_max_of_xi_pow_mul_mem {n : ℕ} {y : BDeRhamPlus 𝓞_ℂ_[p] p}
    (h : plus p (xi p) ^ n * y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (n + 1)) :
    y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [maximalIdeal_BDeRhamPlus, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  rw [maximalIdeal_BDeRhamPlus, Ideal.mem_span_singleton']
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  rw [plus_xi, pow_succ, ← mul_assoc, mul_comm _ y] at hd
  exact (mul_right_cancel₀ (pow_ne_zero n varpi_ne_zero) (by rw [← hd]; ring)).symm

end BdRQuot

open BdRQuot

/-- The transition map `B_dR⁺/tⁿ⁺¹ → B_dR⁺/tⁿ`. -/
abbrev quotTrans (n : ℕ) : BdRPlusQuot p (n + 1) →+* BdRPlusQuot p n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))

/-- The transition map carries `pᵏ · A_inf` into `pᵏ · A_inf`. -/
theorem quotTrans_mem_latt {n k : ℕ} {x : BdRPlusQuot p (n + 1)} (hx : x ∈ latt p (n + 1) k) :
    quotTrans p n x ∈ latt p n k := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a, by rw [map_mul, map_pow, map_natCast, Ideal.Quotient.factor_mk]⟩

/-- `B_dR⁺/t⁰` is the zero ring. -/
theorem subsingleton_quot_zero : Subsingleton (BdRPlusQuot p 0) :=
  Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top])

/-- **Separation**: `⋂ₖ pᵏ · A_inf = 0` in `B_dR⁺/tⁿ`. -/
theorem eq_zero_of_forall_mem_latt (n : ℕ) (x : BdRPlusQuot p n) (hx : ∀ k, x ∈ latt p n k) :
    x = 0 := by
  induction n with
  | zero => exact (subsingleton_quot_zero p).elim _ _
  | succ n ih =>
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hz : z ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
      have h := ih (quotTrans p n (Ideal.Quotient.mk _ z)) fun k => quotTrans_mem_latt p (hx k)
      rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h
    have hz' := hz
    rw [maximalIdeal_BDeRhamPlus, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hz'
    obtain ⟨w, rfl⟩ := hz'
    have hθ : ∀ k : ℕ, ‖thetaPlusCp p w‖ ≤ ‖(p : ℂ_[p])‖ ^ k := by
      intro k
      obtain ⟨a, ha⟩ := hx k
      have hd : (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a - w * ofPlus _ p (xi' p) ^ n ∈
          IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, map_mul, map_pow, map_natCast, ha]
      have hmn : (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a ∈
          IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
        have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ n) hd) hz
        rwa [sub_add_cancel] at this
      have hpu : IsUnit ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k) :=
        (isUnit_natCast p (Fact.out : p.Prime).ne_zero).pow k
      rw [Ideal.unit_mul_mem_iff_mem _ hpu] at hmn
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (mem_span_xi_pow_of_plus_mem p n a hmn)
      have hm : plus p (xi p) ^ n * ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p e - w) ∈
          IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (n + 1) := by
        have e1 : plus p (xi p) ^ n * ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p e - w) =
            (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a - w * ofPlus _ p (xi' p) ^ n := by
          rw [← he, map_mul, map_pow, plus_xi]; ring
        rw [e1]; exact hd
      have h3 := mem_max_of_xi_pow_mul_mem p hm
      rw [maximalIdeal_BDeRhamPlus, ← ker_thetaPlusCp, RingHom.mem_ker, map_sub, map_mul,
        map_pow, map_natCast, sub_eq_zero] at h3
      rw [← h3, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_thetaPlusCp_plus_le p e)
    have hw : thetaPlusCp p w = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hne) (Cp.norm_p_lt_one p)
      exact absurd (hθ k) (not_le.2 hk)
    rw [← RingHom.mem_ker, ker_thetaPlusCp, Ideal.mem_span_singleton'] at hw
    obtain ⟨v, rfl⟩ := hw
    rw [Ideal.Quotient.eq_zero_iff_mem, maximalIdeal_BDeRhamPlus, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton']
    exact ⟨v, by ring⟩

/-- The subgroups `pᵏ · A_inf`, `k ∈ ℕ`, form a `RingSubgroupsBasis` of `B_dR⁺/tⁿ`. -/
theorem ringSubgroupsBasis (n : ℕ) : RingSubgroupsBasis (latt p n) :=
  RingSubgroupsBasis.of_comm _
    (fun i j => ⟨max i j, le_inf (latt_antitone (le_max_left _ _))
      (latt_antitone (le_max_right _ _))⟩)
    (fun i => ⟨i, by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact latt_antitone (Nat.le_add_left i i) (mul_mem_latt hx hy)⟩)
    (fun x i => by
      obtain ⟨m, a, ha⟩ := exists_pow_mul_mem_latt_zero p n x
      refine ⟨i + m, fun y hy => ?_⟩
      obtain ⟨b, rfl⟩ := hy
      refine ⟨a * b, ?_⟩
      change _ = x * _
      rw [pow_zero, one_mul] at ha
      rw [map_mul, map_mul]
      linear_combination (p : BdRPlusQuot p n) ^ i * Ideal.Quotient.mk _ (plus p b) * ha)

/-- **The topology of `B_dR⁺/tⁿ`**: the `ℚ_p`-Banach topology whose unit ball is the image of
`A_inf = W(𝓞_ℂ_p♭)`; the subgroups `pᵏ · A_inf` form a basis of neighbourhoods of `0`. It is
declared as a definition, to be used as a local instance. -/
@[instance_reducible]
def instTopologicalSpaceQuot (n : ℕ) : TopologicalSpace (BdRPlusQuot p n) :=
  (ringSubgroupsBasis p n).topology

/-- `B_dR⁺/tⁿ` is a topological ring. -/
theorem isTopologicalRing_quot (n : ℕ) :
    @IsTopologicalRing (BdRPlusQuot p n) (instTopologicalSpaceQuot p n) _ :=
  (ringSubgroupsBasis p n).toRingFilterBasis.isTopologicalRing

attribute [local instance] instTopologicalSpaceQuot isTopologicalRing_quot

/-- The subgroups `pᵏ · A_inf` form a basis of neighbourhoods of `0`. -/
theorem hasBasis_nhds_zero_quot (n : ℕ) :
    (𝓝 (0 : BdRPlusQuot p n)).HasBasis (fun _ => True) fun k => (latt p n k : Set _) :=
  (ringSubgroupsBasis p n).hasBasis_nhds_zero

/-- The sets `{y | y − x ∈ pᵏ · A_inf}` form a basis of neighbourhoods of `x`. -/
theorem hasBasis_nhds_quot (n : ℕ) (x : BdRPlusQuot p n) :
    (𝓝 x).HasBasis (fun _ => True) fun k => {y | y - x ∈ latt p n k} :=
  (ringSubgroupsBasis p n).hasBasis_nhds x

/-- `B_dR⁺/tⁿ` is Hausdorff. -/
theorem t2Space_quot (n : ℕ) : T2Space (BdRPlusQuot p n) :=
  IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => by
    by_contra h
    push Not at h
    exact hx (eq_zero_of_forall_mem_latt p n x fun k =>
      h _ ((hasBasis_nhds_zero_quot p n).mem_of_mem trivial))

/-- The transition map `B_dR⁺/tⁿ⁺¹ → B_dR⁺/tⁿ` is continuous. -/
theorem continuous_quotTrans (n : ℕ) : Continuous (quotTrans p n) := by
  refine continuous_of_continuousAt_zero (quotTrans p n) ?_
  rw [ContinuousAt, map_zero]
  exact ((hasBasis_nhds_zero_quot p (n + 1)).tendsto_iff (hasBasis_nhds_zero_quot p n)).2
    fun k _ => ⟨k, trivial, fun x hx => quotTrans_mem_latt p hx⟩

/-! ## The `ℚ_p`-structure

`B_dR⁺` is a `ℚ_p`-algebra through the interface's `qpPlusAlgebra p` (that is, `qpToPlus p`), used
here as a local instance only. -/

attribute [local instance] qpPlusAlgebra

/-- The `ℚ_p`-vector space structure on `B_dR⁺/tⁿ` induced by `qpPlusAlgebra p`. A definition, for
use as a local instance where the `ℚ_p`-algebra structure on `B_dR⁺` itself should stay out of
scope: with it in scope, instance search builds a second `ℚ_p`-module structure on `B_dR`
(`bdRModuleViaPlus`). -/
@[instance_reducible]
def moduleQuot (n : ℕ) : Module ℚ_[p] (BdRPlusQuot p n) :=
  inferInstance

/-- `qpToPlus u = [zpToW u]` for `u ∈ ℤ_p`. -/
theorem qpToPlus_algebraMap (u : ℤ_[p]) :
    qpToPlus p (algebraMap ℤ_[p] ℚ_[p] u) = plus p (zpToW p u) := by
  rw [qpToPlus, RingHom.comp_apply, qpToLoc_algebraMap]
  rfl

/-- The structure map `ℚ_p → B_dR⁺/tⁿ` is `c ↦ [qpToPlus c]`. -/
theorem algebraMap_quot_apply (n : ℕ) (c : ℚ_[p]) :
    algebraMap ℚ_[p] (BdRPlusQuot p n) c = Ideal.Quotient.mk _ (qpToPlus p c) :=
  rfl

/-- `ℚ_p → B_dR⁺/tⁿ` is continuous. -/
theorem continuous_algebraMap_quot (n : ℕ) : Continuous (algebraMap ℚ_[p] (BdRPlusQuot p n)) := by
  refine continuous_of_continuousAt_zero (algebraMap ℚ_[p] (BdRPlusQuot p n)) ?_
  rw [ContinuousAt, map_zero]
  refine (Metric.nhds_basis_closedBall.tendsto_iff (hasBasis_nhds_zero_quot p n)).2
    fun k _ => ⟨‖(p : ℚ_[p])‖ ^ k,
      pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) k, fun c hc => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hc
  have hu : c / (p : ℚ_[p]) ^ k ∈ PadicInt.subring p := by
    rw [PadicInt.mem_subring_iff, norm_div, norm_pow]
    exact div_le_one_of_le₀ hc (by positivity)
  obtain ⟨u, hu'⟩ : ∃ u : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] u = c / (p : ℚ_[p]) ^ k :=
    ⟨⟨c / (p : ℚ_[p]) ^ k, hu⟩, rfl⟩
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have key : qpToPlus p c = (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p (zpToW p u) := by
    rw [← qpToPlus_algebraMap, ← map_natCast (qpToPlus p), ← map_pow, ← map_mul, hu']
    congr 1
    field_simp
  refine ⟨zpToW p u, ?_⟩
  rw [algebraMap_quot_apply, key, map_mul, map_pow, map_natCast]

/-- `B_dR⁺/tⁿ` is a topological `ℚ_p`-vector space. -/
theorem continuousSMul_quot (n : ℕ) : ContinuousSMul ℚ_[p] (BdRPlusQuot p n) := by
  refine ⟨?_⟩
  simp_rw [Algebra.smul_def]
  exact ((continuous_algebraMap_quot p n).comp continuous_fst).mul continuous_snd

attribute [local instance] continuousSMul_quot t2Space_quot

/-! ## `n = 1`: the topology of `ℂ_p` -/

/-- `B_dR⁺/t ≃ ℂ_p` through `θ⁺`. -/
def quotOneEquiv : BdRPlusQuot p 1 ≃+* ℂ_[p] :=
  (Ideal.quotEquivOfEq (by rw [pow_one, maximalIdeal_BDeRhamPlus, ker_thetaPlusCp])).trans
    (RingHom.quotientKerEquivOfSurjective (thetaPlusCp_surjective p))

/-- `quotOneEquiv [z] = θ⁺ z`. -/
theorem quotOneEquiv_mk (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    quotOneEquiv p (Ideal.Quotient.mk _ z) = thetaPlusCp p z := by
  simp only [quotOneEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- `0 < ‖p‖ᵏ` in `ℂ_p`. -/
theorem norm_p_pow_pos (k : ℕ) : 0 < ‖(p : ℂ_[p])‖ ^ k :=
  pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) k

/-- **At `n = 1` the topology is `ℂ_p`'s**: `θ⁺` induces a homeomorphism
`B_dR⁺/t ≃ₜ ℂ_p`. -/
def quotOneHomeomorph : BdRPlusQuot p 1 ≃ₜ ℂ_[p] where
  toEquiv := (quotOneEquiv p).toEquiv
  continuous_toFun := by
    show Continuous (quotOneEquiv p)
    refine continuous_of_continuousAt_zero (quotOneEquiv p) ?_
    rw [ContinuousAt, map_zero]
    refine ((hasBasis_nhds_zero_quot p 1).tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (Cp.norm_p_lt_one p)
    refine ⟨k, trivial, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := hx
    rw [Metric.mem_ball, dist_zero_right, map_mul, map_pow, map_natCast, quotOneEquiv_mk,
      norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (norm_thetaPlusCp_plus_le p a)) hk
  continuous_invFun := by
    show Continuous (quotOneEquiv p).symm
    refine continuous_of_continuousAt_zero (quotOneEquiv p).symm ?_
    rw [ContinuousAt, map_zero]
    refine (Metric.nhds_basis_ball.tendsto_iff (hasBasis_nhds_zero_quot p 1)).2
      fun k _ => ⟨‖(p : ℂ_[p])‖ ^ k, norm_p_pow_pos p k, fun c hc => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hc
    obtain ⟨a, rfl⟩ := exists_eq_pow_mul_theta p hc.le
    refine ⟨a, ?_⟩
    apply (quotOneEquiv p).injective
    rw [RingEquiv.apply_symm_apply, map_mul, map_pow, map_natCast, quotOneEquiv_mk]

/-- `quotOneHomeomorph [z] = θ⁺ z`. -/
theorem quotOneHomeomorph_mk (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    quotOneHomeomorph p (Ideal.Quotient.mk _ z) = thetaPlusCp p z :=
  quotOneEquiv_mk p z

/-! ## The Galois action -/

/-- Each `σ ∈ G_{ℚ_p}` maps the maximal ideal of `B_dR⁺` into itself. -/
theorem bdrPlusMap_mem_max (σ : GQp p) {y : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hy : y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p)) :
    DR.bdrPlusMap p (oAct p σ) y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [maximalIdeal_BDeRhamPlus, ← ker_thetaPlusCp, RingHom.mem_ker] at hy ⊢
  rw [thetaPlusCp_bdrPlusMap, hy, map_zero]

/-- Each `σ ∈ G_{ℚ_p}` maps `mⁿ` into itself. -/
theorem pow_le_comap_bdrPlusMap (σ : GQp p) (n : ℕ) :
    IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n ≤
      (IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n).comap
        (DR.bdrPlusMap p (oAct p σ)) :=
  (Ideal.pow_right_mono (fun _ hy => bdrPlusMap_mem_max p σ hy) n).trans (Ideal.le_comap_pow _ n)

/-- `σ ∈ G_{ℚ_p}` acting on `B_dR⁺/tⁿ`, induced by main's action on `B_dR⁺`. -/
def quotAct (n : ℕ) (σ : GQp p) : BdRPlusQuot p n →+* BdRPlusQuot p n :=
  Ideal.quotientMap _ (DR.bdrPlusMap p (oAct p σ)) (pow_le_comap_bdrPlusMap p σ n)

/-- `σ [z] = [σ z]`. -/
theorem quotAct_mk (n : ℕ) (σ : GQp p) (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    quotAct p n σ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (DR.bdrPlusMap p (oAct p σ) z) :=
  Ideal.quotientMap_mk

/-- `(σ τ) x = σ (τ x)`. -/
theorem quotAct_mul (n : ℕ) (σ τ : GQp p) (x : BdRPlusQuot p n) :
    quotAct p n (σ * τ) x = quotAct p n σ (quotAct p n τ x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotAct_mk, quotAct_mk, quotAct_mk, oAct_mul, DRFunct.bdrPlusMap_comp, RingHom.comp_apply]

/-- `1 x = x`. -/
theorem quotAct_one (n : ℕ) (x : BdRPlusQuot p n) : quotAct p n 1 x = x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotAct_mk, oAct_one, DRFunct.bdrPlusMap_id, RingHom.id_apply]

/-- Each `σ` fixes the image of `ℚ_p`. -/
theorem quotAct_algebraMap (n : ℕ) (σ : GQp p) (c : ℚ_[p]) :
    quotAct p n σ (algebraMap ℚ_[p] _ c) = algebraMap ℚ_[p] _ c := by
  rw [algebraMap_quot_apply, quotAct_mk, bdrPlusMap_qpToPlus]

/-- Each `σ` is `ℚ_p`-linear. -/
theorem quotAct_smul (n : ℕ) (σ : GQp p) (c : ℚ_[p]) (x : BdRPlusQuot p n) :
    quotAct p n σ (c • x) = c • quotAct p n σ x := by
  rw [Algebra.smul_def, map_mul, quotAct_algebraMap, ← Algebra.smul_def]

/-- The transition maps commute with each `σ`. -/
theorem quotTrans_quotAct (n : ℕ) (σ : GQp p) (x : BdRPlusQuot p (n + 1)) :
    quotTrans p n (quotAct p (n + 1) σ x) = quotAct p n σ (quotTrans p n x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotAct_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, quotAct_mk]

/-- On the image of `A_inf`, `σ` acts through Witt vectors: `σ [w] = [W(σ) w]`, `W(σ)` the map
induced on `W(𝓞_ℂ_p♭)`. -/
theorem bdrPlusMap_plus (σ : GQp p) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    DR.bdrPlusMap p (oAct p σ) (plus p w) =
      plus p (WittVector.map (DR.preTiltMap p (oAct p σ)) w) := by
  change DR.bdrPlusMap p (oAct p σ) (ofLoc p (algebraMap _ _ w)) = ofLoc p (algebraMap _ _ _)
  rw [bdrPlusMap_ofLoc, locMap_algebraMap]

/-- Each `σ` preserves `pᵏ · A_inf`: the action is isometric. -/
theorem quotAct_mem_latt {n k : ℕ} (σ : GQp p) {x : BdRPlusQuot p n} (hx : x ∈ latt p n k) :
    quotAct p n σ x ∈ latt p n k := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨WittVector.map (DR.preTiltMap p (oAct p σ)) a, ?_⟩
  rw [map_mul (quotAct p n σ), map_pow, map_natCast, quotAct_mk, bdrPlusMap_plus]

/-- Each `σ ∈ G_{ℚ_p}` acts continuously on `B_dR⁺/tⁿ`. -/
theorem continuous_quotAct (n : ℕ) (σ : GQp p) : Continuous (quotAct p n σ) := by
  refine continuous_of_continuousAt_zero (quotAct p n σ) ?_
  rw [ContinuousAt, map_zero]
  exact ((hasBasis_nhds_zero_quot p n).tendsto_iff (hasBasis_nhds_zero_quot p n)).2
    fun k _ => ⟨k, trivial, fun x hx => quotAct_mem_latt p σ hx⟩

/-! ## Hensel lifts of algebraic numbers -/

/-- `θ⁺` as a map of `ℚ_p`-algebras. -/
def thetaAlgHom : BDeRhamPlus 𝓞_ℂ_[p] p →ₐ[ℚ_[p]] ℂ_[p] :=
  { thetaPlusCp p with commutes' := thetaPlusCp_qpToPlus p }

/-- `σ` as a `ℚ_p`-algebra endomorphism of `B_dR⁺`. -/
def bdrPlusAlgHom (σ : GQp p) : BDeRhamPlus 𝓞_ℂ_[p] p →ₐ[ℚ_[p]] BDeRhamPlus 𝓞_ℂ_[p] p :=
  { DR.bdrPlusMap p (oAct p σ) with commutes' := bdrPlusMap_qpToPlus p σ }

/-- Every `α ∈ ℚ̄_p` has a lift to `B_dR⁺` under `θ⁺` fixed by `Gal(ℚ̄_p/ℚ_p(α))` (the Hensel lift,
main's `exists_hensel_lift` and `hensel_lift_natural`). -/
theorem exists_fixed_lift (α : PadicAlgCl p) :
    ∃ y : BDeRhamPlus 𝓞_ℂ_[p] p, thetaPlusCp p y = (α : ℂ_[p]) ∧
      ∀ σ ∈ (IntermediateField.adjoin ℚ_[p] ({α} : Set (PadicAlgCl p))).fixingSubgroup,
        DR.bdrPlusMap p (oAct p σ) y = y := by
  set L := IntermediateField.adjoin ℚ_[p] ({α} : Set (PadicAlgCl p))
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  have : HenselianRing (BDeRhamPlus 𝓞_ℂ_[p] p) (RingHom.ker (thetaAlgHom p).toRingHom) := by
    have e : RingHom.ker (thetaAlgHom p).toRingHom = Ideal.span {ofPlus 𝓞_ℂ_[p] p (xi' p)} :=
      ker_thetaPlusCp p
    rw [e]
    infer_instance
  let ιΩ : L →ₐ[ℚ_[p]] ℂ_[p] :=
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp L.val
  have hunit : ∀ y, thetaAlgHom p y ≠ 0 → IsUnit y := by
    intro y hy
    by_contra hnu
    apply hy
    have hm : y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := hnu
    rw [maximalIdeal_BDeRhamPlus, ← ker_thetaPlusCp, RingHom.mem_ker] at hm
    exact hm
  obtain ⟨ι₀, hι₀⟩ := exists_hensel_lift (thetaAlgHom p) (thetaPlusCp_surjective p) hunit ιΩ
  refine ⟨ι₀ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ_[p] α⟩, ?_, fun σ hσ => ?_⟩
  · rw [show thetaPlusCp p _ = thetaAlgHom p _ from rfl, hι₀, PadicComplex.coe_eq]
    rfl
  · refine hensel_lift_natural (thetaAlgHom p) ιΩ ι₀ hι₀ (bdrPlusAlgHom p σ)
      (AlgHom.id ℚ_[p] _) (fun x => ?_) _
    change thetaPlusCp p (DR.bdrPlusMap p (oAct p σ) (ι₀ x)) = ιΩ x
    rw [thetaPlusCp_bdrPlusMap, show thetaPlusCp p (ι₀ x) = ιΩ x from hι₀ x]
    change cpAct p σ (algebraMap (PadicAlgCl p) ℂ_[p] (x : PadicAlgCl p)) =
      algebraMap (PadicAlgCl p) ℂ_[p] (x : PadicAlgCl p)
    rw [← PadicComplex.coe_eq, cpAct_coe, (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ x x.2]

/-! ## Continuity of the cyclotomic character -/

/-- For `σ` in a neighbourhood of `1` in `G_{ℚ_p}`, `χ(σ) − 1 = pᵐ u` with `u ∈ ℤ_p`. -/
theorem eventually_cycPow_sub_one (m : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : GQp p), ∃ u : ℤ_[p],
      cycPow p σ 1 - 1 = (p : ℚ_[p]) ^ m * algebraMap ℤ_[p] ℚ_[p] u := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ m)
  set L := IntermediateField.adjoin ℚ_[p] ({ζ} : Set (PadicAlgCl p))
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  filter_upwards [(IntermediateField.fixingSubgroup_isOpen L).mem_nhds
    (Subgroup.one_mem _)] with σ hσ
  have hfix : σ ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ ζ
    (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ)
  have hspec := cyclotomicCharacter.spec (L := PadicAlgCl p) p (n := m) σ.toRingEquiv ζ
    hζ.pow_eq_one
  have h1 : PadicInt.toZModPow m ((cyc p σ : ℤ_[p])) = 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt⟩
      apply ZMod.val_injective
      rw [ZMod.val_one]
      apply hζ.pow_inj (ZMod.val_lt _) (Fact.out : 1 < p ^ m)
      rw [pow_one]
      have h2 : σ.toRingEquiv ζ = ζ := hfix
      rw [hspec] at h2
      exact h2
  have h2 : ((cyc p σ : ℤ_[p])) - 1 ∈ RingHom.ker (PadicInt.toZModPow m) := by
    rw [RingHom.mem_ker, map_sub, map_one, h1, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h2
  obtain ⟨u, hu⟩ := h2
  refine ⟨u, ?_⟩
  have h3 := congrArg (algebraMap ℤ_[p] ℚ_[p]) hu
  rw [map_mul, map_pow, map_natCast, map_sub, map_one] at h3
  simp only [cycPow, zpow_one]
  rw [mul_comm]
  exact h3.symm

/-! ## Orbit continuity and joint continuity of the action -/

namespace IsCycUniformizer

variable {p} {t : BDeRhamPlus 𝓞_ℂ_[p] p}

/-- A cyclotomic uniformizer lies in the maximal ideal. -/
theorem t_mem (ht : IsCycUniformizer p t) :
    t ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [ht.1]
  exact Ideal.mem_span_singleton_self _

/-- For a cyclotomic uniformizer `t`, `ker θ⁺ = (t)`. -/
theorem ker_thetaPlusCp_eq (ht : IsCycUniformizer p t) :
    RingHom.ker (thetaPlusCp p) = Ideal.span {t} := by
  rw [ker_thetaPlusCp, ← maximalIdeal_BDeRhamPlus, ht.1]

end IsCycUniformizer

/-- `x ∈ B_dR⁺/tⁿ` moves by at most `pᵏ · A_inf` under every `σ` near `1`. -/
def OrbitSmall (n k : ℕ) (x : BdRPlusQuot p n) : Prop :=
  ∀ᶠ σ in 𝓝 (1 : GQp p), quotAct p n σ x - x ∈ latt p n k

/-- Small orbits are stable under addition. -/
theorem OrbitSmall.add {n k : ℕ} {x y : BdRPlusQuot p n} (hx : OrbitSmall p n k x)
    (hy : OrbitSmall p n k y) : OrbitSmall p n k (x + y) := by
  filter_upwards [hx, hy] with σ h1 h2
  rw [map_add, add_sub_add_comm]
  exact add_mem h1 h2

/-- Elements of `pᵏ · A_inf` have `pᵏ`-small orbits. -/
theorem orbitSmall_of_mem_latt {n k : ℕ} {x : BdRPlusQuot p n} (hx : x ∈ latt p n k) :
    OrbitSmall p n k x :=
  Filter.Eventually.of_forall fun σ => sub_mem (quotAct_mem_latt p σ hx) hx

/-- `σ (pᵉ x) = pᵉ σ x`. -/
theorem quotAct_natCast_pow_mul (n : ℕ) (σ : GQp p) (e : ℕ) (x : BdRPlusQuot p n) :
    quotAct p n σ ((p : BdRPlusQuot p n) ^ e * x) =
      (p : BdRPlusQuot p n) ^ e * quotAct p n σ x := by
  rw [map_mul, map_pow, map_natCast]

/-- For a cyclotomic uniformizer `t`: if the class of `z` in `B_dR⁺/tⁿ` has `pᵏ`-small orbit for
every `k`, then the class of `t z` in `B_dR⁺/tⁿ⁺¹` has `pᵏ`-small orbit. -/
theorem orbitSmall_t_mul {t : BDeRhamPlus 𝓞_ℂ_[p] p} (ht : IsCycUniformizer p t) {n : ℕ}
    (z : BDeRhamPlus 𝓞_ℂ_[p] p) (h : ∀ k, OrbitSmall p n k (Ideal.Quotient.mk _ z)) (k : ℕ) :
    OrbitSmall p (n + 1) k (Ideal.Quotient.mk _ (t * z)) := by
  obtain ⟨c, a, ha⟩ := exists_pow_mul_mem_latt_zero p (n + 1) (Ideal.Quotient.mk _ t)
  obtain ⟨e, b, hb⟩ := exists_pow_mul_mem_latt_zero p (n + 1) (Ideal.Quotient.mk _ z)
  rw [pow_zero, one_mul] at ha hb
  filter_upwards [h (k + c), eventually_cycPow_sub_one p (k + c + e)] with σ hσ hχ
  obtain ⟨u, hu⟩ := hχ
  obtain ⟨d, hd⟩ := hσ
  -- the `B_dR⁺/tⁿ` information, lifted to `B_dR⁺`
  have hd' : (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ (k + c) * plus p d -
      (DR.bdrPlusMap p (oAct p σ) z - z) ∈
        IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
    rw [← Ideal.Quotient.eq, map_mul, map_pow, map_natCast, hd, quotAct_mk, map_sub]
  have hA : Ideal.Quotient.mk (IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (n + 1))
      (t * (DR.bdrPlusMap p (oAct p σ) z - z)) = (p : BdRPlusQuot p (n + 1)) ^ (k + c) *
        Ideal.Quotient.mk _ t * Ideal.Quotient.mk _ (plus p d) := by
    have h1 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (n + 1))
        (t * (DR.bdrPlusMap p (oAct p σ) z - z)) =
        Ideal.Quotient.mk _ ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ (k + c) * t * plus p d) := by
      rw [Ideal.Quotient.eq]
      have hm := Ideal.mul_mem_mul ht.t_mem hd'
      rw [← pow_succ'] at hm
      have e1 : t * (DR.bdrPlusMap p (oAct p σ) z - z) -
          (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ (k + c) * t * plus p d =
          -(t * ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ (k + c) * plus p d -
            (DR.bdrPlusMap p (oAct p σ) z - z))) := by ring
      rw [e1]
      exact neg_mem hm
    rw [h1, map_mul, map_mul, map_pow, map_natCast]
  have hχ' : qpToPlus p (cycPow p σ 1) - 1 =
      (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ (k + c + e) * plus p (zpToW p u) := by
    rw [← map_one (qpToPlus p), ← map_sub, hu, map_mul, map_pow, map_natCast,
      qpToPlus_algebraMap]
  have hsb : (p : BdRPlusQuot p (n + 1)) ^ e * quotAct p (n + 1) σ (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (plus p (WittVector.map (DR.preTiltMap p (oAct p σ)) b)) := by
    rw [← quotAct_natCast_pow_mul, ← hb, quotAct_mk, bdrPlusMap_plus]
  have hsplit : quotAct p (n + 1) σ (Ideal.Quotient.mk _ (t * z)) -
      Ideal.Quotient.mk _ (t * z) =
      Ideal.Quotient.mk _ (t * (DR.bdrPlusMap p (oAct p σ) z - z)) +
        Ideal.Quotient.mk _ (qpToPlus p (cycPow p σ 1) - 1) * Ideal.Quotient.mk _ t *
          quotAct p (n + 1) σ (Ideal.Quotient.mk _ z) := by
    rw [quotAct_mk, quotAct_mk, ← map_sub, ← map_mul, ← map_mul, ← map_add,
      map_mul (DR.bdrPlusMap p (oAct p σ)), ht.2 σ]
    congr 1
    ring
  rw [hsplit, hA, hχ']
  refine add_mem ⟨a * d, ?_⟩ ⟨zpToW p u * a * WittVector.map (DR.preTiltMap p (oAct p σ)) b, ?_⟩
  · simp only [map_mul]
    rw [ha]
    ring
  · simp only [map_mul, map_pow, map_natCast]
    rw [ha, ← hsb]
    ring

/-- **Orbit continuity**: for a cyclotomic uniformizer `t`, every `x ∈ B_dR⁺/tⁿ` moves by at
most `pᵏ · A_inf` under every `σ` in a neighbourhood of `1`. -/
theorem orbitSmall {t : BDeRhamPlus 𝓞_ℂ_[p] p} (ht : IsCycUniformizer p t) (n : ℕ)
    (z : BDeRhamPlus 𝓞_ℂ_[p] p) (k : ℕ) :
    OrbitSmall p n k (Ideal.Quotient.mk _ z) := by
  induction n generalizing z k with
  | zero =>
    exact Filter.Eventually.of_forall fun σ => by
      rw [(subsingleton_quot_zero p).elim (quotAct p 0 σ _ - _) 0]
      exact zero_mem _
  | succ n ih =>
    obtain ⟨α, hα⟩ := Metric.denseRange_iff.1 UniformSpace.Completion.denseRange_coe
      (thetaPlusCp p z) _ (norm_p_pow_pos p k)
    obtain ⟨y, hyθ, hyfix⟩ := exists_fixed_lift p α
    have hle : ‖thetaPlusCp p (z - y)‖ ≤ ‖(p : ℂ_[p])‖ ^ k := by
      rw [map_sub, hyθ, ← dist_eq_norm]
      exact hα.le
    obtain ⟨a, ha⟩ := exists_eq_pow_mul_theta p hle
    have hker : z - y - (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a ∈
        RingHom.ker (thetaPlusCp p) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast, ← ha, sub_self]
    rw [ht.ker_thetaPlusCp_eq, Ideal.mem_span_singleton'] at hker
    obtain ⟨z₁, hz₁⟩ := hker
    have hz : z = y + (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a + t * z₁ := by
      linear_combination -hz₁
    rw [hz, map_add, map_add]
    refine (OrbitSmall.add p (OrbitSmall.add p ?_ ?_) ?_)
    · have : FiniteDimensional ℚ_[p]
          (IntermediateField.adjoin ℚ_[p] ({α} : Set (PadicAlgCl p))) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
      filter_upwards [(IntermediateField.fixingSubgroup_isOpen
        (IntermediateField.adjoin ℚ_[p] ({α} : Set (PadicAlgCl p)))).mem_nhds
        (Subgroup.one_mem _)] with σ hσ
      rw [quotAct_mk, hyfix σ hσ, sub_self]
      exact zero_mem _
    · exact orbitSmall_of_mem_latt p ⟨a, by rw [map_mul, map_pow, map_natCast]⟩
    · exact orbitSmall_t_mul p ht z₁ (fun k' => ih z₁ k') k

/-- **Joint continuity** of the `G_{ℚ_p}`-action on `B_dR⁺/tⁿ`, given a uniformizer on which the
action is cyclotomic. -/
theorem continuous_quot_action_of {t : BDeRhamPlus 𝓞_ℂ_[p] p} (ht : IsCycUniformizer p t)
    (n : ℕ) :
    Continuous (fun q : GQp p × BdRPlusQuot p n => quotAct p n q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨σ₀, x₀⟩
  rw [ContinuousAt, (hasBasis_nhds_quot p n _).tendsto_right_iff]
  intro k _
  obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective x₀
  have h1 : ∀ᶠ σ in 𝓝 σ₀, quotAct p n (σ₀⁻¹ * σ) (Ideal.Quotient.mk _ z₀) -
      Ideal.Quotient.mk _ z₀ ∈ latt p n k := by
    have hc : Tendsto (fun σ => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
      have hcont : Continuous fun σ : GQp p => σ₀⁻¹ * σ := continuous_const.mul continuous_id
      have := hcont.tendsto σ₀
      rwa [inv_mul_cancel] at this
    exact hc.eventually (orbitSmall p ht n z₀ k)
  have h2 : ∀ᶠ x in 𝓝 (Ideal.Quotient.mk _ z₀), x - Ideal.Quotient.mk _ z₀ ∈ latt p n k :=
    (hasBasis_nhds_quot p n _).mem_of_mem trivial
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with q hq
  obtain ⟨hσ, hx⟩ := hq
  have e : quotAct p n q.1 q.2 - quotAct p n σ₀ (Ideal.Quotient.mk _ z₀) =
      quotAct p n q.1 (q.2 - Ideal.Quotient.mk _ z₀) +
        quotAct p n σ₀ (quotAct p n (σ₀⁻¹ * q.1) (Ideal.Quotient.mk _ z₀) -
          Ideal.Quotient.mk _ z₀) := by
    rw [map_sub, map_sub, ← quotAct_mul, mul_inv_cancel_left]
    abel
  rw [e]
  exact add_mem (quotAct_mem_latt p _ hx) (quotAct_mem_latt p _ hσ)

/-! ## The action on `ℂ_p` and the cyclotomic character -/

/-- `quotOneHomeomorph` intertwines `σ` on `B_dR⁺/t` with main's action `cpAct p σ` on `ℂ_p`. -/
theorem quotOneHomeomorph_quotAct (σ : GQp p) (x : BdRPlusQuot p 1) :
    quotOneHomeomorph p (quotAct p 1 σ x) = cpAct p σ (quotOneHomeomorph p x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotAct_mk, quotOneHomeomorph_mk, quotOneHomeomorph_mk, thetaPlusCp_bdrPlusMap]

/-- Joint continuity of `G_{ℚ_p} × ℂ_p → ℂ_p`, `(σ, z) ↦ σ(z)`, given a cyclotomic uniformizer. -/
theorem continuous_cpAct_action_of {t : BDeRhamPlus 𝓞_ℂ_[p] p} (ht : IsCycUniformizer p t) :
    Continuous (fun q : GQp p × ℂ_[p] => cpAct p q.1 q.2) := by
  have h : Continuous fun q : GQp p × ℂ_[p] =>
      quotOneHomeomorph p (quotAct p 1 q.1 ((quotOneHomeomorph p).symm q.2)) :=
    (quotOneHomeomorph p).continuous.comp ((continuous_quot_action_of p ht 1).comp₂
      continuous_fst ((quotOneHomeomorph p).symm.continuous.comp continuous_snd))
  refine h.congr fun q => ?_
  rw [quotOneHomeomorph_quotAct, Homeomorph.apply_symm_apply]

/-- `χ(σ τ) = χ(σ) χ(τ)` in `ℚ_p`. -/
theorem cycPow_one_mul (σ τ : GQp p) : cycPow p (σ * τ) 1 = cycPow p σ 1 * cycPow p τ 1 := by
  have h : cyc p (σ * τ) = cyc p σ * cyc p τ :=
    map_mul (cyclotomicCharacter (PadicAlgCl p) p) σ.toRingEquiv τ.toRingEquiv
  simp only [cycPow, zpow_one, h, Units.val_mul, PadicInt.coe_mul]

/-- `χ(1) = 1`. -/
theorem cycPow_one_one : cycPow p 1 1 = 1 := by
  have h : cyc p 1 = 1 := map_one (cyclotomicCharacter (PadicAlgCl p) p)
  simp only [cycPow, zpow_one, h, Units.val_one, PadicInt.coe_one]

/-- The cyclotomic character `σ ↦ χ(σ) ∈ ℚ_p` is continuous on `G_{ℚ_p}`. -/
theorem continuous_cycPow_one : Continuous fun σ : GQp p => cycPow p σ 1 := by
  have h1 : Tendsto (fun σ : GQp p => cycPow p σ 1) (𝓝 1) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
    filter_upwards [eventually_cycPow_sub_one p m] with σ hσ
    obtain ⟨u, hu⟩ := hσ
    rw [dist_eq_norm, hu, norm_mul, norm_pow]
    calc ‖(p : ℚ_[p])‖ ^ m * ‖algebraMap ℤ_[p] ℚ_[p] u‖ ≤ ‖(p : ℚ_[p])‖ ^ m * 1 := by
          gcongr
          exact PadicInt.norm_le_one u
      _ < ε := by rw [mul_one]; exact hm
  rw [continuous_iff_continuousAt]
  intro σ₀
  have h2 : Tendsto (fun σ : GQp p => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
    have hcont : Continuous fun σ : GQp p => σ₀⁻¹ * σ := continuous_const.mul continuous_id
    have := hcont.tendsto σ₀
    rwa [inv_mul_cancel] at this
  have h3 := (h1.comp h2).const_mul (cycPow p σ₀ 1)
  rw [mul_one] at h3
  rw [ContinuousAt]
  refine h3.congr fun σ => ?_
  rw [Function.comp_apply, ← cycPow_one_mul, mul_inv_cancel_left]

/-! ## The graded pieces `tⁱB⁺/tⁱ⁺¹B⁺ ≅ ℂ_p(i)` -/

section Uniformizer

variable {p} {t : BDeRhamPlus 𝓞_ℂ_[p] p}

/-- A generator `t` of the maximal ideal of `B_dR⁺` is nonzero. -/
theorem ne_zero_of_maximalIdeal_eq
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) : t ≠ 0 := by
  rintro rfl
  have h := varpi_mem_max (p := p)
  rw [hm, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h
  exact varpi_ne_zero h

/-- If `t` generates the maximal ideal `m` of `B_dR⁺`, then `mⁿ = (tⁿ)`. -/
theorem maximalIdeal_pow_eq_of
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (n : ℕ) :
    IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n = Ideal.span {t ^ n} := by
  rw [hm, Ideal.span_singleton_pow]

/-- If `t` generates the maximal ideal `m` of `B_dR⁺`, then `tⁱ w ∈ mⁱ⁺¹` forces `w ∈ m`. -/
theorem mem_maximalIdeal_of_pow_mul_mem
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) {i : ℕ}
    {w : BDeRhamPlus 𝓞_ℂ_[p] p}
    (h : t ^ i * w ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (i + 1)) :
    w ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [maximalIdeal_pow_eq_of hm, Ideal.mem_span_singleton'] at h
  rw [hm, Ideal.mem_span_singleton']
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero i (ne_zero_of_maximalIdeal_eq hm))
  rw [← hd]
  ring

/-- If `t` generates the maximal ideal of `B_dR⁺`, then `ker θ⁺ = (t)`. -/
theorem ker_thetaPlusCp_eq_of
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) :
    RingHom.ker (thetaPlusCp p) = Ideal.span {t} := by
  rw [ker_thetaPlusCp, ← maximalIdeal_BDeRhamPlus, hm]

end Uniformizer

namespace IsCycUniformizer

variable {p} {t : BDeRhamPlus 𝓞_ℂ_[p] p}

/-- A cyclotomic uniformizer is nonzero. -/
theorem ne_zero (ht : IsCycUniformizer p t) : t ≠ 0 :=
  ne_zero_of_maximalIdeal_eq ht.1

/-- For a cyclotomic uniformizer `t`, `mⁿ = (tⁿ)`. -/
theorem pow_eq (ht : IsCycUniformizer p t) (n : ℕ) :
    IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n = Ideal.span {t ^ n} :=
  maximalIdeal_pow_eq_of ht.1 n

/-- For a cyclotomic uniformizer `t`, `tⁱ w ∈ mⁱ⁺¹` forces `w ∈ m`. -/
theorem mem_max_of_pow_mul_mem (ht : IsCycUniformizer p t) {i : ℕ} {w : BDeRhamPlus 𝓞_ℂ_[p] p}
    (h : t ^ i * w ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (i + 1)) :
    w ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) :=
  mem_maximalIdeal_of_pow_mul_mem ht.1 h

end IsCycUniformizer

/-- `tⁱB⁺/tⁱ⁺¹B⁺`, the kernel of `B_dR⁺/tⁱ⁺¹ → B_dR⁺/tⁱ`, as a `ℚ_p`-subspace. -/
def gradedSub (i : ℕ) : Submodule ℚ_[p] (BdRPlusQuot p (i + 1)) :=
  (RingHom.ker (quotTrans p i)).restrictScalars ℚ_[p]

/-- `x ∈ tⁱB⁺/tⁱ⁺¹B⁺` iff its image in `B_dR⁺/tⁱ` is `0`. -/
theorem mem_gradedSub {i : ℕ} {x : BdRPlusQuot p (i + 1)} :
    x ∈ gradedSub p i ↔ quotTrans p i x = 0 := by
  rw [gradedSub, Submodule.restrictScalars_mem, RingHom.mem_ker]

/-- `tⁱB⁺/tⁱ⁺¹B⁺` is closed in `B_dR⁺/tⁱ⁺¹`. -/
theorem isClosed_gradedSub (i : ℕ) : IsClosed (gradedSub p i : Set (BdRPlusQuot p (i + 1))) := by
  have : (gradedSub p i : Set (BdRPlusQuot p (i + 1))) = quotTrans p i ⁻¹' {0} := by
    ext x
    exact mem_gradedSub p
  rw [this]
  exact isClosed_singleton.preimage (continuous_quotTrans p i)

/-- `z ↦ [tⁱ ỹ]`, `ỹ` a chosen lift of `z` under `θ⁺`. -/
def gradedFun (t : BDeRhamPlus 𝓞_ℂ_[p] p) (i : ℕ) (z : ℂ_[p]) : BdRPlusQuot p (i + 1) :=
  Ideal.Quotient.mk _ (t ^ i * Function.surjInv (thetaPlusCp_surjective p) z)

variable {p} in
/-- For a generator `t` of the maximal ideal, `gradedFun p t i (θ⁺ y) = [tⁱ y]`: the value does not
depend on the chosen lift. -/
theorem gradedFun_eq {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ)
    (y : BDeRhamPlus 𝓞_ℂ_[p] p) :
    gradedFun p t i (thetaPlusCp p y) = Ideal.Quotient.mk _ (t ^ i * y) := by
  rw [gradedFun, Ideal.Quotient.eq]
  have h : Function.surjInv (thetaPlusCp_surjective p) (thetaPlusCp p y) - y ∈
      Ideal.span {t} := by
    rw [← ker_thetaPlusCp_eq_of hm, RingHom.mem_ker, map_sub,
      Function.surjInv_eq (thetaPlusCp_surjective p), sub_self]
  rw [maximalIdeal_pow_eq_of hm, Ideal.mem_span_singleton']
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨d, by rw [← mul_sub, ← hd]; ring⟩

/-- The `ℚ_p`-linear map `ℂ_p → B_dR⁺/tⁱ⁺¹`, `θ⁺(y) ↦ [tⁱ y]`, for a generator `t` of the maximal
ideal of `B_dR⁺`. -/
def gradedEmb {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ) :
    ℂ_[p] →ₗ[ℚ_[p]] BdRPlusQuot p (i + 1) where
  toFun := gradedFun p t i
  map_add' z w := by
    obtain ⟨y, rfl⟩ := thetaPlusCp_surjective p z
    obtain ⟨y', rfl⟩ := thetaPlusCp_surjective p w
    rw [← map_add, gradedFun_eq hm, gradedFun_eq hm, gradedFun_eq hm, mul_add, map_add]
  map_smul' c z := by
    obtain ⟨y, rfl⟩ := thetaPlusCp_surjective p z
    have h : c • thetaPlusCp p y = thetaPlusCp p (qpToPlus p c * y) := by
      rw [map_mul, thetaPlusCp_qpToPlus, Algebra.smul_def]
    rw [RingHom.id_apply, h, gradedFun_eq hm, gradedFun_eq hm, Algebra.smul_def,
      algebraMap_quot_apply, ← map_mul]
    congr 1
    ring

variable {p} in
/-- `gradedEmb p hm i (θ⁺ y) = [tⁱ y]`. -/
theorem gradedEmb_apply {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ)
    (y : BDeRhamPlus 𝓞_ℂ_[p] p) :
    gradedEmb p hm i (thetaPlusCp p y) = Ideal.Quotient.mk _ (t ^ i * y) :=
  gradedFun_eq hm i y

/-- `gradedEmb p hm i` is injective. -/
theorem gradedEmb_injective {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ) :
    Function.Injective (gradedEmb p hm i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨y, rfl⟩ := thetaPlusCp_surjective p z
  rw [gradedEmb_apply hm, Ideal.Quotient.eq_zero_iff_mem] at hz
  have hy := mem_maximalIdeal_of_pow_mul_mem hm hz
  rwa [maximalIdeal_BDeRhamPlus, ← ker_thetaPlusCp, RingHom.mem_ker] at hy

/-- The range of `gradedEmb p hm i` is `tⁱB⁺/tⁱ⁺¹B⁺`. -/
theorem range_gradedEmb {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ) :
    LinearMap.range (gradedEmb p hm i) = gradedSub p i := by
  ext x
  rw [LinearMap.mem_range, mem_gradedSub]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := thetaPlusCp_surjective p z
    rw [gradedEmb_apply hm, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      maximalIdeal_pow_eq_of hm]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro hx
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, maximalIdeal_pow_eq_of hm,
      Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨thetaPlusCp p y, by rw [gradedEmb_apply hm, mul_comm]⟩

/-- **Equivariance**: for a cyclotomic uniformizer `t`, `σ` acts on `tⁱB⁺/tⁱ⁺¹B⁺` through
`z ↦ χ(σ)ⁱ σ(z)` on `ℂ_p`, i.e. as on `ℂ_p(i)`: `σ (gradedEmb z) = gradedEmb (χ(σ)ⁱ σ(z))`. -/
theorem quotAct_gradedEmb {t : BDeRhamPlus 𝓞_ℂ_[p] p} (ht : IsCycUniformizer p t) (i : ℕ)
    (σ : GQp p) (z : ℂ_[p]) :
    quotAct p (i + 1) σ (gradedEmb p ht.1 i z) =
      gradedEmb p ht.1 i (cycPow p σ 1 ^ i • cpAct p σ z) := by
  obtain ⟨y, rfl⟩ := thetaPlusCp_surjective p z
  have h : cycPow p σ 1 ^ i • cpAct p σ (thetaPlusCp p y) =
      thetaPlusCp p (qpToPlus p (cycPow p σ 1) ^ i * DR.bdrPlusMap p (oAct p σ) y) := by
    rw [map_mul, map_pow, thetaPlusCp_qpToPlus, thetaPlusCp_bdrPlusMap, Algebra.smul_def,
      map_pow]
  rw [h, gradedEmb_apply ht.1, gradedEmb_apply ht.1, quotAct_mk, map_mul, map_pow, ht.2 σ]
  congr 1
  ring

/-- `gradedEmb p hm i : ℂ_p → B_dR⁺/tⁱ⁺¹` is continuous. -/
theorem continuous_gradedEmb {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ) :
    Continuous (gradedEmb p hm i) := by
  obtain ⟨c, a, ha⟩ := exists_pow_mul_mem_latt_zero p (i + 1) (Ideal.Quotient.mk _ (t ^ i))
  rw [pow_zero, one_mul] at ha
  refine continuous_of_continuousAt_zero (gradedEmb p hm i) ?_
  rw [ContinuousAt, map_zero]
  refine (Metric.nhds_basis_ball.tendsto_iff (hasBasis_nhds_zero_quot p (i + 1))).2
    fun k _ => ⟨‖(p : ℂ_[p])‖ ^ (k + c), norm_p_pow_pos p _, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨b, rfl⟩ := exists_eq_pow_mul_theta p hz.le
  have e : (p : ℂ_[p]) ^ (k + c) * thetaPlusCp p (plus p b) =
      thetaPlusCp p ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ (k + c) * plus p b) := by
    rw [map_mul, map_pow, map_natCast]
  refine ⟨a * b, ?_⟩
  rw [e, gradedEmb_apply hm]
  simp only [map_mul, map_pow, map_natCast] at ha ⊢
  rw [ha]
  ring

/-- The inverse of `gradedEmb` on its range is continuous: if `[tⁱ y] ∈ pᵏ · A_inf` in
`B_dR⁺/tⁱ⁺¹`, then `‖θ⁺ y‖ ≤ ‖p‖ᵏ ‖θ⁺ u‖ⁱ` for a unit `u` with `t u = ξ`. Stated as: for every
`ε > 0` there is `k` with `‖z‖ < ε` whenever `gradedEmb z ∈ pᵏ · A_inf`. -/
theorem exists_latt_norm_lt_of_gradedEmb {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ z : ℂ_[p], gradedEmb p hm i z ∈ latt p (i + 1) k → ‖z‖ < ε := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1
    (hm.symm.trans (maximalIdeal_BDeRhamPlus p))
  set C := ‖thetaPlusCp p (u : BDeRhamPlus 𝓞_ℂ_[p] p)‖ ^ i
  have hC : 0 < C + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) (Cp.norm_p_lt_one p)
  refine ⟨k, fun z hx => ?_⟩
  obtain ⟨y, rfl⟩ := thetaPlusCp_surjective p z
  rw [gradedEmb_apply hm] at hx
  obtain ⟨a, ha⟩ := hx
  have hd : (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a - t ^ i * y ∈
      IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (i + 1) := by
    rw [← Ideal.Quotient.eq, map_mul, map_pow, map_natCast, ha]
  have hti : t ^ i * y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ i := by
    rw [maximalIdeal_pow_eq_of hm]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hmi : (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a ∈
      IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ i := by
    have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ i) hd) hti
    rwa [sub_add_cancel] at this
  have hpu : IsUnit ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k) :=
    (isUnit_natCast p (Fact.out : p.Prime).ne_zero).pow k
  rw [Ideal.unit_mul_mem_iff_mem _ hpu] at hmi
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 (mem_span_xi_pow_of_plus_mem p i a hmi)
  have hfa : plus p a = t ^ i * (plus p f * (u : BDeRhamPlus 𝓞_ℂ_[p] p) ^ i) := by
    rw [← hf, map_mul, map_pow, plus_xi, ← hu]
    ring
  have hm' : t ^ i * ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k *
      (plus p f * (u : BDeRhamPlus 𝓞_ℂ_[p] p) ^ i) - y) ∈
      IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ (i + 1) := by
    have e1 : t ^ i * ((p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k *
        (plus p f * (u : BDeRhamPlus 𝓞_ℂ_[p] p) ^ i) - y) =
        (p : BDeRhamPlus 𝓞_ℂ_[p] p) ^ k * plus p a - t ^ i * y := by
      rw [hfa]; ring
    rw [e1]
    exact hd
  have h3 := mem_maximalIdeal_of_pow_mul_mem hm hm'
  rw [maximalIdeal_BDeRhamPlus, ← ker_thetaPlusCp, RingHom.mem_ker, map_sub, sub_eq_zero] at h3
  rw [← h3, map_mul, map_pow, map_natCast, map_mul, map_pow, norm_mul, norm_mul, norm_pow,
    norm_pow]
  calc ‖(p : ℂ_[p])‖ ^ k * (‖thetaPlusCp p (plus p f)‖ *
        ‖thetaPlusCp p (u : BDeRhamPlus 𝓞_ℂ_[p] p)‖ ^ i)
      ≤ ‖(p : ℂ_[p])‖ ^ k * (1 * C) := by
        gcongr
        exact norm_thetaPlusCp_plus_le p f
    _ < ε := by
        rw [one_mul]
        calc ‖(p : ℂ_[p])‖ ^ k * C ≤ ‖(p : ℂ_[p])‖ ^ k * (C + 1) := by gcongr; linarith
          _ < ε / (C + 1) * (C + 1) := by gcongr
          _ = ε := div_mul_cancel₀ ε hC.ne'

/-- **The graded pieces are closed copies of `ℂ_p`**: for a generator `t` of the maximal ideal,
`gradedEmb p hm i : ℂ_p → B_dR⁺/tⁱ⁺¹`, `θ⁺(y) ↦ [tⁱ y]`, is a closed embedding (a homeomorphism
onto its range `tⁱB⁺/tⁱ⁺¹B⁺`, which is closed; `range_gradedEmb`). -/
theorem isClosedEmbedding_gradedEmb {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ) :
    IsClosedEmbedding (gradedEmb p hm i) := by
  let e : ℂ_[p] ≃L[ℚ_[p]] gradedSub p i :=
    { toLinearEquiv := (LinearEquiv.ofInjective (gradedEmb p hm i)
        (gradedEmb_injective p hm i)).trans (LinearEquiv.ofEq _ _ (range_gradedEmb p hm i))
      continuous_toFun := (continuous_gradedEmb p hm i).subtype_mk _
      continuous_invFun := by
        set e₀ := (LinearEquiv.ofInjective (gradedEmb p hm i)
          (gradedEmb_injective p hm i)).trans (LinearEquiv.ofEq _ _ (range_gradedEmb p hm i))
        show Continuous e₀.symm
        refine continuous_of_continuousAt_zero e₀.symm ?_
        rw [ContinuousAt, map_zero]
        have hbasis := ((hasBasis_nhds_zero_quot p (i + 1)).comap
          (Subtype.val : gradedSub p i → BdRPlusQuot p (i + 1)))
        rw [← nhds_subtype_eq_comap] at hbasis
        refine (hbasis.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_latt_norm_lt_of_gradedEmb p hm i hε
        refine ⟨k, trivial, fun x hx => ?_⟩
        obtain ⟨z, rfl⟩ := e₀.surjective x
        rw [Metric.mem_ball, dist_zero_right, LinearEquiv.symm_apply_apply]
        exact hk z hx }
  have h : (gradedEmb p hm i : ℂ_[p] → BdRPlusQuot p (i + 1)) = Subtype.val ∘ e := rfl
  rw [h]
  exact (isClosed_gradedSub p i).isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding

end

end ZInQ.Contrib.PAdicHodge

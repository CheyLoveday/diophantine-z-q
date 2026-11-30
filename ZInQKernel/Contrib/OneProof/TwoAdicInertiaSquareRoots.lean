module

public import ZInQKernel.Contrib.OneProof.TwoAdicInertiaKummer
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Square roots fixed by the Kummer subgroup, and odd indices

Setting of `InertiaValuationData`: `Ω` is a separable closure of `K`, `O` a
`Gal(Ω/K)`-stable valuation subring of `Ω` on whose residue field `Gal(Ω/K)` acts trivially,
`2` is a unit of `O`, and the valuation is discrete on `K` with uniformizer `ϖ`.

* The valuation of `O` is `Gal(Ω/K)`-invariant (`SquareRoots.valuation_map_eq`): every element
  has a finite orbit, and an automorphism strictly decreasing the valuation of `x` would
  strictly decrease it along the whole orbit.
* Every nonzero `a` has a power whose valuation is an integral power of the valuation of `ϖ`
  (`SquareRoots.exists_valuation_pow_eq`, via the constant coefficient of the minimal
  polynomial).
* `exists_sq_eq_fixed`: every nonzero `a` has a square root fixed by every element of
  `kummerN` fixing `a`. Writing the exponent as `2 ^ t * s` with `s` odd, `a ^ s` differs
  from a power of the `2 ^ t`-th root `α t` of `ϖ` by a unit, whose square root is fixed
  because `σ b = -b` is impossible for a unit `b`.
* `kummerN_odd_index`: for every open subgroup `U`, the index of `U ∩ N` in `N` is odd. For
  a closed normal subgroup of finite index, an element of order `2` in the quotient would
  give `b` with `τ b = -b`, contradicting the previous point; the general case reduces to
  the normal core.

Since `IsSepClosed Ω` cannot be found by instance search from `IsSepClosure K Ω` alone
(the base field is not determined by the goal), both are assumed as instances.
-/

@[expose] public noncomputable section

universe u v

namespace ZInQ.Contrib.TwoAdicInertia

namespace SquareRoots

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]
  {O : ValuationSubring Ω} {ϖ : K}

/-- In a linearly ordered commutative group with zero, a nontrivial power equal to `1`
forces the element to be `1`. -/
theorem eq_one_of_pow_eq_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {g : Γ} {n : ℕ}
    (hn : n ≠ 0) (hg : g ^ n = 1) : g = 1 := by
  rcases lt_trichotomy g 1 with hlt | heq | hgt
  · exact absurd hg (pow_lt_one₀ zero_le hlt hn).ne
  · exact heq
  · exact absurd hg (one_lt_pow₀ hgt hn).ne'

/-- Automorphisms preserve the maximal ideal of `O`. -/
theorem valuation_lt_one_map (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω) {w : Ω}
    (hw : O.valuation w < 1) : O.valuation (σ w) < 1 := by
  by_cases hw0 : w = 0
  · rw [hw0, map_zero, map_zero]
    exact zero_lt_one
  have hwO : w ∈ O := (O.valuation_le_one_iff w).1 hw.le
  have hσw : σ w ∈ O := h.stable σ w hwO
  rcases ((O.valuation_le_one_iff _).2 hσw).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hinv : (σ w)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, heq, inv_one])
    have h1 : σ⁻¹ ((σ w)⁻¹) ∈ O := h.stable σ⁻¹ _ hinv
    have h2 : σ⁻¹ ((σ w)⁻¹) = w⁻¹ := by
      rw [map_inv₀, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    rw [h2] at h1
    have h3 : O.valuation w⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 h1
    have h4 : O.valuation w * O.valuation w⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
    have h5 : O.valuation w * O.valuation w⁻¹ ≤ O.valuation w * 1 :=
      mul_le_mul_of_nonneg_left h3 zero_le
    rw [h4, mul_one] at h5
    exact lt_irrefl _ (lt_of_le_of_lt h5 hw)

/-- Automorphisms preserve strict inequalities between valuations. -/
theorem valuation_lt_map (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω) {y z : Ω}
    (hz : z ≠ 0) (hlt : O.valuation y < O.valuation z) :
    O.valuation (σ y) < O.valuation (σ z) := by
  have hvz : 0 < O.valuation z := (Valuation.pos_iff _).2 hz
  have hσz : σ z ≠ 0 := (map_ne_zero σ).2 hz
  have hvσz : 0 < O.valuation (σ z) := (Valuation.pos_iff _).2 hσz
  have hw : O.valuation (y / z) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ hvz).2 hlt
  have hw' := valuation_lt_one_map h σ hw
  rw [map_div₀, map_div₀] at hw'
  exact (div_lt_one₀ hvσz).1 hw'

/-- Every element has a finite `σ`-orbit. -/
theorem exists_pow_apply_eq [IsGalois K Ω] (σ : Ω ≃ₐ[K] Ω) (x : Ω) :
    ∃ r : ℕ, 0 < r ∧ (σ ^ r) x = x := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly K x ≠ 0 := minpoly.ne_zero hint
  have hfinite : Finite ((minpoly K x).rootSet Ω) := (Polynomial.rootSet_finite _ _).to_subtype
  let f : ℕ → (minpoly K x).rootSet Ω := fun i =>
    ⟨(σ ^ i) x, by
      rw [Polynomial.mem_rootSet]
      refine ⟨hp, ?_⟩
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have key : ∀ i j : ℕ, i < j → (σ ^ i) x = (σ ^ j) x → ∃ r : ℕ, 0 < r ∧ (σ ^ r) x = x := by
    intro i j hij hfij
    have h1 : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ i) x := by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
      exact hfij.symm
    exact ⟨j - i, Nat.sub_pos_of_lt hij, (σ ^ i).injective h1⟩
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hval : (σ ^ i) x = (σ ^ j) x := congrArg Subtype.val hfij
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hlt hval
  · exact key j i hgt hval.symm

/-- If `τ` strictly decreases the valuation of `y`, so does every positive power of `τ`. -/
theorem valuation_iter_lt (h : InertiaValuationData K Ω O ϖ) (τ : Ω ≃ₐ[K] Ω) {y : Ω}
    (hy : y ≠ 0) (hlt : O.valuation (τ y) < O.valuation y) (i : ℕ) :
    O.valuation ((τ ^ (i + 1)) y) < O.valuation y := by
  induction i with
  | zero => simpa using hlt
  | succ i ih =>
    have hstep : O.valuation ((τ ^ (i + 1)) (τ y)) < O.valuation ((τ ^ (i + 1)) y) :=
      valuation_lt_map h _ hy hlt
    have heq : (τ ^ (i + 1)) (τ y) = (τ ^ (i + 1 + 1)) y := by
      rw [pow_succ τ (i + 1), AlgEquiv.mul_apply]
    rw [heq] at hstep
    exact hstep.trans ih

/-- Lemma A: the valuation of `O` is invariant under `Gal(Ω/K)`. -/
theorem valuation_map_eq [IsGalois K Ω] (h : InertiaValuationData K Ω O ϖ)
    (σ : Ω ≃ₐ[K] Ω) (x : Ω) : O.valuation (σ x) = O.valuation x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have key : ∀ (τ : Ω ≃ₐ[K] Ω) (y : Ω), y ≠ 0 → ¬ O.valuation (τ y) < O.valuation y := by
    intro τ y hy hlt
    obtain ⟨r, hr, hry⟩ := exists_pow_apply_eq τ y
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    have h1 := valuation_iter_lt h τ hy hlt i
    rw [hry] at h1
    exact lt_irrefl _ h1
  rcases lt_trichotomy (O.valuation (σ x)) (O.valuation x) with hlt | heq | hgt
  · exact absurd hlt (key σ x hx)
  · exact heq
  · exfalso
    apply key σ⁻¹ (σ x) ((map_ne_zero σ).2 hx)
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact hgt

/-- Lemma B: some nontrivial power of the valuation of a nonzero element is an integral
power of the valuation of the uniformizer. -/
theorem exists_valuation_pow_eq [IsGalois K Ω] (h : InertiaValuationData K Ω O ϖ) (a : Ω)
    (ha : a ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ ∃ j : ℤ,
      O.valuation a ^ n = O.valuation (algebraMap K Ω ϖ) ^ j := by
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hsplit : ((minpoly K a).map (algebraMap K Ω)).Splits := Normal.splits inferInstance a
  have hmonic : ((minpoly K a).map (algebraMap K Ω)).Monic := (minpoly.monic hint).map _
  have hcoeff := hsplit.coeff_zero_eq_prod_roots_of_monic hmonic
  have hdeg := hsplit.natDegree_eq_card_roots
  rw [Polynomial.natDegree_map] at hcoeff hdeg
  rw [Polynomial.coeff_map] at hcoeff
  have hroots : ∀ r ∈ ((minpoly K a).map (algebraMap K Ω)).roots,
      O.valuation r = O.valuation a := by
    intro r hr
    rw [Polynomial.mem_roots_map (minpoly.ne_zero hint)] at hr
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic (x := r)
      (by rwa [Polynomial.aeval_def])
    rw [← hσ]
    exact valuation_map_eq h σ a
  have hprod : O.valuation ((minpoly K a).map (algebraMap K Ω)).roots.prod =
      O.valuation a ^ (minpoly K a).natDegree := by
    rw [map_multiset_prod, Multiset.map_congr rfl hroots, Multiset.map_const',
      Multiset.prod_replicate, ← hdeg]
  obtain ⟨j, hj⟩ := h.value _ (minpoly.coeff_zero_ne_zero hint ha)
  refine ⟨(minpoly K a).natDegree, (minpoly.natDegree_pos hint).ne', j, ?_⟩
  rw [← hprod, ← hj, hcoeff, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]

/-- The key lemma, under `IsSepClosed Ω` and `IsGalois K Ω`. -/
theorem exists_sq_eq_fixed_aux [IsSepClosed Ω] [IsGalois K Ω]
    (h : InertiaValuationData K Ω O ϖ) (a : Ω) (ha : a ≠ 0) :
    ∃ b : Ω, b ^ 2 = a ∧ ∀ σ ∈ kummerN K Ω ϖ h.two_ne_zero, σ a = a → σ b = b := by
  have h2 : (2 : Ω) ≠ 0 := h.two_ne_zero
  obtain ⟨n, hn, j, hj⟩ := exists_valuation_pow_eq h a ha
  obtain ⟨t, s, hs, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hϖ : algebraMap K Ω ϖ ≠ 0 := (map_ne_zero _).2 h.ne_zero
  have hαne : ∀ k, kummerRoot K Ω ϖ h2 k ≠ 0 := by
    intro k hk
    apply hϖ
    rw [← kummerRoot_pow ϖ h2 k, hk, zero_pow (pow_ne_zero _ two_ne_zero)]
  have hvϖ : O.valuation (algebraMap K Ω ϖ) ≠ 0 := (Valuation.ne_zero_iff _).2 hϖ
  -- `y = a ^ s / α t ^ j` is a unit of `O`.
  set y : Ω := a ^ s * (kummerRoot K Ω ϖ h2 t ^ j)⁻¹ with hy
  have hy_pow : y ^ (2 ^ t) = a ^ (2 ^ t * s) * (algebraMap K Ω ϖ ^ j)⁻¹ := by
    rw [hy, mul_pow, inv_pow, ← pow_mul, mul_comm s,
      ← zpow_natCast (kummerRoot K Ω ϖ h2 t ^ j) (2 ^ t), ← zpow_mul, mul_comm j, zpow_mul,
      zpow_natCast, kummerRoot_pow]
  have hvy : O.valuation y = 1 := by
    apply eq_one_of_pow_eq_one (pow_ne_zero t two_ne_zero)
    rw [← map_pow, hy_pow, map_mul, map_inv₀, map_zpow₀, map_pow, hj,
      mul_inv_cancel₀ (zpow_ne_zero _ hvϖ)]
  -- a square root of the unit `y`
  set b₀ : Ω := sqrtOf Ω h2 y with hb₀def
  have hb₀ : b₀ ^ 2 = y := sqrtOf_sq Ω h2 y
  have hvb₀ : O.valuation b₀ = 1 := by
    apply eq_one_of_pow_eq_one two_ne_zero
    rw [← map_pow, hb₀, hvy]
  have hfixb₀ : ∀ σ ∈ kummerN K Ω ϖ h.two_ne_zero, σ a = a → σ b₀ = b₀ := by
    intro σ hσ hσa
    have hσα := (mem_kummerN_iff ϖ h2 σ).1 hσ
    have hσy : σ y = y := by
      rw [hy, map_mul, map_inv₀, map_zpow₀, map_pow, hσa, hσα]
    have hsq : (σ b₀) ^ 2 = b₀ ^ 2 := by
      rw [← map_pow, hb₀, hσy]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · exact absurd e (h.ne_neg_of_unit σ hvb₀)
  obtain ⟨r, rfl⟩ := hs
  have hc : (b₀ * kummerRoot K Ω ϖ h2 (t + 1) ^ j) ^ 2 = a ^ (2 * r + 1) := by
    rw [mul_pow, hb₀, ← zpow_natCast (kummerRoot K Ω ϖ h2 (t + 1) ^ j) 2, ← zpow_mul,
      mul_comm j, zpow_mul, zpow_natCast, kummerRoot_succ_sq, hy, mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ (hαne t)), mul_one]
  refine ⟨b₀ * kummerRoot K Ω ϖ h2 (t + 1) ^ j * (a ^ r)⁻¹, ?_, ?_⟩
  · rw [mul_pow, hc, inv_pow, ← pow_mul, pow_succ, mul_comm r 2, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  · intro σ hσ hσa
    have hσα := (mem_kummerN_iff ϖ h2 σ).1 hσ
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, map_pow, hσa, hσα, hfixb₀ σ hσ hσa]

/-- The odd-index statement for a closed normal subgroup of finite index. -/
theorem odd_index_of_normal [IsSepClosed Ω] [IsGalois K Ω]
    (h : InertiaValuationData K Ω O ϖ) (V : Subgroup (Ω ≃ₐ[K] Ω)) [hVn : V.Normal]
    (hVc : IsClosed (V : Set (Ω ≃ₐ[K] Ω))) (hVi : V.index ≠ 0) :
    Odd (V.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)).index := by
  have hfin : (V.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)).index ≠ 0 := by
    intro h0
    have hdvd := Subgroup.relIndex_dvd_index_of_normal V (kummerN K Ω ϖ h.two_ne_zero)
    rw [Subgroup.relIndex, h0] at hdvd
    exact hVi (Nat.eq_zero_of_zero_dvd hdvd)
  rcases Nat.even_or_odd (V.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)).index with hev | hodd
  swap
  · exact hodd
  exfalso
  have hfinQ : Finite (kummerN K Ω ϖ h.two_ne_zero ⧸
      V.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)) := Nat.finite_of_card_ne_zero hfin
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card'
    (G := kummerN K Ω ϖ h.two_ne_zero ⧸ V.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)) 2
    (even_iff_two_dvd.1 hev)
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  have hτ1 : (τ : Ω ≃ₐ[K] Ω) ∉ V := by
    intro hm
    have h1 : (QuotientGroup.mk τ : kummerN K Ω ϖ h.two_ne_zero ⧸
        V.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)) = 1 :=
      (QuotientGroup.eq_one_iff τ).2 (Subgroup.mem_subgroupOf.2 hm)
    rw [h1, orderOf_one] at hq
    exact absurd hq (by decide)
  have hτ2 : (τ : Ω ≃ₐ[K] Ω) ^ 2 ∈ V := by
    have h1 : (QuotientGroup.mk (τ ^ 2) : kummerN K Ω ϖ h.two_ne_zero ⧸
        V.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)) = 1 := by
      rw [QuotientGroup.mk_pow, ← hq, pow_orderOf_eq_one]
    have h2 := Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h1)
    rwa [Subgroup.coe_pow] at h2
  have hfix : (IntermediateField.fixedField V).fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, hVc⟩
  have hnot : (τ : Ω ≃ₐ[K] Ω) ∉ (IntermediateField.fixedField V).fixingSubgroup := by
    rw [hfix]
    exact hτ1
  rw [IntermediateField.mem_fixingSubgroup_iff, not_forall] at hnot
  obtain ⟨b', hnot⟩ := hnot
  rw [Classical.not_imp] at hnot
  obtain ⟨hb'mem, hb'⟩ := hnot
  rw [IntermediateField.mem_fixedField_iff] at hb'mem
  have hττ : (τ : Ω ≃ₐ[K] Ω) ((τ : Ω ≃ₐ[K] Ω) b') = b' := by
    rw [← AlgEquiv.mul_apply, ← pow_two]
    exact hb'mem _ hτ2
  have hb0 : b' - (τ : Ω ≃ₐ[K] Ω) b' ≠ 0 := sub_ne_zero.2 (Ne.symm hb')
  have hτb : (τ : Ω ≃ₐ[K] Ω) (b' - (τ : Ω ≃ₐ[K] Ω) b') = -(b' - (τ : Ω ≃ₐ[K] Ω) b') := by
    rw [map_sub, hττ]
    ring
  have hτa : (τ : Ω ≃ₐ[K] Ω) ((b' - (τ : Ω ≃ₐ[K] Ω) b') ^ 2) =
      (b' - (τ : Ω ≃ₐ[K] Ω) b') ^ 2 := by
    rw [map_pow, hτb, neg_sq]
  obtain ⟨b₁, hb₁, hfix₁⟩ := exists_sq_eq_fixed_aux h _ (pow_ne_zero 2 hb0)
  have hτb₁ := hfix₁ τ τ.2 hτa
  have hτbb : (τ : Ω ≃ₐ[K] Ω) (b' - (τ : Ω ≃ₐ[K] Ω) b') = b' - (τ : Ω ≃ₐ[K] Ω) b' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb₁ with e | e
    · rw [← e]
      exact hτb₁
    · have h1 : (τ : Ω ≃ₐ[K] Ω) (-(b' - (τ : Ω ≃ₐ[K] Ω) b')) =
          -(b' - (τ : Ω ≃ₐ[K] Ω) b') := by
        rw [← e]
        exact hτb₁
      rw [map_neg] at h1
      exact neg_injective h1
  rw [hτb] at hτbb
  have h2b : (2 : Ω) * (b' - (τ : Ω ≃ₐ[K] Ω) b') = 0 := by
    linear_combination -hτbb
  exact hb0 ((mul_eq_zero.1 h2b).resolve_left h.two_ne_zero)

/-- The normal core of a closed subgroup of a topological group is closed. -/
theorem isClosed_normalCore {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (hU : IsClosed (U : Set G)) : IsClosed (U.normalCore : Set G) := by
  have hset : (U.normalCore : Set G) = ⋂ g : G, (fun a => g * a * g⁻¹) ⁻¹' (U : Set G) := by
    ext a
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rfl
  rw [hset]
  exact isClosed_iInter fun g => hU.preimage (by fun_prop)

end SquareRoots

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [IsSepClosed Ω] {O : ValuationSubring Ω} {ϖ : K}

/-- Every nonzero `a` has a square root fixed by every element of `kummerN` fixing `a`. -/
theorem exists_sq_eq_fixed (h : InertiaValuationData K Ω O ϖ) (a : Ω) (ha : a ≠ 0) :
    ∃ b : Ω, b ^ 2 = a ∧ ∀ σ ∈ kummerN K Ω ϖ h.two_ne_zero, σ a = a → σ b = b :=
  SquareRoots.exists_sq_eq_fixed_aux h a ha

/-- For every open subgroup `U`, the index of `U ∩ kummerN` in `kummerN` is odd. -/
theorem kummerN_odd_index (h : InertiaValuationData K Ω O ϖ) (U : Subgroup (Ω ≃ₐ[K] Ω))
    (hU : IsOpen (U : Set (Ω ≃ₐ[K] Ω))) :
    Odd (U.subgroupOf (kummerN K Ω ϖ h.two_ne_zero)).index := by
  have hUc : IsClosed (U : Set (Ω ≃ₐ[K] Ω)) := U.isClosed_of_isOpen hU
  have hfin : Finite ((Ω ≃ₐ[K] Ω) ⧸ U) := U.quotient_finite_of_isOpen hU
  have hUi : U.FiniteIndex := ⟨U.index_ne_zero_of_finite⟩
  have hVi : U.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hVc : IsClosed (U.normalCore : Set (Ω ≃ₐ[K] Ω)) := SquareRoots.isClosed_normalCore U hUc
  have hodd := SquareRoots.odd_index_of_normal h U.normalCore hVc hVi
  exact hodd.of_dvd_nat (Subgroup.index_dvd_of_le (Subgroup.subgroupOf_mono _ U.normalCore_le))

end ZInQ.Contrib.TwoAdicInertia

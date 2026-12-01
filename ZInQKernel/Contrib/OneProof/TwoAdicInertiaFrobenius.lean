module

public import ZInQKernel.Contrib.OneProof.TwoAdicInertiaKummer
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.LinearCombination

/-! # A Frobenius-type element for the 2-adic Kummer quotient of an inertia group

In the setting of `InertiaValuationData`, we show:

* the chosen roots of unity `ζ k` are fixed by `Gal(Ω/K)` (they are units of `O`, and an
  element of the inertia group cannot negate a unit);
* every `σ` acts on `α k` by a power of `ζ k`, so each stabilizer `kummerStab k` is an open
  normal subgroup, and hence `kummerN` is normal (`kummerN_normal`);
* there is `F` with `F (α 1) = -α 1`; it acts on `α k` by an odd power of `ζ k`, so its powers
  generate `Gal(Ω/K) / kummerStab k ≅ ℤ / 2 ^ k`;
* by compactness, every open subgroup containing `kummerN` contains some `kummerStab m`,
  which yields `exists_kummerFrobenius`.
-/

@[expose] public noncomputable section

universe u v

attribute [local instance] IsSepClosure.sep_closed

namespace ZInQ.Contrib.TwoAdicInertia

namespace Frobenius

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

theorem valuation_eq_one_of_pow_eq_one (O : ValuationSubring Ω) {x : Ω} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n = 1) : O.valuation x = 1 := by
  have hv : O.valuation x ^ n = 1 := by rw [← map_pow, hx, map_one]
  rcases lt_trichotomy (O.valuation x) 1 with hlt | heq | hgt
  · exact absurd hv (pow_lt_one₀ zero_le hlt hn).ne
  · exact heq
  · exact absurd hv (one_lt_pow₀ hgt hn).ne'

theorem neg_one_ne_one {h2 : (2 : Ω) ≠ 0} : (-1 : Ω) ≠ 1 := fun he =>
  h2 (by linear_combination -he)

variable [IsSepClosure K Ω] {O : ValuationSubring Ω} {ϖ : K}

theorem zeta_fixed (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω) :
    ∀ k : ℕ, σ (kummerZeta Ω h.two_ne_zero k) = kummerZeta Ω h.two_ne_zero k
  | 0 => by rw [kummerZeta_zero, map_one]
  | 1 => by rw [kummerZeta_one, map_neg, map_one]
  | k + 2 => by
    have ih := zeta_fixed h σ (k + 1)
    have hsq : (σ (kummerZeta Ω h.two_ne_zero (k + 2))) ^ 2 =
        (kummerZeta Ω h.two_ne_zero (k + 2)) ^ 2 := by
      rw [← map_pow, kummerZeta_succ_succ_sq, ih]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
    · exact he
    · exact absurd he (h.ne_neg_of_unit σ (valuation_eq_one_of_pow_eq_one O
        (by positivity) (kummerZeta_pow h.two_ne_zero (k + 2))))

omit [IsSepClosure K Ω] in
theorem orderOf_zeta [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    orderOf (kummerZeta Ω h2 k) = 2 ^ k := by
  cases k with
  | zero => rw [kummerZeta_zero, orderOf_one, pow_zero]
  | succ k =>
    exact orderOf_eq_prime_pow
      (by rw [kummerZeta_succ_pow]; exact neg_one_ne_one (h2 := h2))
      (kummerZeta_pow h2 (k + 1))

omit [IsSepClosure K Ω] in
theorem isPrimitiveRoot_zeta [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    IsPrimitiveRoot (kummerZeta Ω h2 k) (2 ^ k) := by
  rw [← orderOf_zeta h2 k]
  exact IsPrimitiveRoot.orderOf _

omit [IsSepClosure K Ω] in
theorem root_ne_zero [IsSepClosed Ω] (hϖ : ϖ ≠ 0) (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerRoot K Ω ϖ h2 k ≠ 0 := by
  intro h0
  have hp := kummerRoot_pow ϖ h2 k
  rw [h0, zero_pow (by positivity)] at hp
  exact (map_ne_zero (algebraMap K Ω)).2 hϖ hp.symm

omit [IsSepClosure K Ω] in
theorem root_succ_pow [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) :
    ∀ m : ℕ, kummerRoot K Ω ϖ h2 (m + 1) ^ (2 ^ m) = kummerRoot K Ω ϖ h2 1
  | 0 => by rw [pow_zero, pow_one]
  | m + 1 => by
    rw [pow_succ' (2 : ℕ) m, pow_mul, kummerRoot_succ_sq, root_succ_pow h2 m]

omit [IsSepClosure K Ω] in
theorem root_one_sq [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) :
    kummerRoot K Ω ϖ h2 1 ^ 2 = algebraMap K Ω ϖ :=
  kummerRoot_succ_sq ϖ h2 0

omit [IsSepClosure K Ω] in
theorem exists_zeta_pow [IsSepClosed Ω] (hϖ : ϖ ≠ 0) (h2 : (2 : Ω) ≠ 0) (σ : Ω ≃ₐ[K] Ω)
    (k : ℕ) : ∃ i : ℕ, σ (kummerRoot K Ω ϖ h2 k) =
      kummerZeta Ω h2 k ^ i * kummerRoot K Ω ϖ h2 k := by
  have ha := root_ne_zero hϖ h2 k
  have hpow : (σ (kummerRoot K Ω ϖ h2 k) / kummerRoot K Ω ϖ h2 k) ^ (2 ^ k) = 1 := by
    rw [div_pow, ← map_pow, kummerRoot_pow, AlgEquiv.commutes,
      div_self ((map_ne_zero _).2 hϖ)]
  have hnz : NeZero (2 ^ k) := ⟨by positivity⟩
  obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_zeta h2 k).eq_pow_of_pow_eq_one hpow
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ ha]⟩

theorem pow_apply_root (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω) (k i : ℕ)
    (hσ : σ (kummerRoot K Ω ϖ h.two_ne_zero k) =
      kummerZeta Ω h.two_ne_zero k ^ i * kummerRoot K Ω ϖ h.two_ne_zero k) :
    ∀ j : ℕ, (σ ^ j) (kummerRoot K Ω ϖ h.two_ne_zero k) =
      kummerZeta Ω h.two_ne_zero k ^ (i * j) * kummerRoot K Ω ϖ h.two_ne_zero k
  | 0 => by rw [pow_zero, AlgEquiv.one_apply, mul_zero, pow_zero, one_mul]
  | j + 1 => by
    rw [pow_succ' σ j, AlgEquiv.mul_apply, pow_apply_root h σ k i hσ j, map_mul, map_pow,
      zeta_fixed h σ, hσ, mul_add, mul_one, pow_add]
    ring

omit [IsSepClosure K Ω] in
theorem stab_succ_le [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerStab K Ω ϖ h2 (k + 1) ≤ kummerStab K Ω ϖ h2 k := by
  intro σ hσ
  rw [mem_kummerStab_iff] at hσ ⊢
  rw [← kummerRoot_succ_sq, map_pow, hσ]

omit [IsSepClosure K Ω] in
theorem stab_antitone [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) :
    Antitone (kummerStab K Ω ϖ h2) :=
  antitone_nat_of_succ_le (stab_succ_le h2)

theorem stab_normal (h : InertiaValuationData K Ω O ϖ) (k : ℕ) :
    (kummerStab K Ω ϖ h.two_ne_zero k).Normal := by
  constructor
  intro τ hτ σ
  rw [mem_kummerStab_iff] at hτ ⊢
  obtain ⟨i, hi⟩ := exists_zeta_pow h.ne_zero h.two_ne_zero σ⁻¹ k
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hi, map_mul, map_pow, zeta_fixed h τ, hτ, ← hi,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem stab_isOpen (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    IsOpen (kummerStab K Ω ϖ h2 k : Set (Ω ≃ₐ[K] Ω)) :=
  @stabilizer_isOpen_of_isIntegral K Ω _ _ _
    ⟨Algebra.IsSeparable.isIntegral K⟩ _

theorem stab_isClosed (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    IsClosed (kummerStab K Ω ϖ h2 k : Set (Ω ≃ₐ[K] Ω)) :=
  Subgroup.isClosed_of_isOpen _ (stab_isOpen h2 k)

/-- Every open subgroup containing `kummerN` contains some `kummerStab m` (compactness). -/
theorem exists_stab_le (h2 : (2 : Ω) ≠ 0) (W : Subgroup (Ω ≃ₐ[K] Ω))
    (hW : IsOpen (W : Set (Ω ≃ₐ[K] Ω))) (hNW : kummerN K Ω ϖ h2 ≤ W) :
    ∃ m : ℕ, kummerStab K Ω ϖ h2 m ≤ W := by
  have hst : Disjoint (Set.univ : Set (Ω ≃ₐ[K] Ω)) (⋂ m : ℕ,
      (kummerStab K Ω ϖ h2 m : Set (Ω ≃ₐ[K] Ω)) ∩ (W : Set (Ω ≃ₐ[K] Ω))ᶜ) := by
    refine Set.disjoint_left.2 fun σ _ hσ => ?_
    rw [Set.mem_iInter] at hσ
    exact (hσ 0).2 (hNW ((mem_kummerN_iff ϖ h2 σ).2 fun k => (hσ k).1))
  have hdt : Directed (· ⊇ ·) (fun m : ℕ =>
      (kummerStab K Ω ϖ h2 m : Set (Ω ≃ₐ[K] Ω)) ∩ (W : Set (Ω ≃ₐ[K] Ω))ᶜ) := by
    intro a b
    exact ⟨max a b, fun x hx => ⟨stab_antitone h2 (le_max_left a b) hx.1, hx.2⟩,
      fun x hx => ⟨stab_antitone h2 (le_max_right a b) hx.1, hx.2⟩⟩
  obtain ⟨m, hm⟩ := isCompact_univ.elim_directed_family_closed
    (fun m => (kummerStab K Ω ϖ h2 m : Set (Ω ≃ₐ[K] Ω)) ∩ (W : Set (Ω ≃ₐ[K] Ω))ᶜ)
    (fun m => (stab_isClosed h2 m).inter hW.isClosed_compl) hst hdt
  refine ⟨m, fun σ hσ => ?_⟩
  by_contra hσW
  exact Set.disjoint_left.1 hm (Set.mem_univ σ) ⟨hσ, hσW⟩

/-- Some element of `Gal(Ω/K)` negates `α 1`. -/
theorem exists_neg_root (h : InertiaValuationData K Ω O ϖ) :
    ∃ F : Ω ≃ₐ[K] Ω, F (kummerRoot K Ω ϖ h.two_ne_zero 1) =
      -kummerRoot K Ω ϖ h.two_ne_zero 1 := by
  by_contra hcon
  push Not at hcon
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, σ (kummerRoot K Ω ϖ h.two_ne_zero 1) =
      kummerRoot K Ω ϖ h.two_ne_zero 1 := fun σ => by
    have hsq : (σ (kummerRoot K Ω ϖ h.two_ne_zero 1)) ^ 2 =
        (kummerRoot K Ω ϖ h.two_ne_zero 1) ^ 2 := by
      rw [← map_pow, root_one_sq, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
    · exact he
    · exact absurd he (hcon σ)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  have hc2 : c ^ 2 = ϖ := by
    apply (algebraMap K Ω).injective
    rw [map_pow, hc, root_one_sq]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by rw [← hc2]; ring)
  obtain ⟨j, hj⟩ := h.value c hc0
  have hw0 : 0 < O.valuation (algebraMap K Ω ϖ) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h.ne_zero))
  have heq : O.valuation (algebraMap K Ω ϖ) ^ (1 : ℤ) =
      O.valuation (algebraMap K Ω ϖ) ^ (j * 2) := by
    rw [zpow_one, zpow_mul, ← hj, zpow_ofNat, ← map_pow, ← map_pow, hc2]
  have h12 := (zpow_right_strictAnti₀ hw0 h.lt_one).injective heq
  omega

theorem frob_odd (h : InertiaValuationData K Ω O ϖ) (F : Ω ≃ₐ[K] Ω)
    (hF : F (kummerRoot K Ω ϖ h.two_ne_zero 1) = -kummerRoot K Ω ϖ h.two_ne_zero 1)
    (m i : ℕ) (hi : F (kummerRoot K Ω ϖ h.two_ne_zero (m + 1)) =
      kummerZeta Ω h.two_ne_zero (m + 1) ^ i * kummerRoot K Ω ϖ h.two_ne_zero (m + 1)) :
    Odd i := by
  have hp : F (kummerRoot K Ω ϖ h.two_ne_zero (m + 1) ^ (2 ^ m)) =
      (kummerZeta Ω h.two_ne_zero (m + 1) ^ i *
        kummerRoot K Ω ϖ h.two_ne_zero (m + 1)) ^ (2 ^ m) := by
    rw [map_pow, hi]
  rw [root_succ_pow, mul_pow, ← pow_mul, mul_comm i (2 ^ m), pow_mul,
    kummerZeta_succ_pow, root_succ_pow, hF] at hp
  rcases Nat.even_or_odd i with he | ho
  · exfalso
    rw [he.neg_one_pow, one_mul] at hp
    have h2a : (2 : Ω) * kummerRoot K Ω ϖ h.two_ne_zero 1 = 0 := by
      linear_combination -hp
    rcases mul_eq_zero.1 h2a with h0 | h0
    · exact h.two_ne_zero h0
    · exact root_ne_zero h.ne_zero h.two_ne_zero 1 h0
  · exact ho

theorem frob_pow_mem_iff (h : InertiaValuationData K Ω O ϖ) (F : Ω ≃ₐ[K] Ω)
    (hF : F (kummerRoot K Ω ϖ h.two_ne_zero 1) = -kummerRoot K Ω ϖ h.two_ne_zero 1)
    (m j : ℕ) : F ^ j ∈ kummerStab K Ω ϖ h.two_ne_zero (m + 1) ↔ 2 ^ (m + 1) ∣ j := by
  obtain ⟨i, hi⟩ := exists_zeta_pow h.ne_zero h.two_ne_zero F (m + 1)
  have hodd := frob_odd h F hF m i hi
  have hcop : Nat.Coprime (2 ^ (m + 1)) i :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)
  rw [mem_kummerStab_iff, pow_apply_root h F (m + 1) i hi j,
    mul_eq_right₀ (root_ne_zero h.ne_zero h.two_ne_zero (m + 1)),
    ← orderOf_dvd_iff_pow_eq_one, orderOf_zeta]
  exact hcop.dvd_mul_left

theorem frob_exists_pow (h : InertiaValuationData K Ω O ϖ) (F : Ω ≃ₐ[K] Ω)
    (hF : F (kummerRoot K Ω ϖ h.two_ne_zero 1) = -kummerRoot K Ω ϖ h.two_ne_zero 1)
    (m : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    ∃ j : ℕ, (F ^ j)⁻¹ * σ ∈ kummerStab K Ω ϖ h.two_ne_zero (m + 1) := by
  obtain ⟨i, hi⟩ := exists_zeta_pow h.ne_zero h.two_ne_zero F (m + 1)
  obtain ⟨s, hs⟩ := exists_zeta_pow h.ne_zero h.two_ne_zero σ (m + 1)
  have hodd := frob_odd h F hF m i hi
  have hcop : Nat.Coprime i (2 ^ (m + 1)) :=
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)).symm
  obtain ⟨t, -, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime s hcop (by positivity)
  refine ⟨t, ?_⟩
  have hz : kummerZeta Ω h.two_ne_zero (m + 1) ^ (i * t) =
      kummerZeta Ω h.two_ne_zero (m + 1) ^ s := by
    calc kummerZeta Ω h.two_ne_zero (m + 1) ^ (i * t)
        = kummerZeta Ω h.two_ne_zero (m + 1) ^
            (i * t % orderOf (kummerZeta Ω h.two_ne_zero (m + 1))) :=
          (pow_mod_orderOf _ _).symm
      _ = kummerZeta Ω h.two_ne_zero (m + 1) ^
            (s % orderOf (kummerZeta Ω h.two_ne_zero (m + 1))) := by
          rw [orderOf_zeta, hmod]
      _ = kummerZeta Ω h.two_ne_zero (m + 1) ^ s := pow_mod_orderOf _ _
  rw [mem_kummerStab_iff, AlgEquiv.mul_apply, hs, ← hz, ← pow_apply_root h F (m + 1) i hi,
    ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

end Frobenius

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {O : ValuationSubring Ω} {ϖ : K}

theorem kummerN_normal (h : InertiaValuationData K Ω O ϖ) :
    (kummerN K Ω ϖ h.two_ne_zero).Normal := by
  constructor
  intro n hn g
  rw [mem_kummerN_iff] at hn ⊢
  intro k
  exact (Frobenius.stab_normal h k).conj_mem n (hn k) g

theorem exists_kummerFrobenius (h : InertiaValuationData K Ω O ϖ) :
    ∃ F : Ω ≃ₐ[K] Ω, ∀ U : Subgroup (Ω ≃ₐ[K] Ω), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) → ∀ k : ℕ,
      ∃ V : Subgroup (Ω ≃ₐ[K] Ω), V.Normal ∧ IsOpen (V : Set (Ω ≃ₐ[K] Ω)) ∧ V ≤ U ∧
        (∃ M : ℕ, F ^ (2 ^ M) ∈ kummerN K Ω ϖ h.two_ne_zero ⊔ V) ∧
        (∀ j : ℕ, F ^ j ∈ kummerN K Ω ϖ h.two_ne_zero ⊔ V → 2 ^ k ∣ j) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ j : ℕ, (F ^ j)⁻¹ * σ ∈ kummerN K Ω ϖ h.two_ne_zero ⊔ V := by
  obtain ⟨F, hF⟩ := Frobenius.exists_neg_root h
  refine ⟨F, fun U hU k => ?_⟩
  obtain ⟨V₀, hV₀⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨Subgroup.isClosed_of_isOpen U hU, hU⟩ U.one_mem
  have hV₀n : V₀.toSubgroup.Normal := V₀.isNormal'
  have hSn : (kummerStab K Ω ϖ h.two_ne_zero k).Normal := Frobenius.stab_normal h k
  have hVopen : IsOpen ((V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k :
      Subgroup (Ω ≃ₐ[K] Ω)) : Set (Ω ≃ₐ[K] Ω)) := by
    rw [Subgroup.coe_inf]
    exact V₀.isOpen'.inter (Frobenius.stab_isOpen h.two_ne_zero k)
  have hW : IsOpen ((kummerN K Ω ϖ h.two_ne_zero ⊔
      (V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k) : Subgroup (Ω ≃ₐ[K] Ω)) :
        Set (Ω ≃ₐ[K] Ω)) :=
    Subgroup.isOpen_mono le_sup_right hVopen
  obtain ⟨K₀, hK₀⟩ := Frobenius.exists_stab_le h.two_ne_zero _ hW le_sup_left
  have hK₁ := (Frobenius.stab_antitone h.two_ne_zero (Nat.le_succ K₀)).trans hK₀
  have hNV : kummerN K Ω ϖ h.two_ne_zero ⊔
      (V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k) ≤
        kummerStab K Ω ϖ h.two_ne_zero k :=
    sup_le (fun x hx => (mem_kummerN_iff ϖ h.two_ne_zero x).1 hx k) inf_le_right
  refine ⟨V₀.toSubgroup ⊓ kummerStab K Ω ϖ h.two_ne_zero k, Subgroup.normal_inf_normal _ _,
    hVopen, fun x hx => hV₀ hx.1,
    ⟨K₀ + 1, hK₁ ((Frobenius.frob_pow_mem_iff h F hF K₀ _).2 dvd_rfl)⟩,
    fun j hj => ?_, fun σ => ?_⟩
  · have hj' := hNV hj
    cases k with
    | zero => rw [pow_zero]; exact one_dvd j
    | succ k => exact (Frobenius.frob_pow_mem_iff h F hF k j).1 hj'
  · obtain ⟨j, hj⟩ := Frobenius.frob_exists_pow h F hF K₀ σ
    exact ⟨j, hK₁ hj⟩

end ZInQ.Contrib.TwoAdicInertia

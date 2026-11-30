import ZInQKernel.Contrib.OneProof.RC.Even.AppEResModule

/-!
# E7, NSW (8.3.11)(i), proved: `H⁰(H_n, 𝒪_S^×) ≃ O_{K_n,S_n}^×`

`S_n` (`SnE7`) is the set of maximal ideals of `𝓞 K_n` above the primes of `S`, and `s_n = #S_n`
(`sE7`). For `y ∈ K_n`:

* `y ∈ 𝒪_S` (integral over `ℤ[1/N_S]`) implies `v(y) ≤ 1` for every `v ∉ S_n`
  (`valuation_le_one_of_mem_OS`): some `N_S^k y` is integral over `ℤ`
  (`IsIntegral.exists_multiple_integral_of_isLocalization`), and `v(N_S) = 1` off `S_n`;
* conversely, if `v(y) ≤ 1` for every `v ∉ S_n`, then `N_S^k y ∈ 𝓞 K_n` for `k` large, so
  `y = N_S^k y · N_S^{-k}` is integral over `ℤ[1/N_S]` (`mem_OS_of_valuation_le_one`).

The invariants of `H_n = Gal(K_S/K_n)` in `K_S` are `K_n` (`InfiniteGalois.fixedField_fixingSubgroup`),
so `H⁰(H_n, 𝒪_S^×)` is the group of units of `𝒪_S ∩ K_n`, which is Mathlib's `S_n.unit K_n`
(`H0Equiv`). This is NSW (8.3.11)(i), `H⁰(G_S, O_S^×) = O_{k,S}^×`, at `k = K_n`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain

attribute [local instance] numberField_KE7 algZS msAction msTop

section Sn

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- **`S_n`**: the maximal ideals of `𝓞 K_n` above the primes of `S`. -/
def SnE7 : Set (HeightOneSpectrum (𝓞 (KE7 h2 n))) :=
  {v | ∃ p ∈ S, p.Prime ∧ (p : 𝓞 (KE7 h2 n)) ∈ v.asIdeal}

/-- **`s_n = #S_n`**, the number of primes of `K_n` above `S`. -/
def sE7 : ℕ := Nat.card (SnE7 h2 n)

theorem SnE7_finite : (SnE7 h2 n).Finite := by
  have hsub : SnE7 h2 n ⊆ ⋃ p ∈ S.filter Nat.Prime,
      {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) | v.asIdeal ∣ Ideal.span {(p : 𝓞 (KE7 h2 n))}} := by
    rintro v ⟨p, hp, hpp, hv⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpp⟩, Ideal.dvd_span_singleton.2 hv⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun p hp =>
    Ideal.finite_factors ?_) hsub
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.2 (Finset.mem_filter.1 hp).2.ne_zero

theorem NS_mem_iff (v : HeightOneSpectrum (𝓞 (KE7 h2 n))) :
    ((NS S : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal ↔ v ∈ SnE7 h2 n := by
  have := v.isPrime
  rw [NS, Nat.cast_prod, Ideal.IsPrime.prod_mem_iff]
  constructor
  · rintro ⟨p, hp, hv⟩
    exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2, hv⟩
  · rintro ⟨p, hp, hpp, hv⟩
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpp⟩, hv⟩

theorem coe_NS_O : (algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n) ((NS S : ℕ) : 𝓞 (KE7 h2 n))) =
    ((NS S : ℕ) : KE7 h2 n) := map_natCast _ _

theorem valuation_NS_le_one (v : HeightOneSpectrum (𝓞 (KE7 h2 n))) :
    v.valuation (KE7 h2 n) ((NS S : ℕ) : KE7 h2 n) ≤ 1 := by
  rw [← coe_NS_O]
  exact HeightOneSpectrum.valuation_le_one v _

theorem valuation_NS_lt_one {v : HeightOneSpectrum (𝓞 (KE7 h2 n))} (hv : v ∈ SnE7 h2 n) :
    v.valuation (KE7 h2 n) ((NS S : ℕ) : KE7 h2 n) < 1 := by
  rw [← coe_NS_O]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem v _).2 ((NS_mem_iff h2 n v).2 hv)

theorem valuation_NS_eq_one {v : HeightOneSpectrum (𝓞 (KE7 h2 n))} (hv : v ∉ SnE7 h2 n) :
    v.valuation (KE7 h2 n) ((NS S : ℕ) : KE7 h2 n) = 1 := by
  rw [← coe_NS_O, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff, NS_mem_iff]
  exact hv

theorem valuation_NS_ne_zero (v : HeightOneSpectrum (𝓞 (KE7 h2 n))) :
    v.valuation (KE7 h2 n) ((NS S : ℕ) : KE7 h2 n) ≠ 0 := by
  rw [Ne, map_eq_zero]
  exact Nat.cast_ne_zero.2 (NS_pos S).ne'

end Sn

/-- In `ℤᵐ⁰`, if `0 < a < 1`, some `a^k b` is `≤ 1`. -/
theorem exists_pow_mul_le_one {a b : WithZero (Multiplicative ℤ)} (ha0 : a ≠ 0) (ha : a < 1) :
    ∃ k : ℕ, a ^ k * b ≤ 1 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨0, by rw [mul_zero]; exact zero_le⟩
  obtain ⟨α, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha0
  obtain ⟨β, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb0
  have hα : Multiplicative.toAdd α < 0 := by
    have : α < 1 := by exact_mod_cast ha
    exact this
  refine ⟨(Multiplicative.toAdd β).toNat, ?_⟩
  rw [← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_le_coe]
  change Multiplicative.toAdd (α ^ (Multiplicative.toAdd β).toNat * β) ≤ 0
  rw [toAdd_mul, toAdd_pow, nsmul_eq_mul]
  have h1 : ((Multiplicative.toAdd β).toNat : ℤ) * Multiplicative.toAdd α ≤
      -((Multiplicative.toAdd β).toNat : ℤ) := by nlinarith
  omega

section Integrality

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- **`𝒪_S ∩ K_n ⊆ S_n`-integers.** -/
theorem valuation_le_one_of_mem_OS {y : KE7 h2 n} (hy : (y : KS S) ∈ OS S)
    (v : HeightOneSpectrum (𝓞 (KE7 h2 n))) (hv : v ∉ SnE7 h2 n) :
    v.valuation (KE7 h2 n) y ≤ 1 := by
  have := isScalarTower_ZS S
  obtain ⟨⟨m, hm⟩, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (NS S : ℤ)) (y : KS S) hy
  obtain ⟨k, rfl⟩ := hm
  have hcoe : ((((NS S : ℕ) : KE7 h2 n) ^ k * y : KE7 h2 n) : KS S) =
      (⟨(NS S : ℤ) ^ k, k, rfl⟩ : Submonoid.powers (NS S : ℤ)) • (y : KS S) := by
    rw [Submonoid.smul_def, zsmul_eq_mul]
    push_cast
    rfl
  have hint' : IsIntegral ℤ (((NS S : ℕ) : KE7 h2 n) ^ k * y) := by
    rw [← isIntegral_algHom_iff ((KE7 h2 n).val.restrictScalars ℤ) (KE7 h2 n).val.injective]
    change IsIntegral ℤ ((((NS S : ℕ) : KE7 h2 n) ^ k * y : KE7 h2 n) : KS S)
    rw [hcoe]
    exact hint
  have hle := HeightOneSpectrum.valuation_le_one (K := KE7 h2 n) v ⟨_, hint'⟩
  change v.valuation (KE7 h2 n) (((NS S : ℕ) : KE7 h2 n) ^ k * y) ≤ 1 at hle
  rwa [map_mul, map_pow, valuation_NS_eq_one h2 n hv, one_pow, one_mul] at hle

/-- **Clearing denominators**: an `S_n`-integer `y` of `K_n` has `N_S^k y ∈ 𝓞 K_n` for some
`k`. -/
theorem exists_NS_pow_mul_mem {y : KE7 h2 n}
    (hy : ∀ v ∉ SnE7 h2 n, v.valuation (KE7 h2 n) y ≤ 1) :
    ∃ k : ℕ, ∃ r : 𝓞 (KE7 h2 n),
      algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n) r = ((NS S : ℕ) : KE7 h2 n) ^ k * y := by
  classical
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, 0, by rw [map_zero, mul_zero]⟩
  have hfin := SnE7_finite h2 n
  have hk : ∀ v : HeightOneSpectrum (𝓞 (KE7 h2 n)), ∃ k : ℕ, v ∈ SnE7 h2 n →
      v.valuation (KE7 h2 n) ((NS S : ℕ) : KE7 h2 n) ^ k * v.valuation (KE7 h2 n) y ≤ 1 := by
    intro v
    by_cases hv : v ∈ SnE7 h2 n
    · obtain ⟨k, hk⟩ := exists_pow_mul_le_one (b := v.valuation (KE7 h2 n) y)
        (valuation_NS_ne_zero h2 n v) (valuation_NS_lt_one h2 n hv)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose kv hkv using hk
  set k := ∑ v ∈ hfin.toFinset, kv v with hkdef
  have hall : ∀ v : HeightOneSpectrum (𝓞 (KE7 h2 n)),
      v.valuation (KE7 h2 n) (((NS S : ℕ) : KE7 h2 n) ^ k * y) ≤ 1 := by
    intro v
    rw [map_mul, map_pow]
    by_cases hv : v ∈ SnE7 h2 n
    · have hle : kv v ≤ k := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (hfin.mem_toFinset.2 hv)
      calc v.valuation (KE7 h2 n) ((NS S : ℕ) : KE7 h2 n) ^ k * v.valuation (KE7 h2 n) y
          ≤ v.valuation (KE7 h2 n) ((NS S : ℕ) : KE7 h2 n) ^ kv v *
              v.valuation (KE7 h2 n) y :=
            mul_le_mul_left (pow_le_pow_right_of_le_one' (valuation_NS_le_one h2 n v) hle) _
        _ ≤ 1 := hkv v hv
    · rw [valuation_NS_eq_one h2 n hv, one_pow, one_mul]
      exact hy v hv
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (KE7 h2 n) _ hall
  exact ⟨k, r, hr⟩

/-- **`S_n`-integers of `K_n` lie in `𝒪_S`.** -/
theorem mem_OS_of_valuation_le_one {y : KE7 h2 n}
    (hy : ∀ v ∉ SnE7 h2 n, v.valuation (KE7 h2 n) y ≤ 1) : (y : KS S) ∈ OS S := by
  have := isScalarTower_ZS S
  obtain ⟨k, r, hr⟩ := exists_NS_pow_mul_mem h2 n hy
  -- `N^k y` is integral over `ℤ`, hence over `ℤ[1/N]`
  have hint : IsIntegral ℤ ((((NS S : ℕ) : KE7 h2 n) ^ k * y : KE7 h2 n) : KS S) := by
    rw [← hr]
    exact (RingOfIntegers.isIntegral_coe r).map ((KE7 h2 n).val.restrictScalars ℤ)
  have hintZ : IsIntegral (ZS S) ((((NS S : ℕ) : KE7 h2 n) ^ k * y : KE7 h2 n) : KS S) :=
    hint.tower_top
  set u := IsLocalization.Away.invSelf (S := ZS S) (NS S : ℤ) with hu
  have hinv : IsIntegral (ZS S) (algebraMap (ZS S) (KS S) (u ^ k)) := isIntegral_algebraMap
  have hprod := hintZ.mul hinv
  have heq : ((((NS S : ℕ) : KE7 h2 n) ^ k * y : KE7 h2 n) : KS S) *
      algebraMap (ZS S) (KS S) (u ^ k) = (y : KS S) := by
    have hNu : ((NS S : ℕ) : KS S) * algebraMap (ZS S) (KS S) u = 1 := by
      have h1 := IsLocalization.Away.mul_invSelf (S := ZS S) (NS S : ℤ)
      have h2' := congrArg (algebraMap (ZS S) (KS S)) h1
      rw [map_mul, map_one, ← IsScalarTower.algebraMap_apply, map_natCast] at h2'
      exact h2'
    rw [map_pow]
    push_cast
    calc ((NS S : ℕ) : KS S) ^ k * (y : KS S) * algebraMap (ZS S) (KS S) u ^ k
        = (((NS S : ℕ) : KS S) * algebraMap (ZS S) (KS S) u) ^ k * (y : KS S) := by ring
      _ = (y : KS S) := by rw [hNu, one_pow, one_mul]
  rw [heq] at hprod
  exact hprod

end Integrality

section H0

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- The invariants of `H_n` in `K_S` are `K_n`. -/
theorem mem_KE7_iff_fixed (x : KS S) : x ∈ KE7 h2 n ↔ ∀ g ∈ HE7 h2 n, g x = x := by
  conv_lhs => rw [← InfiniteGalois.fixedField_fixingSubgroup (KE7 h2 n)]
  rw [mem_fixedField_iff]
  rfl

theorem mem_H0_iff (m : MS S) :
    m ∈ TauCeti.ContCohomology.H0 (HE7 h2 n) (MS S) ↔
      (((m.toMul : (OS S)ˣ) : OS S) : KS S) ∈ KE7 h2 n := by
  rw [mem_KE7_iff_fixed]
  change (∀ g : HE7 h2 n, g • m = m) ↔ _
  constructor
  · intro h g hg
    have := congrArg (fun z : MS S => (((z.toMul : (OS S)ˣ) : OS S) : KS S)) (h ⟨g, hg⟩)
    exact this
  · intro h g
    apply Additive.toMul.injective
    apply Units.ext
    apply Subtype.ext
    exact h g g.2

/-- The `S_n`-unit attached to an invariant unit of `𝒪_S`. -/
def h0ToUnit (m : TauCeti.ContCohomology.H0 (HE7 h2 n) (MS S)) :
    (SnE7 h2 n).unit (KE7 h2 n) :=
  ⟨Units.mk0 ⟨_, (mem_H0_iff h2 n m.1).1 m.2⟩ (by
      intro h0
      have h1 := congrArg Subtype.val h0
      have hne := (m.1.toMul : (OS S)ˣ).ne_zero
      exact hne (Subtype.ext h1)),
    fun v hv => by
      have hinvK : ((((m.1.toMul)⁻¹ : (OS S)ˣ) : OS S) : KS S) ∈ KE7 h2 n :=
        (mem_H0_iff h2 n (-m.1)).1 (neg_mem m.2)
      have h1 := valuation_le_one_of_mem_OS h2 n (y := ⟨_, (mem_H0_iff h2 n m.1).1 m.2⟩)
        (m.1.toMul : OS S).2 v hv
      have h2' := valuation_le_one_of_mem_OS h2 n (y := ⟨_, hinvK⟩)
        (((m.1.toMul)⁻¹ : (OS S)ˣ) : OS S).2 v hv
      have hmul : (⟨_, (mem_H0_iff h2 n m.1).1 m.2⟩ : KE7 h2 n) * ⟨_, hinvK⟩ = 1 := by
        apply Subtype.ext
        change (((m.1.toMul : (OS S)ˣ) : OS S) : KS S) *
          ((((m.1.toMul)⁻¹ : (OS S)ˣ) : OS S) : KS S) = 1
        rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          OneMemClass.coe_one]
      have hv1 := congrArg (v.valuation (KE7 h2 n)) hmul
      rw [map_mul, map_one] at hv1
      exact eq_one_of_one_le_mul_left h1 h2' hv1.ge⟩

/-- The invariant unit of `𝒪_S` attached to an `S_n`-unit. -/
def unitToH0 (y : (SnE7 h2 n).unit (KE7 h2 n)) : TauCeti.ContCohomology.H0 (HE7 h2 n) (MS S) :=
  ⟨Additive.ofMul ⟨⟨((y : (KE7 h2 n)ˣ) : KE7 h2 n), mem_OS_of_valuation_le_one h2 n fun v hv =>
      (y.2 v hv).le⟩,
    ⟨(((y⁻¹ : (SnE7 h2 n).unit (KE7 h2 n)) : (KE7 h2 n)ˣ) : KE7 h2 n),
      mem_OS_of_valuation_le_one h2 n fun v hv => ((y⁻¹).2 v hv).le⟩,
    Subtype.ext (by
      change ((((y : (KE7 h2 n)ˣ) * ((y⁻¹ : (SnE7 h2 n).unit (KE7 h2 n)) : (KE7 h2 n)ˣ) :
        (KE7 h2 n)ˣ) : KE7 h2 n) : KS S) = 1
      rw [← Subgroup.coe_mul, mul_inv_cancel]
      rfl),
    Subtype.ext (by
      change (((((y⁻¹ : (SnE7 h2 n).unit (KE7 h2 n)) : (KE7 h2 n)ˣ) * (y : (KE7 h2 n)ˣ) :
        (KE7 h2 n)ˣ) : KE7 h2 n) : KS S) = 1
      rw [← Subgroup.coe_mul, inv_mul_cancel]
      rfl)⟩,
    (mem_H0_iff h2 n _).2 (((y : (KE7 h2 n)ˣ) : KE7 h2 n)).2⟩

/-- **NSW (8.3.11)(i), proved**: `H⁰(H_n, 𝒪_S^×) ≃ O_{K_n,S_n}^×`. -/
def H0Equiv : TauCeti.ContCohomology.H0 (HE7 h2 n) (MS S) ≃+
    Additive ((SnE7 h2 n).unit (KE7 h2 n)) where
  toFun m := Additive.ofMul (h0ToUnit h2 n m)
  invFun y := unitToH0 h2 n y.toMul
  left_inv m := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rfl
  map_add' m m' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rfl

end H0

end ZInQ.Manuscript.RC.Even.E7

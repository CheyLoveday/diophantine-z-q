import Mathlib

/-!
# Inertia in cyclotomic fields at a prime exactly dividing the level

For `q ∥ N`, the inertia group at a prime above `q` in `Gal(ℚ(ζ_N)/ℚ) ≅ (ℤ/N)ˣ` is the
whole kernel of `(ℤ/N)ˣ → (ℤ/(N/q))ˣ`. The proof is by counting: the inertia group has
order `q - 1` (ramification index), it maps injectively into the kernel (roots of unity of
order prime to `q` stay distinct modulo a prime above `q`), and the kernel has order `q - 1`.
-/

open NumberField

namespace ZInQ.Contrib.OneProof.Ms7E16

/-- A root of unity of order prime to `q` which is congruent to `1` modulo a prime ideal
containing `q` is equal to `1`. -/
theorem eq_one_of_sub_one_mem {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime]
    {q m : ℕ} (hqP : (q : R) ∈ P) (hcop : Nat.Coprime m q) {η : R} (hη : η ^ m = 1)
    (h1 : η - 1 ∈ P) : η = 1 := by
  by_contra hne
  have hdm : orderOf η ∣ m := orderOf_dvd_of_pow_eq_one hη
  have hcop' : Nat.Coprime (orderOf η) q := Nat.Coprime.coprime_dvd_left hdm hcop
  have hmk : Ideal.Quotient.mk P η = 1 := by
    rw [← map_one (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq.mpr h1
  have hq0 : ((q : ℕ) : R ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hqP
  have hd0 : ((orderOf η : ℕ) : R ⧸ P) = 0 := by
    rcases Nat.lt_or_ge 1 (orderOf η) with h | h
    · have hgeom := (IsPrimitiveRoot.orderOf η).geom_sum_eq_zero h
      have := congrArg (Ideal.Quotient.mk P) hgeom
      simpa [map_sum, map_pow, hmk] using this
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1'
      · rw [h0, Nat.cast_zero]
      · exact absurd (orderOf_eq_one_iff.mp h1') hne
  have key := Nat.gcd_eq_gcd_ab (orderOf η) q
  rw [Nat.Coprime.gcd_eq_one hcop'] at key
  have key' := congrArg (Int.cast : ℤ → R ⧸ P) key
  push_cast at key'
  rw [hd0, hq0] at key'
  simp at key'

theorem exists_inertia_pow {L : Type*} [Field L] [NumberField L] {N : ℕ} [NeZero N]
    [IsCyclotomicExtension {N} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ N) {q : ℕ} (hq : q.Prime)
    (hqN : q ∣ N) (hq2 : ¬ q ^ 2 ∣ N) (p : Ideal (𝓞 L)) [p.IsPrime]
    (hpq : (q : 𝓞 L) ∈ p) (u : (ZMod N)ˣ) (hu : ((u : ZMod N).cast : ZMod (N / q)) = 1) :
    ∃ τ : L ≃ₐ[ℚ] L, τ ∈ Ideal.inertia (L ≃ₐ[ℚ] L) p ∧ τ ζ = ζ ^ (u : ZMod N).val := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {N} ℚ L
  have hN0 : N ≠ 0 := NeZero.ne N
  have hqm : q * (N / q) = N := Nat.mul_div_cancel' hqN
  have hndvd : ¬ q ∣ N / q := by
    rintro ⟨k, hk⟩
    apply hq2
    exact ⟨k, by rw [← hqm, hk]; ring⟩
  have hm0 : N / q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hqm
    exact hN0 hqm.symm
  have : NeZero (N / q) := ⟨hm0⟩
  have hcop : Nat.Coprime (N / q) q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hndvd).symm
  have hd : N / q ∣ N := Nat.div_dvd_of_dvd hqN
  -- `p` lies over `q`
  have hP : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have : p.LiesOver (Ideal.span {(q : ℤ)}) := by
    constructor
    change Ideal.span {(q : ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 L)) p
    apply hP.eq_of_le
    · exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change (q : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 L)) p
      rw [Ideal.mem_comap, map_natCast]
      exact hpq
  -- the inertia group has order `q - 1`
  have hcard : Nat.card (Ideal.inertia (L ≃ₐ[ℚ] L) p) = q - 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(q : ℤ)}) p,
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq N (p := q) (k := 0) (m := N / q) L
        (by rw [zero_add, pow_one, hqm]) hndvd]
    simp
  -- the kernel has order `q - 1`
  have hker : Nat.card (ZMod.unitsMap hd).ker = q - 1 := by
    have h1 := Subgroup.card_mul_index (ZMod.unitsMap hd).ker
    have hG : Nat.card (ZMod N)ˣ = N.totient := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have hH : Nat.card (ZMod (N / q))ˣ = (N / q).totient := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have htot : N.totient = (q - 1) * (N / q).totient := by
      conv_lhs => rw [← hqm]
      rw [Nat.totient_mul hcop.symm, Nat.totient_prime hq]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective hd),
      Subgroup.card_top, hG, hH, htot] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)) h1
  -- inertia lands in the kernel
  have hmem : ∀ τ ∈ Ideal.inertia (L ≃ₐ[ℚ] L) p, hζ.autToPow ℚ τ ∈ (ZMod.unitsMap hd).ker := by
    intro τ hτ
    have hτζ : τ ζ = ζ ^ ((hζ.autToPow ℚ τ : (ZMod N)ˣ) : ZMod N).val :=
      (hζ.autToPow_spec ℚ τ).symm
    generalize hc : ((hζ.autToPow ℚ τ : (ZMod N)ˣ) : ZMod N).val = c at hτζ
    have hN1 : 1 < N := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hqN)
    have : Fact (1 < N) := ⟨hN1⟩
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, ZMod.val_eq_zero] at hc
      exact (hζ.autToPow ℚ τ).ne_zero hc
    have hz : IsPrimitiveRoot hζ.toInteger N := hζ.toInteger_isPrimitiveRoot
    have hzξ : IsPrimitiveRoot (hζ.toInteger ^ q) (N / q) := hz.pow_of_dvd hq.ne_zero hqN
    have hτz : τ • hζ.toInteger = hζ.toInteger ^ c := by
      apply RingOfIntegers.coe_injective
      change τ (hζ.toInteger : L) = (hζ.toInteger : L) ^ c
      exact (congrArg τ hζ.coe_toInteger).trans
        (hτζ.trans (congrArg (· ^ c) hζ.coe_toInteger.symm))
    have hτzq : τ • (hζ.toInteger ^ q) = (hζ.toInteger ^ q) ^ c := by
      rw [smul_pow', hτz, ← pow_mul, ← pow_mul, mul_comm]
    have hsub := (Ideal.mem_inertia.mp hτ) (hζ.toInteger ^ q)
    rw [hτzq] at hsub
    have hfac : (hζ.toInteger ^ q) ^ c - hζ.toInteger ^ q =
        hζ.toInteger ^ q * ((hζ.toInteger ^ q) ^ (c - 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc0)]
      rw [pow_succ]
      ring
    rw [hfac] at hsub
    have hunit : hζ.toInteger ^ q ∉ p := by
      intro h
      exact Ideal.IsPrime.ne_top inferInstance
        (Ideal.eq_top_of_isUnit_mem _ h (hzξ.isUnit hm0))
    have hη : (hζ.toInteger ^ q) ^ (c - 1) - 1 ∈ p :=
      ((inferInstance : p.IsPrime).mem_or_mem hsub).resolve_left hunit
    have hηpow : ((hζ.toInteger ^ q) ^ (c - 1)) ^ (N / q) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hzξ.pow_eq_one, one_pow]
    have hη1 := eq_one_of_sub_one_mem p hpq hcop hηpow hη
    have hdvd : N / q ∣ c - 1 := (hzξ.pow_eq_one_iff_dvd _).mp hη1
    rw [MonoidHom.mem_ker, ZMod.unitsMap_def]
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply, Units.val_one]
    rw [ZMod.cast_eq_val, hc, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc0), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, Nat.cast_one, zero_add]
  -- counting
  let g : Ideal.inertia (L ≃ₐ[ℚ] L) p → (ZMod.unitsMap hd).ker :=
    fun τ => ⟨hζ.autToPow ℚ τ, hmem τ τ.2⟩
  have hginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply hζ.autToPow_injective ℚ
    exact congrArg Subtype.val hab
  have hbij := hginj.bijective_of_nat_card_le (by rw [hker, hcard])
  have huker : u ∈ (ZMod.unitsMap hd).ker := by
    rw [MonoidHom.mem_ker, ZMod.unitsMap_def]
    ext
    simpa using hu
  obtain ⟨τ, hτ⟩ := hbij.2 ⟨u, huker⟩
  refine ⟨τ, τ.2, ?_⟩
  have hτu : hζ.autToPow ℚ τ = u := congrArg Subtype.val hτ
  rw [← hζ.autToPow_spec ℚ τ, hτu]

end ZInQ.Contrib.OneProof.Ms7E16

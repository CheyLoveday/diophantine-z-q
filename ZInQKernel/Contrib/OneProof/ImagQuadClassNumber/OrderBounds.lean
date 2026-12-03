import ZInQKernel.Contrib.OneProof.FowlerUnique
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Conductor

/-!
# Class number bounds for orders in imaginary quadratic fields

* `classNumber_le_card_pic`: the class number of `K` is at most the order of `Pic O`.
* `index_le_of_card_pic_le`: in an imaginary quadratic field, `#Pic O ≤ n` forces
  `[𝓞 K : O] ≤ 72 n ^ 2`.
-/

open NumberField Module TauCeti.GlobalNumberFields

namespace ImagQuadOrderBounds

/-! ### Elementary arithmetic -/

theorem prod_le_prod_sub_one_sq_of_odd (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ t, p ≤ ∏ p ∈ t, (p - 1) ^ 2 := by
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨hpp, hp2⟩ := ht p hp
  have h3 : 3 ≤ p := by
    have := hpp.two_le
    omega
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have hk : k + 3 - 1 = k + 2 := by omega
  rw [hk]
  nlinarith

theorem prod_le_two_mul_prod_sub_one_sq (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ≤ 2 * ∏ p ∈ s, (p - 1) ^ 2 := by
  classical
  by_cases h2 : 2 ∈ s
  · have e1 := Finset.mul_prod_erase s (fun p => p) h2
    have e2 := Finset.mul_prod_erase s (fun p => (p - 1) ^ 2) h2
    rw [← e1, ← e2]
    have h := prod_le_prod_sub_one_sq_of_odd (s.erase 2)
      (fun p hp => ⟨hs p (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩)
    have e : (2 - 1) ^ 2 = 1 := by norm_num
    rw [e, one_mul]
    exact Nat.mul_le_mul_left 2 h
  · have h := prod_le_prod_sub_one_sq_of_odd s (fun p hp => ⟨hs p hp, fun h => h2 (h ▸ hp)⟩)
    omega

/-- L8: `f ≤ 2 φ(f)²` for `f ≥ 1`. -/
theorem le_two_mul_totient_sq {f : ℕ} (hf : 1 ≤ f) : f ≤ 2 * f.totient ^ 2 := by
  have hid := Nat.totient_mul_prod_primeFactors f
  have hP : 0 < ∏ p ∈ f.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hPf : ∏ p ∈ f.primeFactors, p ≤ f := Nat.le_of_dvd hf (Nat.prod_primeFactors_dvd f)
  have hPQ : ∏ p ∈ f.primeFactors, p ≤ 2 * (∏ p ∈ f.primeFactors, (p - 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact prod_le_two_mul_prod_sub_one_sq _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  set P := ∏ p ∈ f.primeFactors, p
  set Q := ∏ p ∈ f.primeFactors, (p - 1)
  have key : f * P ^ 2 ≤ 2 * f.totient ^ 2 * P ^ 2 := by
    calc f * P ^ 2 = f * P * P := by ring
      _ ≤ f * f * (2 * Q ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left f hPf) hPQ
      _ = 2 * (f * Q) ^ 2 := by ring
      _ = 2 * (f.totient * P) ^ 2 := by rw [hid]
      _ = 2 * f.totient ^ 2 * P ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- For a surjective homomorphism of groups, `#H * #ker = #G`. -/
theorem card_mul_card_ker {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hφ : Function.Surjective φ) : Nat.card H * Nat.card φ.ker = Nat.card G := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv]

variable {K : Type*} [Field K] [NumberField K]

theorem absNorm_span_natCast (hK : finrank ℚ K = 2) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ 2 := by
  have h : (n : 𝓞 K) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
  rw [h, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank, hK]
  simp [Int.natAbs_pow]

/-! ### G2 -/

/-- L3: the kernel of `Cl_𝔪 → Pic O` lies in the kernel of `Cl_𝔪 → Cl(𝓞 K)`. -/
theorem ker_rayClassToPic_le (O : NumberFieldOrder K) :
    O.rayClassToPic.ker ≤ (rayClassToClassGroup O.conductorModulus).ker := by
  intro c hc
  obtain ⟨J, rfl, β, -, hJ⟩ := (O.mem_ker_rayClassToPic).mp hc
  rw [MonoidHom.mem_ker, idealClass_apply, rayClassToClassGroup_rayClassMk,
    ClassGroup.mk_eq_one_iff, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
    FractionalIdeal.isPrincipal_iff]
  refine ⟨algebraMap (𝓞 K) K β, ?_⟩
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← hJ]

theorem classNumber_le_card_pic {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K) :
    NumberField.classNumber K ≤ Nat.card (Pic O) := by
  have h1 := card_mul_card_ker O.rayClassToPic O.rayClassToPic_surjective
  have h2 := card_mul_card_ker (rayClassToClassGroup O.conductorModulus)
    (rayClassToClassGroup_surjective _)
  have h3 : Nat.card O.rayClassToPic.ker ≤
      Nat.card (rayClassToClassGroup O.conductorModulus).ker :=
    Subgroup.card_le_of_le (ker_rayClassToPic_le O)
  have hpos : 0 < Nat.card O.rayClassToPic.ker := Nat.card_pos
  rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc Nat.card (ClassGroup (𝓞 K)) * Nat.card O.rayClassToPic.ker
      ≤ Nat.card (ClassGroup (𝓞 K)) * Nat.card (rayClassToClassGroup O.conductorModulus).ker :=
        Nat.mul_le_mul_left _ h3
    _ = Nat.card (Pic O) * Nat.card O.rayClassToPic.ker := by rw [h2, h1]

/-! ### Units of an imaginary quadratic field -/

theorem rank_eq_zero [IsTotallyComplex K] (hK : finrank ℚ K = 2) :
    NumberField.Units.rank K = 0 := by
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [IsTotallyComplex.nrRealPlaces_eq_zero, hK] at h1
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero]
  omega

theorem torsion_eq_top (h : NumberField.Units.rank K = 0) : NumberField.Units.torsion K = ⊤ := by
  have htop := NumberField.Units.closure_fundSystem_sup_torsion_eq_top K
  have : IsEmpty (Fin (NumberField.Units.rank K)) := by
    rw [h]
    infer_instance
  rwa [Set.range_eq_empty, Subgroup.closure_empty, bot_sup_eq] at htop

theorem card_units_eq_torsionOrder (h : NumberField.Units.rank K = 0) :
    Nat.card (𝓞 K)ˣ = NumberField.Units.torsionOrder K := by
  rw [NumberField.Units.torsionOrder, torsion_eq_top h, Subgroup.card_top]

/-- L5: the units congruence subgroup has index at most `6`. -/
theorem index_unitsCongruenceSubgroup_le_six [IsTotallyComplex K] (hK : finrank ℚ K = 2)
    (m : Modulus K) : (unitsCongruenceSubgroup m).index ≤ 6 := by
  have hc := card_units_eq_torsionOrder (rank_eq_zero (K := K) hK)
  have h6 := ZInQ.Progressions.torsionOrder_le_six_of_finrank_eq_two hK
  have hpos : 0 < Nat.card (𝓞 K)ˣ := by
    rw [hc, NumberField.Units.torsionOrder]
    exact Nat.card_pos
  calc (unitsCongruenceSubgroup m).index ≤ Nat.card (𝓞 K)ˣ :=
        Nat.le_of_dvd hpos (Subgroup.index_dvd_card _)
    _ ≤ 6 := by rw [hc]; exact h6

/-! ### L6: units of `𝓞 K ⧸ (f)` -/

theorem core_ineq {ι : Type*} (S : Finset ι) (T : Finset ℕ) (g N : ι → ℕ)
    (hgT : ∀ v ∈ S, g v ∈ T) (hT : ∀ p ∈ T, 1 ≤ p) (hgN : ∀ v ∈ S, g v ≤ N v)
    (hfib : ∀ p ∈ T, (S.filter (fun v => g v = p)).card ≤ 2) :
    (∏ p ∈ T, (1 - (p : ℚ)⁻¹)) ^ 2 ≤ ∏ v ∈ S, (1 - (N v : ℚ)⁻¹) := by
  classical
  have step1 : ∏ v ∈ S, (1 - (g v : ℚ)⁻¹) ≤ ∏ v ∈ S, (1 - (N v : ℚ)⁻¹) := by
    apply Finset.prod_le_prod₀
    · intro v hv
      have h1 : (1 : ℚ) ≤ g v := by exact_mod_cast hT _ (hgT v hv)
      have := inv_le_one_of_one_le₀ h1
      linarith
    · intro v hv
      have h1 : (1 : ℚ) ≤ g v := by exact_mod_cast hT _ (hgT v hv)
      have h2 : (g v : ℚ) ≤ N v := by exact_mod_cast hgN v hv
      have := inv_anti₀ (by linarith : (0 : ℚ) < g v) h2
      linarith
  have step2 : ∏ v ∈ S, (1 - (g v : ℚ)⁻¹) =
      ∏ p ∈ T, (1 - (p : ℚ)⁻¹) ^ (S.filter (fun v => g v = p)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to hgT]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    have hc : ∀ v ∈ S.filter (fun v => g v = p), (1 - (g v : ℚ)⁻¹) = 1 - (p : ℚ)⁻¹ := by
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have step3 : (∏ p ∈ T, (1 - (p : ℚ)⁻¹)) ^ 2 ≤
      ∏ p ∈ T, (1 - (p : ℚ)⁻¹) ^ (S.filter (fun v => g v = p)).card := by
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod₀
    · intro p _
      exact sq_nonneg _
    · intro p hp
      have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hT p hp
      have h0 : 0 ≤ 1 - (p : ℚ)⁻¹ := by
        have := inv_le_one_of_one_le₀ h1
        linarith
      have hle : 1 - (p : ℚ)⁻¹ ≤ 1 := by
        have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := inv_nonneg.mpr (by linarith)
        linarith
      exact pow_le_pow_of_le_one h0 hle (hfib p hp)
  calc (∏ p ∈ T, (1 - (p : ℚ)⁻¹)) ^ 2
      ≤ ∏ p ∈ T, (1 - (p : ℚ)⁻¹) ^ (S.filter (fun v => g v = p)).card := step3
    _ = ∏ v ∈ S, (1 - (g v : ℚ)⁻¹) := step2.symm
    _ ≤ ∏ v ∈ S, (1 - (N v : ℚ)⁻¹) := step1

section residue

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

theorem finite_quotient_asIdeal : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot

theorem ringChar_prime : (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := by
  have := v.isMaximal
  have := finite_quotient_asIdeal v
  exact CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _

omit [NumberField K] in
theorem natCast_mem_of_ringChar_dvd {n : ℕ} (h : ringChar (𝓞 K ⧸ v.asIdeal) ∣ n) :
    (n : 𝓞 K) ∈ v.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact (ringChar.spec _ n).mpr h

omit [NumberField K] in
theorem ringChar_dvd_of_natCast_mem {n : ℕ} (h : (n : 𝓞 K) ∈ v.asIdeal) :
    ringChar (𝓞 K ⧸ v.asIdeal) ∣ n := by
  apply ringChar.dvd
  rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
  exact h

theorem ringChar_le_absNorm : ringChar (𝓞 K ⧸ v.asIdeal) ≤ Ideal.absNorm v.asIdeal := by
  have := finite_quotient_asIdeal v
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    @ringChar.eq (𝓞 K ⧸ v.asIdeal) _ _ (CharP.addOrderOf_one _)]
  exact Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard _)

end residue

theorem card_fiber_le (hK : finrank ℚ K = 2)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {p : ℕ} (hp : p.Prime) :
    (S.filter (fun v => ringChar (𝓞 K ⧸ v.asIdeal) = p)).card ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hP0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hPmax := Int.ideal_span_isMaximal_of_prime p
  calc (S.filter (fun v => ringChar (𝓞 K ⧸ v.asIdeal) = p)).card
      ≤ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card := by
        apply Finset.card_le_card_of_injOn (fun v => v.asIdeal)
        · intro v hv
          have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hP0]
          have hle : Ideal.span {(p : ℤ)} ≤ Ideal.comap (algebraMap ℤ (𝓞 K)) v.asIdeal := by
            rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
              map_natCast]
            exact natCast_mem_of_ringChar_dvd v (dvd_of_eq hv')
          have heq := hPmax.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) hle
          show v.asIdeal.IsPrime ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})
          exact ⟨v.isPrime, ⟨heq⟩⟩
        · intro v _ w _ h
          exact IsDedekindDomain.HeightOneSpectrum.ext h
    _ ≤ finrank ℚ K := TauCeti.NumberField.card_primesOverFinset_le_finrank hP0
    _ = 2 := hK

theorem prod_bound (hK : finrank ℚ K = 2) {f : ℕ} (hf : f ≠ 0)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ Ideal.span {(f : 𝓞 K)}) :
    (∏ p ∈ f.primeFactors, (1 - (p : ℚ)⁻¹)) ^ 2 ≤
      ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℚ)⁻¹) := by
  refine core_ineq S f.primeFactors (fun v => ringChar (𝓞 K ⧸ v.asIdeal))
    (fun v => Ideal.absNorm v.asIdeal) ?_ ?_ ?_ ?_
  · intro v hv
    have hfv : (f : 𝓞 K) ∈ v.asIdeal :=
      (Ideal.dvd_iff_le.mp ((hS v).mp hv)) (Ideal.mem_span_singleton_self _)
    exact Nat.mem_primeFactors.mpr ⟨ringChar_prime v, ringChar_dvd_of_natCast_mem v hfv, hf⟩
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  · intro v _
    exact ringChar_le_absNorm v
  · intro p hp
    exact card_fiber_le hK S (Nat.prime_of_mem_primeFactors hp)

/-- L6: `φ(f)² ≤ #(𝓞 K ⧸ (f))ˣ` in a quadratic field. -/
theorem totient_sq_le_card_units (hK : finrank ℚ K = 2) {f : ℕ} (hf : f ≠ 0) :
    f.totient ^ 2 ≤ Nat.card (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)})ˣ := by
  have hI0 : Ideal.span {(f : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hf
  have : Finite (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)}) := Ideal.finiteQuotientOfFreeOfNeBot _ hI0
  have hfin := Ideal.finite_factors hI0
  have hS : ∀ v, v ∈ hfin.toFinset ↔ v.asIdeal ∣ Ideal.span {(f : 𝓞 K)} :=
    fun v => hfin.mem_toFinset
  have hcard := Ideal.card_units_quotient_eq_absNorm_mul_prod (F := ℚ) _ hS
  rw [absNorm_span_natCast hK] at hcard
  have hb := prod_bound hK hf _ hS
  have key : (f.totient : ℚ) ^ 2 ≤ (Nat.card (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)})ˣ : ℚ) := by
    rw [hcard, Nat.totient_eq_mul_prod_factors]
    push_cast
    calc ((f : ℚ) * ∏ p ∈ f.primeFactors, (1 - (p : ℚ)⁻¹)) ^ 2
        = (f : ℚ) ^ 2 * (∏ p ∈ f.primeFactors, (1 - (p : ℚ)⁻¹)) ^ 2 := by ring
      _ ≤ (f : ℚ) ^ 2 * ∏ v ∈ hfin.toFinset, (1 - (Ideal.absNorm v.asIdeal : ℚ)⁻¹) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  exact_mod_cast key

/-! ### L7: the kernel of `Cl_𝔪 → Pic O` -/

/-- The ray class of the ideal generated by a natural number, or `1` when that ideal is not
prime to the conductor. -/
noncomputable def natClass (O : NumberFieldOrder K) (a : ℕ) :
    RayClassGroup O.conductorModulus := by
  classical
  exact if h : Ideal.span {(a : 𝓞 K)} ∈ integralIdealsPrimeTo O.conductorModulus then
    idealClass O.conductorModulus ⟨Ideal.span {(a : 𝓞 K)}, h⟩ else 1

theorem natClass_of_mem (O : NumberFieldOrder K) {a : ℕ}
    (h : Ideal.span {(a : 𝓞 K)} ∈ integralIdealsPrimeTo O.conductorModulus) :
    natClass O a = idealClass O.conductorModulus ⟨Ideal.span {(a : 𝓞 K)}, h⟩ := by
  simp only [natClass, h, ↓reduceDIte]

theorem idealClass_mul_eq_one_of_sub_one_mem (O : NumberFieldOrder K)
    {I J : integralIdealsPrimeTo O.conductorModulus} {α : 𝓞 K} (hα : α ≠ 0)
    (h1 : α - 1 ∈ O.conductor) (hspan : Ideal.span {α} = (I : Ideal (𝓞 K)) * J) :
    idealClass O.conductorModulus I * idealClass O.conductorModulus J = 1 := by
  have hx : (α : K) ≠ 0 := by exact_mod_cast hα
  refine idealClass_mul_eq_one_of_span_eq_mul (x := Units.mk0 (α : K) hx) rfl ?_ hspan
  refine isCongrOne_of_sub_one_mem rfl ?_ ?_
  · rwa [O.conductorModulus_finitePart]
  · intro w hw
    simp at hw

theorem coprime_of_isCoprime (hK : finrank ℚ K = 2) {a f : ℕ}
    (h : IsCoprime (a : 𝓞 K) (f : 𝓞 K)) : f.Coprime a := by
  by_contra hne
  obtain ⟨p, hp, hpf, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
  have hu : IsUnit (p : 𝓞 K) :=
    h.isUnit_of_dvd' (Nat.cast_dvd_cast hpa) (Nat.cast_dvd_cast hpf)
  have h1 := Ideal.absNorm_eq_one_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
  rw [absNorm_span_natCast hK] at h1
  have := hp.one_lt
  nlinarith

theorem not_isUnit_natCast (hK : finrank ℚ K = 2) {f : ℕ} (hf : 2 ≤ f) :
    ¬ IsUnit (f : 𝓞 K) := by
  intro hu
  have h1 := Ideal.absNorm_eq_one_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
  rw [absNorm_span_natCast hK] at h1
  nlinarith

/-- Every class in the kernel of `Cl_𝔪 → Pic O` is the class of `(a)` for some
`0 ≤ a < [𝓞 K : O]` coprime to the index. -/
theorem exists_natClass_eq (hK : finrank ℚ K = 2) (O : NumberFieldOrder K) (hf : 2 ≤ O.index)
    {c : RayClassGroup O.conductorModulus} (hc : c ∈ O.rayClassToPic.ker) :
    ∃ a ∈ {a ∈ Finset.range O.index | O.index.Coprime a}, natClass O a = c := by
  obtain ⟨J, rfl, β, hβ, hJ⟩ := (O.mem_ker_rayClassToPic).mp hc
  obtain ⟨b, y, rfl⟩ := (O.mem_toRingOfIntegers_iff_exists_int_add_index_mul hK β).mp hβ
  have hcond := O.conductor_eq_span_index hK
  have hJmem := J.2
  rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff, hJ, hcond,
    Ideal.sup_eq_top_iff_isCoprime] at hJmem
  obtain ⟨hJne, hcop⟩ := hJmem
  have hβ0 : (b : 𝓞 K) + (O.index : 𝓞 K) * y ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hJne
  set f := O.index with hfdef
  have hf0 : (0 : ℤ) < f := by exact_mod_cast (by omega : 0 < f)
  set a : ℕ := (b % (f : ℤ)).toNat with hadef
  have ha_eq : (a : ℤ) = b % f := Int.toNat_of_nonneg (Int.emod_nonneg b hf0.ne')
  have ha_lt : a < f := by
    have := Int.emod_lt_of_pos b hf0
    omega
  have hβw : (b : 𝓞 K) + (f : 𝓞 K) * y =
      (a : 𝓞 K) + (f : 𝓞 K) * (((b / (f : ℤ) : ℤ) : 𝓞 K) + y) := by
    have h1 : b = (a : ℤ) + (f : ℤ) * (b / (f : ℤ)) := by
      rw [ha_eq, Int.emod_def]
      ring
    have h2 := congrArg (fun z : ℤ => (z : 𝓞 K)) h1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h2
    rw [h2]
    ring
  obtain ⟨w, hw⟩ : ∃ w : 𝓞 K, (b : 𝓞 K) + (f : 𝓞 K) * y = (a : 𝓞 K) + (f : 𝓞 K) * w :=
    ⟨_, hβw⟩
  rw [hw] at hcop
  have hcopa : IsCoprime (a : 𝓞 K) (f : 𝓞 K) := by
    have := hcop.add_mul_left_left (-w)
    rwa [show (a : 𝓞 K) + (f : 𝓞 K) * w + (f : 𝓞 K) * -w = (a : 𝓞 K) by ring] at this
  have hfa : f.Coprime a := coprime_of_isCoprime hK hcopa
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_right] at hfa
    omega
  have hAmem : Ideal.span {(a : 𝓞 K)} ∈ integralIdealsPrimeTo O.conductorModulus := by
    rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff, hcond, Ideal.sup_eq_top_iff_isCoprime]
    refine ⟨?_, hcopa⟩
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast ha0
  obtain ⟨u, v, huv⟩ := hcopa
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply not_isUnit_natCast hK hf
    have : (f : 𝓞 K) * v = 1 := by
      rw [← huv]
      ring
    exact isUnit_iff_exists_inv.mpr ⟨v, this⟩
  have hUmem : Ideal.span {u} ∈ integralIdealsPrimeTo O.conductorModulus := by
    rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff, hcond, Ideal.sup_eq_top_iff_isCoprime]
    refine ⟨?_, ⟨(a : 𝓞 K), v, ?_⟩⟩
    · rwa [Ne, Ideal.span_singleton_eq_bot]
    · rw [← huv]
      ring
  have e1 : idealClass O.conductorModulus J *
      idealClass O.conductorModulus ⟨Ideal.span {u}, hUmem⟩ = 1 := by
    refine idealClass_mul_eq_one_of_sub_one_mem O
      (α := ((b : 𝓞 K) + (f : 𝓞 K) * y) * u) (mul_ne_zero hβ0 hu0) ?_ ?_
    · rw [hcond, Ideal.mem_span_singleton, hw]
      exact ⟨w * u - v, by linear_combination huv⟩
    · rw [hJ]
      exact (Ideal.span_singleton_mul_span_singleton _ _).symm
  have e2 : idealClass O.conductorModulus ⟨Ideal.span {(a : 𝓞 K)}, hAmem⟩ *
      idealClass O.conductorModulus ⟨Ideal.span {u}, hUmem⟩ = 1 := by
    refine idealClass_mul_eq_one_of_sub_one_mem O (α := (a : 𝓞 K) * u)
      (mul_ne_zero (by exact_mod_cast ha0) hu0) ?_ ?_
    · rw [hcond, Ideal.mem_span_singleton]
      exact ⟨-v, by linear_combination huv⟩
    · exact (Ideal.span_singleton_mul_span_singleton _ _).symm
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, hfa⟩, ?_⟩
  rw [natClass_of_mem O hAmem]
  rw [mul_eq_one_iff_eq_inv] at e1 e2
  exact e2.trans e1.symm

/-- L7: `#ker (Cl_𝔪 → Pic O) ≤ φ([𝓞 K : O])` when the index is at least `2`. -/
theorem card_ker_rayClassToPic_le (hK : finrank ℚ K = 2) (O : NumberFieldOrder K)
    (hf : 2 ≤ O.index) : Nat.card O.rayClassToPic.ker ≤ O.index.totient := by
  classical
  have hsub : (O.rayClassToPic.ker : Set (RayClassGroup O.conductorModulus)) ⊆
      ↑({a ∈ Finset.range O.index | O.index.Coprime a}.image (natClass O)) := by
    intro c hc
    obtain ⟨a, ha, hac⟩ := exists_natClass_eq hK O hf hc
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨a, ha, hac⟩
  calc Nat.card O.rayClassToPic.ker
      = (O.rayClassToPic.ker : Set (RayClassGroup O.conductorModulus)).ncard :=
        Nat.card_coe_set_eq _
    _ ≤ (↑({a ∈ Finset.range O.index | O.index.Coprime a}.image (natClass O)) :
          Set (RayClassGroup O.conductorModulus)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ({a ∈ Finset.range O.index | O.index.Coprime a}.image (natClass O)).card :=
        Set.ncard_coe_finset _
    _ ≤ {a ∈ Finset.range O.index | O.index.Coprime a}.card := Finset.card_image_le
    _ = O.index.totient := (Nat.totient_eq_card_coprime _).symm

/-! ### G3 -/

theorem index_le_of_card_pic_le {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (O : NumberFieldOrder K) {n : ℕ} (hn : Nat.card (Pic O) ≤ n) :
    O.index ≤ 72 * n ^ 2 := by
  have hPic : 0 < Nat.card (Pic O) := Nat.card_pos
  have hn1 : 1 ≤ n := le_trans hPic hn
  have hf0 : O.index ≠ 0 := O.index_ne_zero
  by_cases hf1 : O.index = 1
  · rw [hf1]
    nlinarith
  have hf2 : 2 ≤ O.index := by omega
  have h1 := card_mul_card_ker O.rayClassToPic O.rayClassToPic_surjective
  have h2 := card_mul_card_ker (rayClassToClassGroup O.conductorModulus)
    (rayClassToClassGroup_surjective _)
  have h4 := card_ker_rayClassToClassGroup_mul_index O.conductorModulus
  rw [O.conductorModulus_finitePart, O.conductorModulus_infinitePart,
    O.conductor_eq_span_index hK, Finset.card_empty, pow_zero, mul_one] at h4
  have h5 := index_unitsCongruenceSubgroup_le_six hK O.conductorModulus
  have h6 := totient_sq_le_card_units hK hf0
  have h7 := card_ker_rayClassToPic_le hK O hf2
  have h8 := le_two_mul_totient_sq (Nat.one_le_iff_ne_zero.mpr hf0)
  have hCl : 0 < Nat.card (ClassGroup (𝓞 K)) := Nat.card_pos
  have hφpos : 0 < O.index.totient := Nat.totient_pos.mpr (by omega)
  have key : O.index.totient * O.index.totient ≤ O.index.totient * (6 * n) := by
    calc O.index.totient * O.index.totient = O.index.totient ^ 2 := by ring
      _ ≤ Nat.card (𝓞 K ⧸ Ideal.span {(O.index : 𝓞 K)})ˣ := h6
      _ = Nat.card (rayClassToClassGroup O.conductorModulus).ker *
          (unitsCongruenceSubgroup O.conductorModulus).index := h4.symm
      _ ≤ Nat.card (rayClassToClassGroup O.conductorModulus).ker * 6 :=
          Nat.mul_le_mul_left _ h5
      _ ≤ Nat.card (ClassGroup (𝓞 K)) *
          Nat.card (rayClassToClassGroup O.conductorModulus).ker * 6 := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = Nat.card (Pic O) * Nat.card O.rayClassToPic.ker * 6 := by rw [h2, h1]
      _ ≤ n * O.index.totient * 6 := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul hn h7
      _ = O.index.totient * (6 * n) := by ring
  have hφ6 : O.index.totient ≤ 6 * n := Nat.le_of_mul_le_mul_left key hφpos
  calc O.index ≤ 2 * O.index.totient ^ 2 := h8
    _ ≤ 2 * (6 * n) ^ 2 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left hφ6 2
    _ = 72 * n ^ 2 := by ring

end ImagQuadOrderBounds

import ZInQKernel.Contrib.OneProof.RC.CMBranch.RingClassFacts
import ZInQKernel.Contrib.OneProof.RC.CMBranch.RingClassMeet
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient

/-! The kernel of the ring class quotient of the order of conductor `c` lies in the join of those of
the orders of conductors `c ℓ₁` and `c ℓ₂` (for `c, ℓ₁, ℓ₂` pairwise coprime): a principal ideal
`(β)` with `β` in the order of conductor `c` splits, up to a ray class congruent to `1`, as
`(α) (β α')` with `α` in the order of conductor `c ℓ₁` and `β α'` in that of conductor `c ℓ₂`. -/

noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

variable {K : Type} [Field K] [NumberField K]

theorem natCast_not_isUnit (hk : Module.finrank ℚ K = 2) {m : ℕ} (hm : 1 < m) :
    ¬ IsUnit ((m : ℕ) : 𝓞 K) := by
  intro hu
  have h1 := isUnit_iff_norm.mp hu
  have h2 : ((RingOfIntegers.norm ℚ ((m : ℕ) : 𝓞 K) : 𝓞 ℚ) : ℚ) = (m : ℚ) ^ 2 := by
    rw [RingOfIntegers.coe_norm]
    push_cast
    rw [show ((m : ℕ) : K) = algebraMap ℚ K (m : ℚ) by simp, Algebra.norm_algebraMap, hk]
  rw [h2, abs_of_nonneg (by positivity)] at h1
  have hm' : (1 : ℚ) < m := by exact_mod_cast hm
  nlinarith

omit [NumberField K] in
theorem mem_span_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) {x : 𝓞 K}
    (hm : x ∈ Ideal.span {((m : ℕ) : 𝓞 K)}) (hn : x ∈ Ideal.span {((n : ℕ) : 𝓞 K)}) :
    x ∈ Ideal.span {((m * n : ℕ) : 𝓞 K)} := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
  have hg : Int.gcd m n = 1 := by simpa [Int.gcd_natCast_natCast] using hmn
  have hb := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
  rw [hg, Nat.cast_one] at hb
  have hb' : ((m : ℕ) : 𝓞 K) * (Int.gcdA m n : 𝓞 K) + ((n : ℕ) : 𝓞 K) * (Int.gcdB m n : 𝓞 K) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hb
    push_cast at this
    linear_combination -this
  refine Ideal.mem_span_singleton'.mpr ⟨(Int.gcdA m n : 𝓞 K) * z + (Int.gcdB m n : 𝓞 K) * y, ?_⟩
  push_cast
  linear_combination ((Int.gcdA m n : 𝓞 K) * (m : 𝓞 K)) * hz +
    ((Int.gcdB m n : 𝓞 K) * (n : 𝓞 K)) * hy + x * hb'

omit [NumberField K] in
theorem isCoprime_of_mul_sub_one {α α' m : 𝓞 K} (h : α * α' - 1 ∈ Ideal.span {m}) :
    IsCoprime α' m := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h
  exact ⟨α, -t, by linear_combination -ht⟩

omit [NumberField K] in
theorem span_le_of_dvd {x y : 𝓞 K} (h : y ∣ x) : Ideal.span {x} ≤ Ideal.span {y} :=
  Ideal.span_singleton_le_span_singleton.mpr h

omit [NumberField K] in
/-- **Splitting a generator.** -/
theorem principal_factor {c ℓ₁ ℓ₂ : ℕ} [NeZero c] (h2 : Nat.Coprime c ℓ₂)
    (h12 : Nat.Coprime ℓ₁ ℓ₂) {β : 𝓞 K} (a : ℤ) (ha : β - a ∈ Ideal.span {((c : ℕ) : 𝓞 K)})
    (hcop : IsCoprime β ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K)) :
    ∃ α γ δ : 𝓞 K, α - 1 ∈ Ideal.span {((c * ℓ₁ : ℕ) : 𝓞 K)} ∧
      (∃ b : ℤ, γ - b ∈ Ideal.span {((c * ℓ₂ : ℕ) : 𝓞 K)}) ∧
      δ - 1 ∈ Ideal.span {((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K)} ∧ α * γ = δ * β ∧
      IsCoprime α ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) ∧ IsCoprime γ ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) := by
  have hc1l : Nat.Coprime (c * ℓ₁) ℓ₂ := Nat.coprime_mul_iff_left.mpr ⟨h2, h12⟩
  obtain ⟨α, hα1, hαβ⟩ := exists_crt (K := K) hc1l 1 β
  have hm : ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) = ((c * ℓ₁ : ℕ) : 𝓞 K) * ((ℓ₂ : ℕ) : 𝓞 K) := by
    push_cast; ring
  have hβℓ : IsCoprime β ((ℓ₂ : ℕ) : 𝓞 K) := by
    rw [hm] at hcop
    exact hcop.of_mul_right_right
  have hαℓ : IsCoprime α ((ℓ₂ : ℕ) : 𝓞 K) := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hαβ
    obtain ⟨u, v, huv⟩ := hβℓ
    exact ⟨u, v - u * t, by linear_combination huv - u * ht⟩
  have hα : IsCoprime α ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) := by
    rw [hm]
    exact (isCoprime_of_sub_one_mem hα1).mul_right hαℓ
  obtain ⟨α', hα'⟩ := exists_inv_mod hα
  have hle_c : Ideal.span {((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K)} ≤ Ideal.span {((c : ℕ) : 𝓞 K)} :=
    span_le_of_dvd ⟨((ℓ₁ * ℓ₂ : ℕ) : 𝓞 K), by push_cast; ring⟩
  have hle_c1 : Ideal.span {((c * ℓ₁ : ℕ) : 𝓞 K)} ≤ Ideal.span {((c : ℕ) : 𝓞 K)} :=
    span_le_of_dvd ⟨((ℓ₁ : ℕ) : 𝓞 K), by push_cast; ring⟩
  have hle_l : Ideal.span {((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K)} ≤ Ideal.span {((ℓ₂ : ℕ) : 𝓞 K)} :=
    span_le_of_dvd ⟨((c * ℓ₁ : ℕ) : 𝓞 K), by push_cast; ring⟩
  refine ⟨α, β * α', α * α', hα1, ?_, hα', by ring, hα,
    hcop.mul_left (isCoprime_of_mul_sub_one hα')⟩
  -- `α' ≡ 1 (mod c)`
  have hα'c : α' - 1 ∈ Ideal.span {((c : ℕ) : 𝓞 K)} := by
    have e : α' - 1 = (α * α' - 1) - α' * (α - 1) := by ring
    rw [e]
    exact Ideal.sub_mem _ (hle_c hα') (Ideal.mul_mem_left _ _ (hle_c1 hα1))
  -- `β α' ≡ a (mod c)` and `β α' ≡ 1 (mod ℓ₂)`
  have hγc : β * α' - a ∈ Ideal.span {((c : ℕ) : 𝓞 K)} := by
    have e : β * α' - a = (β - a) * α' + (a : 𝓞 K) * (α' - 1) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hα'c)
  have hγl : β * α' - 1 ∈ Ideal.span {((ℓ₂ : ℕ) : 𝓞 K)} := by
    have e : β * α' - 1 = -((α - β) * α') + (α * α' - 1) := by ring
    rw [e]
    exact Ideal.add_mem _ (neg_mem (Ideal.mul_mem_right _ _ hαβ)) (hle_l hα')
  -- an integer `b` with `b ≡ a (mod c)` and `b ≡ 1 (mod ℓ₂)`
  have hg : Int.gcd c ℓ₂ = 1 := by simpa [Int.gcd_natCast_natCast] using h2
  have hb := Int.gcd_eq_gcd_ab (c : ℤ) (ℓ₂ : ℤ)
  rw [hg, Nat.cast_one] at hb
  set u := Int.gcdA c ℓ₂
  set v := Int.gcdB c ℓ₂
  refine ⟨a * v * ℓ₂ + u * c, mem_span_mul_of_coprime h2 ?_ ?_⟩
  · have e : β * α' - ((a * v * ℓ₂ + u * c : ℤ) : 𝓞 K) =
        (β * α' - a) - ((c : ℕ) : 𝓞 K) * ((u * (1 - a) : ℤ) : 𝓞 K) := by
      have := congrArg (Int.cast : ℤ → 𝓞 K) hb
      push_cast at this ⊢
      linear_combination (a : 𝓞 K) * this
    rw [e]
    exact Ideal.sub_mem _ hγc (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  · have e : β * α' - ((a * v * ℓ₂ + u * c : ℤ) : 𝓞 K) =
        (β * α' - 1) - ((ℓ₂ : ℕ) : 𝓞 K) * ((v * (a - 1) : ℤ) : 𝓞 K) := by
      have := congrArg (Int.cast : ℤ → 𝓞 K) hb
      push_cast at this ⊢
      linear_combination this
    rw [e]
    exact Ideal.sub_mem _ hγl (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

omit [NumberField K] in
theorem ne_zero_of_isCoprime {x m : 𝓞 K} (h : IsCoprime x m) (hm : ¬ IsUnit m) : x ≠ 0 := by
  rintro rfl
  exact hm (isCoprime_zero_left.mp h)

omit [NumberField K] in
theorem exists_inv_mod_ne_zero {α m : 𝓞 K} (h : IsCoprime α m) :
    ∃ α' : 𝓞 K, α' ≠ 0 ∧ α * α' - 1 ∈ Ideal.span {m} := by
  obtain ⟨α', hα'⟩ := exists_inv_mod h
  by_cases h0 : α' = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    have h1 : (-1 : 𝓞 K) ∈ Ideal.span {m} := by simpa [h0] using hα'
    have h2 : (1 : 𝓞 K) ∈ Ideal.span {m} := by simpa using neg_mem h1
    rw [Ideal.eq_top_of_isUnit_mem _ h2 isUnit_one]
    exact Submodule.mem_top
  · exact ⟨α', h0, hα'⟩

omit [NumberField K] in
theorem isCoprime_of_sub_mem {x y m : 𝓞 K} (hy : IsCoprime y m) (h : x - y ∈ Ideal.span {m}) :
    IsCoprime x m := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨u, v, huv⟩ := hy
  exact ⟨u, v - u * t, by linear_combination huv - u * ht⟩

theorem conductorModulus_dvd_of_dvd (hk : Module.finrank ℚ K = 2) {f g : ℕ} [NeZero f] [NeZero g]
    (h : f ∣ g) : (conductorOrder K f).conductorModulus ∣ (conductorOrder K g).conductorModulus := by
  rw [Modulus.dvd_iff, NumberFieldOrder.conductorModulus_finitePart,
    NumberFieldOrder.conductorModulus_finitePart, NumberFieldOrder.conductorModulus_infinitePart,
    NumberFieldOrder.conductorModulus_infinitePart, conductor_conductorOrder hk,
    conductor_conductorOrder hk]
  exact ⟨Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (Nat.cast_dvd_cast h), subset_refl _⟩

theorem isCoprime_of_mem_primeTo (hk : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] {α : 𝓞 K}
    (h : Ideal.span {α} ∈ integralIdealsPrimeTo (conductorOrder K f).conductorModulus) :
    α ≠ 0 ∧ IsCoprime α ((f : ℕ) : 𝓞 K) := by
  rw [NumberFieldOrder.mem_integralIdealsPrimeTo_conductorModulus_iff,
    conductor_conductorOrder hk] at h
  refine ⟨fun h0 => h.1 (by simp [h0]), ?_⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  exact h.2

theorem idealClass_span_mul (𝔪 : Modulus K) {x y : 𝓞 K} (hx : Ideal.span {x} ∈ integralIdealsPrimeTo 𝔪)
    (hy : Ideal.span {y} ∈ integralIdealsPrimeTo 𝔪)
    (hxy : Ideal.span {x * y} ∈ integralIdealsPrimeTo 𝔪) :
    idealClass 𝔪 ⟨Ideal.span {x}, hx⟩ * idealClass 𝔪 ⟨Ideal.span {y}, hy⟩ =
      idealClass 𝔪 ⟨Ideal.span {x * y}, hxy⟩ := by
  rw [← map_mul]
  congr 1
  exact Subtype.ext (Ideal.span_singleton_mul_span_singleton x y)

theorem ringClassIdeleQuotient_eq {O' : NumberFieldOrder K} {𝔫 : Modulus K}
    (h : O'.conductorModulus ∣ 𝔫) (z : NumberField.IdeleClassGroup (𝓞 K) K) :
    ringClassIdeleQuotient O' z = O'.rayClassToPic (classMap h (rayClassQuotient 𝔫 z)) := by
  rw [← MonoidHom.comp_apply (classMap h), classMap_comp_rayClassQuotient]
  rfl

theorem rayClassToPic_classMap_idealClass {O' : NumberFieldOrder K} {𝔫 : Modulus K}
    (h : O'.conductorModulus ∣ 𝔫) (J : integralIdealsPrimeTo 𝔫) :
    O'.rayClassToPic (classMap h (idealClass 𝔫 J)) =
      O'.picClass (integralIdealsPrimeToInclusion h J) := by
  rw [classMap_idealClass, NumberFieldOrder.rayClassToPic_idealClass]

theorem one_lt_mul_three {c ℓ₁ ℓ₂ : ℕ} [NeZero (c * ℓ₁ * ℓ₂)] (hℓ₁ : 1 < ℓ₁) : 1 < c * ℓ₁ * ℓ₂ := by
  have h0 : c * ℓ₁ * ℓ₂ ≠ 0 := NeZero.ne _
  have hc : 0 < c := Nat.pos_of_ne_zero (fun h => h0 (by simp [h]))
  have hl : 0 < ℓ₂ := Nat.pos_of_ne_zero (fun h => h0 (by simp [h]))
  calc 1 < ℓ₁ := hℓ₁
    _ = 1 * ℓ₁ * 1 := by ring
    _ ≤ c * ℓ₁ * ℓ₂ := Nat.mul_le_mul (Nat.mul_le_mul hc le_rfl) hl

/-- The ray class (modulo the conductor `c ℓ₁ ℓ₂`) of a principal ideal with generator in the order of
conductor `c` is a product of classes trivial in the Picard groups of conductors `c ℓ₁`, `c ℓ₂`. -/
theorem principal_class_mem (hk : Module.finrank ℚ K = 2) {c ℓ₁ ℓ₂ : ℕ} [NeZero c] [NeZero (c * ℓ₁)]
    [NeZero (c * ℓ₂)] [NeZero (c * ℓ₁ * ℓ₂)] (h2 : Nat.Coprime c ℓ₂) (h12 : Nat.Coprime ℓ₁ ℓ₂)
    (hℓ₁ : 1 < ℓ₁) {β : 𝓞 K} (a : ℤ) (ha : β - a ∈ Ideal.span {((c : ℕ) : 𝓞 K)})
    (hcop : IsCoprime β ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K))
    (hβ : Ideal.span {β} ∈ integralIdealsPrimeTo (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus)
    (h₁ : (conductorOrder K (c * ℓ₁)).conductorModulus ∣
      (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus)
    (h₂ : (conductorOrder K (c * ℓ₂)).conductorModulus ∣
      (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus) :
    ∃ x₁ x₂ : RayClassGroup (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus,
      (conductorOrder K (c * ℓ₁)).rayClassToPic (classMap h₁ x₁) = 1 ∧
      (conductorOrder K (c * ℓ₂)).rayClassToPic (classMap h₂ x₂) = 1 ∧
      x₁ * x₂ = idealClass _ ⟨Ideal.span {β}, hβ⟩ := by
  have hnu : ¬ IsUnit ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) := natCast_not_isUnit hk (one_lt_mul_three hℓ₁)
  obtain ⟨α, γ, δ, hα1, ⟨b, hb⟩, hδ, hprod, hαc, hγc⟩ := principal_factor h2 h12 a ha hcop
  have hα0 := ne_zero_of_isCoprime hαc hnu
  have hγ0 := ne_zero_of_isCoprime hγc hnu
  have hδ0 : δ ≠ 0 := ne_zero_of_sub_one_mem hnu hδ
  have hαJ := span_mem_primeTo hk (c * ℓ₁ * ℓ₂) hα0 hαc
  have hγJ := span_mem_primeTo hk (c * ℓ₁ * ℓ₂) hγ0 hγc
  have hδJ := span_mem_primeTo hk (c * ℓ₁ * ℓ₂) hδ0 (isCoprime_of_sub_one_mem hδ)
  refine ⟨idealClass _ ⟨Ideal.span {α}, hαJ⟩, idealClass _ ⟨Ideal.span {γ}, hγJ⟩, ?_, ?_, ?_⟩
  · rw [rayClassToPic_classMap_idealClass]
    exact picClass_span_eq_one (c * ℓ₁)
      ((mem_conductorOrder_iff (c * ℓ₁) α).mpr ⟨1, by simpa using hα1⟩) _
  · rw [rayClassToPic_classMap_idealClass]
    exact picClass_span_eq_one (c * ℓ₂) ((mem_conductorOrder_iff (c * ℓ₂) γ).mpr ⟨b, hb⟩) _
  · have hδβ : Ideal.span {δ * β} ∈
        integralIdealsPrimeTo (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus := by
      rw [← Ideal.span_singleton_mul_span_singleton]
      exact Submonoid.mul_mem _ hδJ hβ
    have hαγ : Ideal.span {α * γ} ∈
        integralIdealsPrimeTo (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus := by
      rw [hprod]
      exact hδβ
    rw [idealClass_span_mul _ hαJ hγJ hαγ]
    have e : (⟨Ideal.span {α * γ}, hαγ⟩ :
        integralIdealsPrimeTo (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus) =
        ⟨Ideal.span {δ * β}, hδβ⟩ :=
      Subtype.ext (show Ideal.span {α * γ} = Ideal.span {δ * β} by rw [hprod])
    rw [e, ← idealClass_span_mul _ hδJ hβ hδβ, idealClass_span_eq_one hk (c * ℓ₁ * ℓ₂) hδ0 hδ,
      one_mul]

/-- A ray class modulo `c ℓ₁ ℓ₂` that is trivial in the Picard group of conductor `c` is the class of a
principal ideal with generator in the order of conductor `c`. -/
theorem reduce_to_principal (hk : Module.finrank ℚ K = 2) {c ℓ₁ ℓ₂ : ℕ} [NeZero c]
    [NeZero (c * ℓ₁ * ℓ₂)] (h1 : Nat.Coprime c ℓ₁) (h2 : Nat.Coprime c ℓ₂) (hℓ₁ : 1 < ℓ₁)
    (h : (conductorOrder K c).conductorModulus ∣ (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus)
    (J : integralIdealsPrimeTo (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus)
    (hJ : (conductorOrder K c).picClass (integralIdealsPrimeToInclusion h J) = 1) :
    ∃ (β : 𝓞 K) (a : ℤ), β - a ∈ Ideal.span {((c : ℕ) : 𝓞 K)} ∧
      IsCoprime β ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) ∧
      ∃ hβ : Ideal.span {β} ∈ integralIdealsPrimeTo (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus,
        idealClass _ J = idealClass _ ⟨Ideal.span {β}, hβ⟩ := by
  have hnu : ¬ IsUnit ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) := natCast_not_isUnit hk (one_lt_mul_three hℓ₁)
  -- a principal representative modulo the conductor `c`
  have hker : idealClass _ (integralIdealsPrimeToInclusion h J) ∈
      (conductorOrder K c).rayClassToPic.ker := by
    rw [MonoidHom.mem_ker, NumberFieldOrder.rayClassToPic_idealClass]
    exact hJ
  obtain ⟨J₀, hJ₀, β₀, hβ₀O, hJ₀eq⟩ := (NumberFieldOrder.mem_ker_rayClassToPic _).mp hker
  obtain ⟨a₀, ha₀⟩ := (mem_conductorOrder_iff c β₀).mp hβ₀O
  have m0 : Ideal.span {β₀} ∈ integralIdealsPrimeTo (conductorOrder K c).conductorModulus :=
    hJ₀eq ▸ J₀.2
  obtain ⟨hβ₀0, hβ₀c⟩ := isCoprime_of_mem_primeTo hk c m0
  -- adjust it to be prime to `ℓ₁ ℓ₂`
  obtain ⟨β₁, hβ₁c, hβ₁l⟩ :=
    exists_crt (K := K) (Nat.coprime_mul_iff_right.mpr ⟨h1, h2⟩ : Nat.Coprime c (ℓ₁ * ℓ₂)) β₀ 1
  have hβ₁cop_c : IsCoprime β₁ ((c : ℕ) : 𝓞 K) := isCoprime_of_sub_mem hβ₀c hβ₁c
  have hm : ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) = ((c : ℕ) : 𝓞 K) * ((ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) := by
    push_cast; ring
  have hβ₁cop : IsCoprime β₁ ((c * ℓ₁ * ℓ₂ : ℕ) : 𝓞 K) := by
    rw [hm]
    exact hβ₁cop_c.mul_right (isCoprime_of_sub_one_mem hβ₁l)
  have hβ₁0 := ne_zero_of_isCoprime hβ₁cop hnu
  -- the classes of `(β₁)` and `(β₀)` modulo `c` agree
  obtain ⟨β₀', hβ₀'0, hβ₀'⟩ := exists_inv_mod_ne_zero hβ₀c
  have hβ₁β₀' : β₁ * β₀' - 1 ∈ Ideal.span {((c : ℕ) : 𝓞 K)} := by
    have e : β₁ * β₀' - 1 = (β₁ - β₀) * β₀' + (β₀ * β₀' - 1) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hβ₁c) hβ₀'
  have m1 := span_mem_primeTo hk c hβ₁0 hβ₁cop_c
  have m0' := span_mem_primeTo hk c hβ₀'0 (isCoprime_of_mul_sub_one hβ₀')
  have prod1 : idealClass _ ⟨Ideal.span {β₁}, m1⟩ * idealClass _ ⟨Ideal.span {β₀'}, m0'⟩ = 1 := by
    rw [idealClass_span_mul _ m1 m0' (span_mem_primeTo hk c (mul_ne_zero hβ₁0 hβ₀'0)
      (isCoprime_of_sub_one_mem hβ₁β₀'))]
    exact idealClass_span_eq_one hk c (mul_ne_zero hβ₁0 hβ₀'0) hβ₁β₀'
  have prod0 : idealClass _ ⟨Ideal.span {β₀}, m0⟩ * idealClass _ ⟨Ideal.span {β₀'}, m0'⟩ = 1 := by
    rw [idealClass_span_mul _ m0 m0' (span_mem_primeTo hk c (mul_ne_zero hβ₀0 hβ₀'0)
      (isCoprime_of_sub_one_mem hβ₀'))]
    exact idealClass_span_eq_one hk c (mul_ne_zero hβ₀0 hβ₀'0) hβ₀'
  have hcl1 : idealClass _ ⟨Ideal.span {β₁}, m1⟩ = idealClass _ ⟨Ideal.span {β₀}, m0⟩ :=
    mul_right_cancel (prod1.trans prod0.symm)
  have hJ₀' : J₀ = ⟨Ideal.span {β₀}, m0⟩ := Subtype.ext hJ₀eq
  have hcl : idealClass _ (integralIdealsPrimeToInclusion h J) =
      idealClass _ ⟨Ideal.span {β₁}, m1⟩ := by
    rw [hcl1, ← hJ₀', hJ₀]
  -- lift to the modulus `c ℓ₁ ℓ₂`
  have n1 := span_mem_primeTo hk (c * ℓ₁ * ℓ₂) hβ₁0 hβ₁cop
  obtain ⟨J', hJ'⟩ := idealClass_surjective _
    (idealClass _ J * (idealClass _ ⟨Ideal.span {β₁}, n1⟩)⁻¹)
  have hJ'1 : idealClass _ (integralIdealsPrimeToInclusion h J') = 1 := by
    rw [← classMap_idealClass, hJ', map_mul, map_inv, classMap_idealClass, classMap_idealClass, hcl]
    exact mul_inv_cancel _
  obtain ⟨α'', hα''1, -, hα''eq⟩ := (idealClass_eq_one_iff_exists_generator _).mp hJ'1
  rw [NumberFieldOrder.conductorModulus_finitePart, conductor_conductorOrder hk] at hα''1
  have hJ'eq : (J' : Ideal (𝓞 K)) = Ideal.span {α''} := hα''eq
  have hJ'mem : Ideal.span {α''} ∈
      integralIdealsPrimeTo (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus := hJ'eq ▸ J'.2
  obtain ⟨hα''0, hα''cop⟩ := isCoprime_of_mem_primeTo hk (c * ℓ₁ * ℓ₂) hJ'mem
  refine ⟨α'' * β₁, a₀, ?_, hα''cop.mul_left hβ₁cop,
    span_mem_primeTo hk _ (mul_ne_zero hα''0 hβ₁0) (hα''cop.mul_left hβ₁cop), ?_⟩
  · have e : α'' * β₁ - a₀ = (α'' - 1) * β₁ + (β₁ - β₀) + (β₀ - a₀) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hα''1) hβ₁c) ha₀
  · have hJ'' : J' = ⟨Ideal.span {α''}, hJ'mem⟩ := Subtype.ext hJ'eq
    rw [← idealClass_span_mul _ hJ'mem n1, ← hJ'', hJ', inv_mul_cancel_right]

/-- **Kernel inclusion** for the ring class quotients of conductors `c`, `c ℓ₁`, `c ℓ₂`. -/
theorem ker_le_sup (hk : Module.finrank ℚ K = 2) {c ℓ₁ ℓ₂ : ℕ} [NeZero c] [NeZero (c * ℓ₁)]
    [NeZero (c * ℓ₂)] [NeZero (c * ℓ₁ * ℓ₂)] (h1 : Nat.Coprime c ℓ₁) (h2 : Nat.Coprime c ℓ₂)
    (h12 : Nat.Coprime ℓ₁ ℓ₂) (hℓ₁ : 1 < ℓ₁) :
    (ringClassIdeleQuotient (conductorOrder K c)).ker ≤
      (ringClassIdeleQuotient (conductorOrder K (c * ℓ₁))).ker ⊔
        (ringClassIdeleQuotient (conductorOrder K (c * ℓ₂))).ker := by
  intro z hz
  have h : (conductorOrder K c).conductorModulus ∣
      (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus :=
    conductorModulus_dvd_of_dvd hk ⟨ℓ₁ * ℓ₂, by ring⟩
  have h₁ : (conductorOrder K (c * ℓ₁)).conductorModulus ∣
      (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus :=
    conductorModulus_dvd_of_dvd hk ⟨ℓ₂, by ring⟩
  have h₂ : (conductorOrder K (c * ℓ₂)).conductorModulus ∣
      (conductorOrder K (c * ℓ₁ * ℓ₂)).conductorModulus :=
    conductorModulus_dvd_of_dvd hk ⟨ℓ₁, by ring⟩
  obtain ⟨J, hJ⟩ := idealClass_surjective _ (rayClassQuotient _ z)
  have hpic : (conductorOrder K c).picClass (integralIdealsPrimeToInclusion h J) = 1 := by
    rw [← rayClassToPic_classMap_idealClass h, hJ, ← ringClassIdeleQuotient_eq h]
    exact hz
  obtain ⟨β, a, ha, hcop, hβ, hcl⟩ := reduce_to_principal hk h1 h2 hℓ₁ h J hpic
  obtain ⟨x₁, x₂, hx₁, hx₂, hx⟩ := principal_class_mem hk h2 h12 hℓ₁ a ha hcop hβ h₁ h₂
  obtain ⟨z₁, hz₁⟩ := rayClassQuotient_surjective _ x₁
  have hz1 : z₁ ∈ (ringClassIdeleQuotient (conductorOrder K (c * ℓ₁))).ker := by
    rw [MonoidHom.mem_ker, ringClassIdeleQuotient_eq h₁, hz₁]
    exact hx₁
  have hz2 : z₁⁻¹ * z ∈ (ringClassIdeleQuotient (conductorOrder K (c * ℓ₂))).ker := by
    rw [MonoidHom.mem_ker, ringClassIdeleQuotient_eq h₂, map_mul, map_inv, hz₁, ← hJ, hcl, ← hx,
      inv_mul_cancel_left]
    exact hx₂
  have e : z = z₁ * (z₁⁻¹ * z) := (mul_inv_cancel_left z₁ z).symm
  rw [e]
  exact Subgroup.mul_mem_sup hz1 hz2

/-- **Step F.** For `c, ℓ₁, ℓ₂` pairwise coprime with `ℓ₁ > 1`, the ring class fields of conductors
`c ℓ₁` and `c ℓ₂` meet in the ring class field of conductor `c`. -/
theorem ringClassField_conductor_meet (hk : Module.finrank ℚ K = 2) {c ℓ₁ ℓ₂ : ℕ} [NeZero c]
    [NeZero (c * ℓ₁)] [NeZero (c * ℓ₂)] [NeZero (c * ℓ₁ * ℓ₂)] (h1 : Nat.Coprime c ℓ₁)
    (h2 : Nat.Coprime c ℓ₂) (h12 : Nat.Coprime ℓ₁ ℓ₂) (hℓ₁ : 1 < ℓ₁) :
    ringClassField (conductorOrder K (c * ℓ₁)) ⊓ ringClassField (conductorOrder K (c * ℓ₂)) ≤
      ringClassField (conductorOrder K c) :=
  ringClassField_inf_le (ker_le_sup hk h1 h2 h12 hℓ₁)

end ZInQ.Manuscript.RC.CMBranch

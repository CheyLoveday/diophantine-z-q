import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Conductor
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import ZInQKernel.Contrib.CloudB3E1RingClass.CSTBridge
import ZInQKernel.Contrib.CloudB3E1RingClass.Order
import ZInQKernel.Contrib.OneProof.RC.HeegnerAnchor.Conductors

/-! Facts on the orders of conductor `f` in an imaginary quadratic field: index, conductor, membership,
ideals prime to the conductor, trivial ray and Picard classes, and elementary congruence tools. -/

noncomputable section

open NumberField TauCeti.GlobalNumberFields ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

variable {K : Type} [Field K] [NumberField K]

theorem index_conductorOrder (hk : Module.finrank ℚ K = 2) (c : ℕ) [NeZero c] :
    (conductorOrder K c).index = c := by
  have h1 := (conductorOrder K c).discr_eq_index_sq_mul
  rw [HeegnerAnchor.conductorOrder_discr hk c] at h1
  have hd : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have h2 : ((conductorOrder K c).index : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
    apply mul_right_cancel₀ hd
    linear_combination -h1
  have h3 : ((conductorOrder K c).index : ℤ) = c :=
    (pow_left_inj₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) two_ne_zero).mp h2
  exact Nat.cast_injective h3

theorem conductor_conductorOrder (hk : Module.finrank ℚ K = 2) (c : ℕ) [NeZero c] :
    (conductorOrder K c).conductor = Ideal.span {((c : ℕ) : 𝓞 K)} := by
  rw [(conductorOrder K c).conductor_eq_span_index hk, index_conductorOrder hk c]

theorem mem_conductorOrder_iff (f : ℕ) [NeZero f] (x : 𝓞 K) :
    x ∈ (conductorOrder K f).toRingOfIntegers ↔ ∃ a : ℤ, x - a ∈ Ideal.span {((f : ℕ) : 𝓞 K)} := by
  rw [NumberFieldOrder.mem_toRingOfIntegers,
    ← ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder_eq_conductorOrder f,
    ZInQ.Contrib.CloudB3E1RingClass.mem_ringClassOrder_iff]

theorem conductorModulus_dvd (hk : Module.finrank ℚ K = 2) (c m : ℕ) [NeZero c] [NeZero (c * m)] :
    (conductorOrder K c).conductorModulus ∣ (conductorOrder K (c * m)).conductorModulus := by
  rw [Modulus.dvd_iff, NumberFieldOrder.conductorModulus_finitePart,
    NumberFieldOrder.conductorModulus_finitePart, NumberFieldOrder.conductorModulus_infinitePart,
    NumberFieldOrder.conductorModulus_infinitePart, conductor_conductorOrder hk,
    conductor_conductorOrder hk]
  refine ⟨Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨(m : 𝓞 K), by push_cast; ring⟩,
    subset_refl _⟩

theorem span_mem_primeTo (hk : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] {α : 𝓞 K}
    (hα : α ≠ 0) (hcop : IsCoprime α ((f : ℕ) : 𝓞 K)) :
    Ideal.span {α} ∈ integralIdealsPrimeTo (conductorOrder K f).conductorModulus := by
  rw [NumberFieldOrder.mem_integralIdealsPrimeTo_conductorModulus_iff, conductor_conductorOrder hk]
  refine ⟨by simpa using hα, ?_⟩
  rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff]
  exact hcop

omit [NumberField K] in
theorem isCoprime_of_sub_one_mem {α m : 𝓞 K} (h : α - 1 ∈ Ideal.span {m}) : IsCoprime α m := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h
  exact ⟨1, -t, by linear_combination -ht⟩

omit [NumberField K] in
theorem ne_zero_of_sub_one_mem {α m : 𝓞 K} (hm : ¬ IsUnit m) (h : α - 1 ∈ Ideal.span {m}) :
    α ≠ 0 := by
  rintro rfl
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h
  exact hm (IsUnit.of_mul_eq_one (-t) (by linear_combination -ht))

/-- A principal ideal with generator congruent to `1` modulo the conductor has trivial ray class. -/
theorem idealClass_span_eq_one (hk : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] {α : 𝓞 K}
    (hα : α ≠ 0) (h1 : α - 1 ∈ Ideal.span {((f : ℕ) : 𝓞 K)}) :
    idealClass (conductorOrder K f).conductorModulus
      ⟨Ideal.span {α}, span_mem_primeTo hk f hα (isCoprime_of_sub_one_mem h1)⟩ = 1 := by
  rw [idealClass_eq_one_iff_exists_generator]
  refine ⟨α, ?_, ?_, rfl⟩
  · rw [NumberFieldOrder.conductorModulus_finitePart, conductor_conductorOrder hk]
    exact h1
  · intro w hw
    rw [NumberFieldOrder.conductorModulus_infinitePart] at hw
    exact absurd hw (Finset.notMem_empty w)

/-- A principal ideal with generator in the order has trivial Picard class. -/
theorem picClass_span_eq_one (f : ℕ) [NeZero f] {α : 𝓞 K}
    (hmem : α ∈ (conductorOrder K f).toRingOfIntegers)
    (hJ : Ideal.span {α} ∈ integralIdealsPrimeTo (conductorOrder K f).conductorModulus) :
    (conductorOrder K f).picClass ⟨Ideal.span {α}, hJ⟩ = 1 := by
  rw [← NumberFieldOrder.rayClassToPic_idealClass]
  exact (NumberFieldOrder.mem_ker_rayClassToPic _).mpr ⟨⟨Ideal.span {α}, hJ⟩, rfl, α, hmem, rfl⟩

omit [NumberField K] in
/-- Chinese remainder theorem for coprime rational integers in the ring of integers. -/
theorem exists_crt {m n : ℕ} (hmn : Nat.Coprime m n) (x y : 𝓞 K) :
    ∃ z : 𝓞 K, z - x ∈ Ideal.span {((m : ℕ) : 𝓞 K)} ∧ z - y ∈ Ideal.span {((n : ℕ) : 𝓞 K)} := by
  have hg : Int.gcd m n = 1 := by simpa [Int.gcd_natCast_natCast] using hmn
  have hb := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
  rw [hg, Nat.cast_one] at hb
  set u := Int.gcdA m n
  set v := Int.gcdB m n
  have hb' : ((m : ℕ) : 𝓞 K) * (u : 𝓞 K) + ((n : ℕ) : 𝓞 K) * (v : 𝓞 K) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hb
    push_cast at this
    linear_combination -this
  refine ⟨x * ((n : 𝓞 K) * v) + y * ((m : 𝓞 K) * u), ?_, ?_⟩
  · exact Ideal.mem_span_singleton'.mpr ⟨u * (y - x), by linear_combination (-x) * hb'⟩
  · exact Ideal.mem_span_singleton'.mpr ⟨v * (x - y), by linear_combination (-y) * hb'⟩

omit [NumberField K] in
theorem exists_inv_mod {α m : 𝓞 K} (h : IsCoprime α m) : ∃ α' : 𝓞 K, α * α' - 1 ∈ Ideal.span {m} := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, Ideal.mem_span_singleton'.mpr ⟨-v, by linear_combination -huv⟩⟩

end ZInQ.Manuscript.RC.CMBranch

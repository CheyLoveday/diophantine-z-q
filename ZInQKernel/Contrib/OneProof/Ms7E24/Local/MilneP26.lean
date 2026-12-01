import ZInQKernel.Contrib.OneProof.Ms7E20.Local.MilneForm

/-!
# Milne's local-field hypothesis of ADT p. 26, and step N

Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, §2, p. 26, works over a nonarchimedean local
field `K`: a field complete for a discrete valuation `ord : K^× ↠ ℤ` with finite residue field,
with `R` the ring of integers. This file states that hypothesis (`MilneP26`) for a normed field `K`:

* `ord` is a discrete valuation of `K` with values in `ℤ ∪ {∞}` (`AddValuation K (WithTop ℤ)`,
  so `ord 0 = ∞`, `ord (xy) = ord x + ord y`, `ord (x + y) ≥ min (ord x) (ord y)`), onto `ℤ` on
  `K^×`;
* the norm is `‖x‖ = c ^ ord x` for some `0 < c < 1`;
* `ord` induces the topology of `K` (the sets `{x | ord (x − a) ≥ n}` form a neighbourhood base);
* `K` is complete for `ord` (every `ord`-Cauchy sequence has an `ord`-limit);
* the residue field of `R = {x | ord x ≥ 0}` (`ordRing ord`) is finite.

**Step N** (`exists_milneP26`): a field with `IsMilneLocalField K` (complete ultrametric normed
field whose unit ball is a discrete valuation ring with finite residue field) satisfies `MilneP26`
for some `ord`, whose ring `R` is the unit ball. Proof: for a uniformizer `π`, every `x ≠ 0` is
`u π^n` with `u` a unit of the unit ball, so `‖x‖ = ‖π‖^n`; put `ord x = n`.

The three printed theorems are then restated over `MilneP26` (`MilneADT_I_2_1_p26`,
`MilneADT_I_2_3_p26`, `MilneADT_I_2_8_p26`, with `R = ordRing ord`), and the adapters
`…_localField_of_p26` give the E20 forms over `IsMilneLocalField`; composed with the E20 adapters
they give the consumed rows (`milneADT_I_2_3_trivial_of_p26`,
`milneLocalDimensionTwo_residualBounds_of_p26`, `milneLocalDimensionTwo_calibrationShape_of_p26`,
`milneADT_I_2_8_of_p26`) and E17's printed forms.

Satisfiability: `ℚ_p` satisfies `MilneP26` (`exists_milneP26_Qp`).

Kinds: `ordRing`, `MilneP26`: definitions. The three `…_p26` statements: printed statements (Milne
ADT I, Theorem 2.1 p. 27, Corollary 2.3 p. 28, Theorem 2.8 p. 31, over the hypothesis of p. 26).
Everything else: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E24

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.OneProof.Ms7E17 (Hz CDual PDual)
open ZInQ.Contrib.OneProof.Ms7E20 (IsMilneLocalField normValuationRing MilneADT_I_2_1_localField
  MilneADT_I_2_3_localField MilneADT_I_2_8_localField)

/-! ### The ring of integers of a discrete valuation -/

section OrdRing

variable {K : Type} [Field K]

/-- The ring of integers `R = {x | ord x ≥ 0}` of a valuation `ord : K → ℤ ∪ {∞}`. -/
def ordRing (ord : AddValuation K (WithTop ℤ)) : ValuationSubring K where
  carrier := {x | 0 ≤ ord x}
  zero_mem' := by
    change 0 ≤ ord 0
    rw [AddValuation.map_zero]
    exact le_top
  one_mem' := by
    change 0 ≤ ord 1
    rw [AddValuation.map_one]
  add_mem' := by
    intro x y hx hy
    exact le_trans (le_min hx hy) (AddValuation.map_add ord x y)
  mul_mem' := by
    intro x y hx hy
    change 0 ≤ ord (x * y)
    rw [AddValuation.map_mul]
    exact add_nonneg hx hy
  neg_mem' := by
    intro x hx
    change 0 ≤ ord (-x)
    rw [AddValuation.map_neg]
    exact hx
  mem_or_inv_mem' := by
    intro x
    change 0 ≤ ord x ∨ 0 ≤ ord x⁻¹
    rcases eq_or_ne x 0 with rfl | hx
    · left
      rw [AddValuation.map_zero]
      exact le_top
    · have hne : ord x ≠ ⊤ := fun h => hx ((AddValuation.top_iff ord).1 h)
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
      have hinv : ord x⁻¹ = ((-m : ℤ) : WithTop ℤ) := by
        have h1 : ord x + ord x⁻¹ = 0 := by
          rw [← AddValuation.map_mul, mul_inv_cancel₀ hx, AddValuation.map_one]
        rw [← hm] at h1
        have hne' : ord x⁻¹ ≠ ⊤ := by
          intro h
          rw [h, WithTop.add_top] at h1
          exact WithTop.top_ne_coe h1
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hne'
        rw [← hk, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at h1
        rw [← hk, WithTop.coe_inj]
        omega
      rw [← hm, hinv]
      rcases le_total 0 m with h | h
      · left
        exact WithTop.coe_le_coe.2 h
      · right
        exact WithTop.coe_le_coe.2 (by omega)

theorem mem_ordRing (ord : AddValuation K (WithTop ℤ)) (x : K) : x ∈ ordRing ord ↔ 0 ≤ ord x :=
  Iff.rfl

end OrdRing

/-! ### Milne's hypothesis (p. 26) -/

/-- **Milne's nonarchimedean local field (ADT, p. 26)**, for a normed field `K` and a valuation
`ord : K → ℤ ∪ {∞}`: `ord` is onto `ℤ` (a discrete valuation `K^× ↠ ℤ`); `‖x‖ = c ^ ord x` for some
`0 < c < 1`; `ord` induces the topology of `K`; `K` is complete for `ord`; and the residue field of
the ring of integers `R = ordRing ord` is finite. Kind: definition. -/
def MilneP26 (K : Type) [NormedField K] (ord : AddValuation K (WithTop ℤ)) : Prop :=
  (∀ n : ℤ, ∃ x : K, ord x = n) ∧
  (∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (x : K) (n : ℤ), ord x = n → ‖x‖ = c ^ n) ∧
  (∀ U : Set K, IsOpen U ↔ ∀ a ∈ U, ∃ n : ℤ, ∀ x : K, (n : WithTop ℤ) ≤ ord (x - a) → x ∈ U) ∧
  (∀ u : ℕ → K, (∀ n : ℤ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, (n : WithTop ℤ) ≤ ord (u i - u j)) →
    ∃ L : K, ∀ n : ℤ, ∃ N : ℕ, ∀ i ≥ N, (n : WithTop ℤ) ≤ ord (u i - L)) ∧
  Finite (IsLocalRing.ResidueField (ordRing ord))

/-! ### Step N -/

section StepN

variable {K : Type} [NormedField K]

theorem mem_normValuationRing [IsUltrametricDist K] (x : K) :
    x ∈ normValuationRing K ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

/-- In `WithTop ℤ`, `a ≤ b` as soon as every integer below `a` is below `b`. -/
theorem withTop_le_of_forall {a b : WithTop ℤ} (h : ∀ n : ℤ, (n : WithTop ℤ) ≤ a → (n : WithTop ℤ) ≤ b) :
    a ≤ b := by
  induction a with
  | top =>
    induction b with
    | top => exact le_rfl
    | coe m =>
      exfalso
      have := WithTop.coe_le_coe.1 (h (m + 1) le_top)
      omega
  | coe m => exact h m le_rfl

/-- The norm is a power of `c`, for a fixed `0 < c < 1`: the key computation behind step N. -/
theorem exists_zpow_of_isMilneLocalField [IsUltrametricDist K] (hK : IsMilneLocalField K) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (∃ π : K, ‖π‖ = c) ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = c ^ n := by
  obtain ⟨-, hd, -⟩ := hK
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (normValuationRing K)
  have key : ∀ a b : normValuationRing K, a * b = 1 → ‖(a : K)‖ = 1 := by
    intro a b hab
    have h1 := (mem_normValuationRing (a : K)).1 a.2
    have h2 := (mem_normValuationRing (b : K)).1 b.2
    have h3 : ‖(a : K)‖ * ‖(b : K)‖ = 1 := by
      rw [← norm_mul]
      have e : (a : K) * (b : K) = 1 := congrArg Subtype.val hab
      rw [e, norm_one]
    nlinarith [norm_nonneg (a : K), norm_nonneg (b : K)]
  have hunit : ∀ u : (normValuationRing K)ˣ, ‖((u : normValuationRing K) : K)‖ = 1 :=
    fun u => key _ _ u.mul_inv
  set c := ‖(ϖ : K)‖ with hcdef
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h
    exact hϖ.ne_zero (Subtype.ext h)
  have hc0 : 0 < c := norm_pos_iff.2 hϖ0
  have hc1 : c < 1 := by
    rcases lt_or_eq_of_le ((mem_normValuationRing _).1 ϖ.2) with h | h
    · exact h
    · exfalso
      apply hϖ.not_isUnit
      have hi : (ϖ : K)⁻¹ ∈ normValuationRing K := by
        rw [mem_normValuationRing, norm_inv, h, inv_one]
      refine IsUnit.of_mul_eq_one (a := ϖ) ⟨_, hi⟩ (Subtype.ext ?_)
      change (ϖ : K) * (ϖ : K)⁻¹ = 1
      exact mul_inv_cancel₀ hϖ0
  have hO : ∀ y : normValuationRing K, y ≠ 0 → ∃ n : ℕ, ‖(y : K)‖ = c ^ n := by
    intro y hy
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hϖ
    refine ⟨n, ?_⟩
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, norm_mul, hunit, one_mul, norm_pow]
  refine ⟨c, hc0, hc1, ⟨ϖ, rfl⟩, fun x hx => ?_⟩
  rcases ValuationSubring.mem_or_inv_mem (normValuationRing K) x with h | h
  · obtain ⟨n, hn⟩ := hO ⟨x, h⟩ (fun e => hx (congrArg Subtype.val e))
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · obtain ⟨n, hn⟩ := hO ⟨x⁻¹, h⟩ (fun e => inv_ne_zero hx (congrArg Subtype.val e))
    refine ⟨-(n : ℤ), ?_⟩
    change ‖x⁻¹‖ = c ^ n at hn
    rw [norm_inv] at hn
    rw [zpow_neg, zpow_natCast, ← hn, inv_inv]

open Classical in
/-- **Step N**: a complete ultrametric normed field whose unit ball is a discrete valuation ring
with finite residue field satisfies Milne's hypothesis of p. 26, for a valuation `ord` whose ring
of integers is the unit ball. PROVED. -/
theorem exists_milneP26 [IsUltrametricDist K] (hK : IsMilneLocalField K) :
    ∃ ord : AddValuation K (WithTop ℤ), MilneP26 K ord ∧ ordRing ord = normValuationRing K := by
  obtain ⟨c, hc0, hc1, ⟨π, hπ⟩, hrep⟩ := exists_zpow_of_isMilneLocalField hK
  have hinj : ∀ a b : ℤ, c ^ a = c ^ b → a = b := fun a b h =>
    zpow_right_injective₀ hc0 hc1.ne h
  let f : K → WithTop ℤ := fun x => if hx : x = 0 then ⊤ else ((Classical.choose (hrep x hx) : ℤ) :
    WithTop ℤ)
  have hf : ∀ x : K, x ≠ 0 → ∀ m : ℤ, ‖x‖ = c ^ m → f x = m := by
    intro x hx m hm
    simp only [f, hx, ↓reduceDIte, WithTop.coe_inj]
    exact hinj _ _ ((Classical.choose_spec (hrep x hx)).symm.trans hm)
  have hf0 : f 0 = ⊤ := by simp [f]
  have hfn : ∀ (x : K) (n : ℤ), f x = n → ‖x‖ = c ^ n := by
    intro x n h
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hf0] at h
      exact absurd h WithTop.top_ne_coe
    · obtain ⟨m, hm⟩ := hrep x hx
      rw [hf x hx m hm, WithTop.coe_inj] at h
      rw [hm, h]
  have hle : ∀ (x : K) (n : ℤ), (n : WithTop ℤ) ≤ f x ↔ ‖x‖ ≤ c ^ n := by
    intro x n
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hf0, norm_zero]
      exact ⟨fun _ => (zpow_pos hc0 n).le, fun _ => le_top⟩
    · obtain ⟨m, hm⟩ := hrep x hx
      rw [hf x hx m hm, WithTop.coe_le_coe, hm, zpow_le_zpow_iff_right_of_lt_one₀ hc0 hc1]
  have hlt : ∀ (x : K) (n : ℤ), ‖x‖ < c ^ n → (n : WithTop ℤ) ≤ f x :=
    fun x n h => (hle x n).2 h.le
  let ord : AddValuation K (WithTop ℤ) := AddValuation.of f hf0
    (hf 1 one_ne_zero 0 (by rw [norm_one, zpow_zero]))
    (by
      intro x y
      refine withTop_le_of_forall fun n hn => ?_
      rw [le_min_iff, hle, hle] at hn
      rw [hle]
      exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hn.1 hn.2))
    (by
      intro x y
      rcases eq_or_ne x 0 with rfl | hx
      · rw [zero_mul, hf0, WithTop.top_add]
      rcases eq_or_ne y 0 with rfl | hy
      · rw [mul_zero, hf0, WithTop.add_top]
      obtain ⟨a, ha⟩ := hrep x hx
      obtain ⟨b, hb⟩ := hrep y hy
      rw [hf x hx a ha, hf y hy b hb, hf (x * y) (mul_ne_zero hx hy) (a + b)
        (by rw [norm_mul, ha, hb, zpow_add₀ hc0.ne']), WithTop.coe_add])
  have hord : ∀ x, ord x = f x := fun x => AddValuation.of_apply _
  have hring : ordRing ord = normValuationRing K := by
    ext x
    rw [mem_ordRing, mem_normValuationRing, hord, ← WithTop.coe_zero, hle, zpow_zero]
  refine ⟨ord, ⟨?_, ⟨c, hc0, hc1, fun x n h => hfn x n (by rw [← hord]; exact h)⟩, ?_, ?_, ?_⟩,
    hring⟩
  · -- `ord` is onto `ℤ`
    intro n
    have hπ0 : π ≠ 0 := by
      intro h
      rw [h, norm_zero] at hπ
      exact hc0.ne hπ
    refine ⟨π ^ n, ?_⟩
    rw [hord]
    exact hf _ (zpow_ne_zero n hπ0) n (by rw [norm_zpow, hπ])
  · -- the topology
    intro U
    rw [Metric.isOpen_iff]
    constructor
    · intro h a ha
      obtain ⟨ε, hε, hball⟩ := h a ha
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hc1
      refine ⟨k, fun x hx => hball ?_⟩
      rw [hord, hle, zpow_natCast] at hx
      rw [Metric.mem_ball, dist_eq_norm]
      exact hx.trans_lt hk
    · intro h a ha
      obtain ⟨n, hn⟩ := h a ha
      refine ⟨c ^ n, zpow_pos hc0 n, fun x hx => hn x ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [hord]
      exact hlt _ _ hx
  · -- completeness for `ord`
    intro u hu
    have hcs : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hc1
      obtain ⟨N, hN⟩ := hu k
      refine ⟨N, fun i hi j hj => ?_⟩
      have h := hN i hi j hj
      rw [hord, hle, zpow_natCast] at h
      rw [dist_eq_norm]
      exact h.trans_lt hk
    have hcomp : CompleteSpace K := hK.1
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨L, fun n => ?_⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hL) (c ^ n) (zpow_pos hc0 n)
    refine ⟨N, fun i hi => ?_⟩
    have h := hN i hi
    rw [dist_eq_norm] at h
    rw [hord]
    exact hlt _ _ h
  · -- the residue field
    have tR : ∀ A B : ValuationSubring K, A = B → Finite (IsLocalRing.ResidueField A) →
        Finite (IsLocalRing.ResidueField B) := by
      rintro A B rfl h
      exact h
    exact tR _ _ hring.symm hK.2.2

/-- Under `MilneP26`, the ring of integers `ordRing ord` is the unit ball `{x | ‖x‖ ≤ 1}`. -/
theorem ordRing_eq_of_milneP26 (ord : AddValuation K (WithTop ℤ)) (h : MilneP26 K ord) (x : K) :
    x ∈ ordRing ord ↔ ‖x‖ ≤ 1 := by
  obtain ⟨-, ⟨c, hc0, hc1, hn⟩, -⟩ := h
  rw [mem_ordRing]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [AddValuation.map_zero, norm_zero]
    exact ⟨fun _ => zero_le_one, fun _ => le_top⟩
  · have hne : ord x ≠ ⊤ := fun h => hx ((AddValuation.top_iff ord).1 h)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [hn x m hm.symm, ← hm, ← WithTop.coe_zero, WithTop.coe_le_coe]
    rw [← zpow_zero c, zpow_le_zpow_iff_right_of_lt_one₀ hc0 hc1]

end StepN

/-! ### The printed theorems over Milne's hypothesis -/

/-- **PRINT — Milne ADT, Ch. I, Theorem 2.1 (p. 27)**, cohomology clause, for a nonarchimedean
local field `K` in the sense of p. 26 (`MilneP26`) of characteristic zero and a finite discrete
`G_K`-module `M`: `H^r(G_K, M)` is finite for all `r`. -/
def MilneADT_I_2_1_p26 : Prop :=
  ∀ (K : Type) [NormedField K] [CharZero K] (ord : AddValuation K (WithTop ℤ)), MilneP26 K ord →
    ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
      [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup K) M]
      [Finite M], ∀ r : ℕ, Finite (contCohomology ℤ (Field.absoluteGaloisGroup K) M r)

/-- **PRINT — Milne ADT, Ch. I, Corollary 2.3 (p. 28)**, for a nonarchimedean local field `K` in
the sense of p. 26 of characteristic zero and a finite discrete `G_K`-module `M`, with
`M^D = Hom(M, K^{s×})`, `A^* = Hom(A, ℚ/ℤ)` and `H^r = 0` for `r < 0`:
`H^r(G, M^D) ≅ H^{2−r}(G, M)^*` for `r ≥ 1` and `H^0(G, M^D) ≅ H^2(G, M)^*` (the groups are
isomorphic; the map is not named). -/
def MilneADT_I_2_3_p26 : Prop :=
  ∀ (K : Type) [NormedField K] [CharZero K] (ord : AddValuation K (WithTop ℤ)), MilneP26 K ord →
    ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
      [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup K) M]
      [Finite M],
      letI := CDual.continuousSMul (F := K) (M := M)
      (∀ r : ℕ, 1 ≤ r → Nonempty (Hz K (CDual K M) (r : ℤ) ≃+ PDual (Hz K M (2 - (r : ℤ))))) ∧
        Nonempty (Hz K (CDual K M) 0 ≃+ PDual (Hz K M 2))

/-- **PRINT — Milne ADT, Ch. I, Theorem 2.8 (p. 31)**, for a nonarchimedean local field `K` in the
sense of p. 26 of characteristic zero, with ring of integers `R = ordRing ord`, and a finite
discrete `G_K`-module `M` of order `m`: `[H⁰(G, M)][H²(G, M)]/[H¹(G, M)] = (R : mR)^{-1}`. -/
def MilneADT_I_2_8_p26 : Prop :=
  ∀ (K : Type) [NormedField K] [CharZero K] (ord : AddValuation K (WithTop ℤ)), MilneP26 K ord →
    ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
      [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup K) M]
      [Finite M],
      ((Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup K) M 0) : ℚ) *
          Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup K) M 2)) /
          Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup K) M 1) =
        ((Nat.card (ordRing ord ⧸ Ideal.span {((Nat.card M : ℕ) : ordRing ord)}) : ℚ))⁻¹

/-! ### Adapters to the E20 forms (step N) -/

/-- **Adapter (N)**: E20's Theorem I.2.1 over `IsMilneLocalField` from the p. 26 form. PROVED. -/
theorem milneADT_I_2_1_localField_of_p26 (h : MilneADT_I_2_1_p26) : MilneADT_I_2_1_localField := by
  intro K _ _ _ hK M _ _ _ _ _ _ r
  obtain ⟨ord, hP, -⟩ := exists_milneP26 hK
  exact h K ord hP M r

/-- **Adapter (N)**: E20's Corollary I.2.3 over `IsMilneLocalField` from the p. 26 form. PROVED. -/
theorem milneADT_I_2_3_localField_of_p26 (h : MilneADT_I_2_3_p26) : MilneADT_I_2_3_localField := by
  intro K _ _ _ hK M _ _ _ _ _ _
  obtain ⟨ord, hP, -⟩ := exists_milneP26 hK
  exact h K ord hP M

/-- **Adapter (N)**: E20's Theorem I.2.8 over `IsMilneLocalField` from the p. 26 form; the two
rings of integers coincide. PROVED. -/
theorem milneADT_I_2_8_localField_of_p26 (h : MilneADT_I_2_8_p26) : MilneADT_I_2_8_localField := by
  intro K _ _ _ hK M _ _ _ _ _ _
  obtain ⟨ord, hP, hR⟩ := exists_milneP26 hK
  rw [h K ord hP M]
  have t : ∀ A B : ValuationSubring K, A = B →
      Nat.card (A ⧸ Ideal.span {((Nat.card M : ℕ) : A)}) =
        Nat.card (B ⧸ Ideal.span {((Nat.card M : ℕ) : B)}) := by
    rintro A B rfl
    rfl
  rw [t _ _ hR]

/-! ### The consumed rows and E17's printed forms -/

theorem milneADT_I_2_3_trivial_of_p26 (h : MilneADT_I_2_3_p26) :
    ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial :=
  Ms7E20.milneADT_I_2_3_trivial_of_localField (milneADT_I_2_3_localField_of_p26 h)

theorem milneLocalDimensionTwo_residualBounds_of_p26 (h : MilneADT_I_2_3_p26) :
    ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo :=
  Ms7E20.milneLocalDimensionTwo_residualBounds_of_localField (milneADT_I_2_3_localField_of_p26 h)

theorem milneLocalDimensionTwo_calibrationShape_of_p26 (h : MilneADT_I_2_3_p26) :
    ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo :=
  Ms7E20.milneLocalDimensionTwo_calibrationShape_of_localField (milneADT_I_2_3_localField_of_p26 h)

theorem milneADT_I_2_8_of_p26 (h21 : MilneADT_I_2_1_p26) (h23 : MilneADT_I_2_3_p26)
    (h28 : MilneADT_I_2_8_p26) : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8 :=
  Ms7E20.milneADT_I_2_8_of_localField (milneADT_I_2_1_localField_of_p26 h21)
    (milneADT_I_2_3_localField_of_p26 h23) (milneADT_I_2_8_localField_of_p26 h28)

theorem milneADT_I_2_1_printed_of_p26 (h : MilneADT_I_2_1_p26) : Ms7E17.MilneADT_I_2_1_printed :=
  Ms7E20.milneADT_I_2_1_printed_of_localField (milneADT_I_2_1_localField_of_p26 h)

theorem milneADT_I_2_3_printed_of_p26 (h : MilneADT_I_2_3_p26) : Ms7E17.MilneADT_I_2_3_printed :=
  Ms7E20.milneADT_I_2_3_printed_of_localField (milneADT_I_2_3_localField_of_p26 h)

theorem milneADT_I_2_8_printed_of_p26 (h : MilneADT_I_2_8_p26) : Ms7E17.MilneADT_I_2_8_printed :=
  Ms7E20.milneADT_I_2_8_printed_of_localField (milneADT_I_2_8_localField_of_p26 h)

/-! ### Satisfiability -/

/-- The hypotheses are inhabited: `ℚ_p`, with `|·|_p` (the spectral norm over itself), satisfies
Milne's hypothesis of p. 26. PROVED. -/
theorem exists_milneP26_Qp (p : ℕ) [Fact p.Prime] :
    letI := spectralNorm.normedField ℚ_[p] ℚ_[p]
    ∃ ord : AddValuation ℚ_[p] (WithTop ℤ), MilneP26 ℚ_[p] ord := by
  let _i : NormedField ℚ_[p] := spectralNorm.normedField ℚ_[p] ℚ_[p]
  have := Ms7E20.isUltrametricDist_spectral p ℚ_[p]
  obtain ⟨ord, h, -⟩ := exists_milneP26 (Ms7E20.isMilneLocalField_Qp p)
  exact ⟨ord, h⟩

end ZInQ.Contrib.OneProof.Ms7E24

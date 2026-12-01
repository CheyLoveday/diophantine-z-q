import ZInQKernel.Contrib.OneProof.RC.Limits.Ultralimit

/-!
# The central fibre `t = 0` of matrices over `Λ`: descent and semicontinuity

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4927–4934): "The starting generic kernel has rank one. Indeed, at a known simple zero the
ordinary class is nonzero. Equation (4.5), with its bounded nonzero multiplier, makes the retained
central class nonzero. [...] If the generic kernel of the resulting two-term free complex
vanished, the actual lifted cycle would vanish, contradicting its central value. Semicontinuity
bounds that kernel by the central dimension one."

This file is the commutative algebra of these two sentences, over `Λ = ℤ₂[[t]]` and its central
specialization `ev0 : Λ → ℤ₂`, `t ↦ 0`:

* **`not_smul_bdry_of_central`** (PROVED): if `d0` is injective at `t = 0` and the class `z` is not
  a torsion boundary at `t = 0`, then `s • z` is not a boundary over `Λ` for any `s ≠ 0`. The proof
  peels off powers of `t`: at a boundary relation `t^m s' z = d0 y` with `s'(0) ≠ 0` and `m > 0`,
  the injectivity at `t = 0` makes `y` divisible by `t`;
* **`not_bdry_of_central`** (PROVED): the same over any localization of `Λ` at nonzerodivisors, in
  particular over `Λ_{(2)}` and `Frac Λ`;
* **`rank_central_le_rank_generic`** (PROVED; semicontinuity): the rank of a matrix over `Λ` at
  `t = 0`, over `ℚ₂`, is at most its rank over `Frac Λ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open Matrix PowerSeries
open ZInQ.Manuscript.RC.Limits (Lambda)

/-- **The central specialization** `Λ → ℤ₂`, `t ↦ 0`. Kind: definition. -/
abbrev ev0 : Lambda →+* ℤ_[2] := PowerSeries.constantCoeff

/-- `ℤ₂ → ℚ₂` after the central specialization. Kind: definition. -/
abbrev ev0Q : Lambda →+* ℚ_[2] := (algebraMap ℤ_[2] ℚ_[2]).comp ev0

/-- `Λ` is a domain. Kind: PROVED. -/
instance lambda_isDomain : IsDomain Lambda :=
  inferInstanceAs (IsDomain (PowerSeries ℤ_[2]))

/-- A vector over `Λ` vanishing at `t = 0` is divisible by `t`. Kind: PROVED. -/
theorem exists_X_smul_of_ev0 {n : Type*} (v : n → Lambda) (hv : ∀ i, ev0 (v i) = 0) :
    ∃ w : n → Lambda, v = fun i => X * w i := by
  have h : ∀ i, ∃ w, v i = X * w := fun i => (X_dvd_iff.2 (hv i))
  choose w hw using h
  exact ⟨w, funext hw⟩

/-- A nonzero element of `Λ` is `t^m s'` with `s'(0) ≠ 0`. Kind: PROVED. -/
theorem exists_X_pow_mul {s : Lambda} (hs : s ≠ 0) :
    ∃ (m : ℕ) (s' : Lambda), s = X ^ m * s' ∧ ev0 s' ≠ 0 :=
  ⟨s.order.toNat, s.divXPowOrder, X_pow_order_mul_divXPowOrder.symm,
    fun h => hs (constantCoeff_divXPowOrder_eq_zero_iff.1 h)⟩

/-- Specialization of a matrix-vector product. Kind: PROVED. -/
theorem ev0_mulVec {m n : Type*} [Fintype n] (M : Matrix m n Lambda) (v : n → Lambda) :
    ev0 ∘ (M *ᵥ v) = M.map ev0 *ᵥ (ev0 ∘ v) := by
  funext i
  exact RingHom.map_mulVec ev0 M v i

section Descent

variable {a0 a1 : ℕ} (d0 : Matrix (Fin a1) (Fin a0) Lambda) (z : Fin a1 → Lambda)

/-- **`H⁰` vanishes at the central fibre**: `d0` is injective at `t = 0`. Kind: definition. -/
def CentralH0Zero : Prop := ∀ y : Fin a0 → ℤ_[2], d0.map ev0 *ᵥ y = 0 → y = 0

/-- **The class is not a torsion boundary at the central fibre**: no nonzero multiple of `z(0)`
is a boundary of `d0(0)` over `ℤ₂`. Kind: definition. -/
def CentralClassNonTorsion : Prop :=
  ∀ (a : ℤ_[2]) (y : Fin a0 → ℤ_[2]), a ≠ 0 → a • (ev0 ∘ z) ≠ d0.map ev0 *ᵥ y

variable {d0 z}

/-- The descent step: `t^m s' z` is not a boundary when `s'(0) ≠ 0`. Kind: PROVED. -/
theorem not_bdry_X_pow (h0 : CentralH0Zero d0) (h1 : CentralClassNonTorsion d0 z)
    {s' : Lambda} (hs' : ev0 s' ≠ 0) :
    ∀ (m : ℕ) (y : Fin a0 → Lambda), (fun i => X ^ m * s' * z i) ≠ d0 *ᵥ y := by
  intro m
  induction m with
  | zero =>
    intro y hy
    have e := congrArg (fun v => ev0 ∘ v) hy
    simp only [ev0_mulVec] at e
    apply h1 (ev0 s') (ev0 ∘ y) hs'
    rw [← e]
    funext i
    simp
  | succ m ih =>
    intro y hy
    have e := congrArg (fun v => ev0 ∘ v) hy
    simp only [ev0_mulVec] at e
    have hz : ev0 ∘ y = 0 := by
      apply h0
      rw [← e]
      funext i
      simp [pow_succ]
    obtain ⟨w, rfl⟩ := exists_X_smul_of_ev0 y (fun i => congrFun hz i)
    apply ih w
    funext i
    have hi := congrFun hy i
    have hX : (X : Lambda) ≠ 0 := X_ne_zero
    apply mul_left_cancel₀ hX
    have e1 : X * (X ^ m * s' * z i) = X ^ (m + 1) * s' * z i := by ring
    rw [e1, hi]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **No nonzero multiple of the class is a boundary over `Λ`** (tex 4927–4930), from the central
fibre: `H⁰ = 0` there and the class is not torsion there. Kind: PROVED. -/
theorem not_smul_bdry_of_central (h0 : CentralH0Zero d0) (h1 : CentralClassNonTorsion d0 z)
    {s : Lambda} (hs : s ≠ 0) (y : Fin a0 → Lambda) : (fun i => s * z i) ≠ d0 *ᵥ y := by
  obtain ⟨m, s', rfl, hs'⟩ := exists_X_pow_mul hs
  exact not_bdry_X_pow h0 h1 hs' m y

/-- **The class is not a boundary over a localization of `Λ`** (tex 4927–4930), e.g. over
`Λ_{(2)}`: clear denominators and apply `not_smul_bdry_of_central`. Kind: PROVED. -/
theorem not_bdry_of_central {R : Type*} [CommRing R] [Algebra Lambda R] (M : Submonoid Lambda)
    [IsLocalization M R] (hM : M ≤ nonZeroDivisors Lambda)
    (h0 : CentralH0Zero d0) (h1 : CentralClassNonTorsion d0 z) (y : Fin a0 → R) :
    (algebraMap Lambda R) ∘ z ≠ d0.map (algebraMap Lambda R) *ᵥ y := by
  intro hy
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples M Finset.univ y
  have hb' : ∀ i, ∃ y' : Lambda, algebraMap Lambda R y' = (b : Lambda) • y i :=
    fun i => hb i (Finset.mem_univ i)
  choose y' hy' using hb'
  have hinj : Function.Injective (algebraMap Lambda R) := IsLocalization.injective R hM
  have hb0 : (b : Lambda) ≠ 0 := nonZeroDivisors.ne_zero (hM b.2)
  apply not_smul_bdry_of_central h0 h1 hb0 y'
  funext i
  apply hinj
  have hi := congrFun hy i
  rw [map_mul, show algebraMap Lambda R (z i) = ((algebraMap Lambda R) ∘ z) i from rfl, hi]
  rw [RingHom.map_mulVec]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.map_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hy' j, Algebra.smul_def]
  ring

end Descent

section OverQ

/-- The two central specializations: `ev0Q = (ℤ₂ → ℚ₂) ∘ ev0` on matrices. Kind: PROVED. -/
theorem map_ev0Q {m n : Type*} (M : Matrix m n Lambda) :
    M.map ev0Q = (M.map ev0).map (algebraMap ℤ_[2] ℚ_[2]) := by
  ext i j
  rfl

variable {a0 a1 : ℕ} (d0 : Matrix (Fin a1) (Fin a0) Lambda) (z : Fin a1 → Lambda)

/-- **`H⁰` of the central fibre over `ℚ₂` vanishes**: `d0(0)` is injective over `ℚ₂`.
Kind: definition. -/
def CentralH0ZeroQ : Prop := ∀ y : Fin a0 → ℚ_[2], d0.map ev0Q *ᵥ y = 0 → y = 0

/-- **The central class over `ℚ₂` is not a boundary.** Kind: definition. -/
def CentralClassNonzeroQ : Prop := ∀ y : Fin a0 → ℚ_[2], ev0Q ∘ z ≠ d0.map ev0Q *ᵥ y

variable {d0 z}

/-- Over `ℚ₂` implies over `ℤ₂` for `H⁰`. Kind: PROVED. -/
theorem CentralH0ZeroQ.toZ (h : CentralH0ZeroQ d0) : CentralH0Zero d0 := by
  intro y hy
  have hinj : Function.Injective (algebraMap ℤ_[2] ℚ_[2]) := FaithfulSMul.algebraMap_injective _ _
  have hy' : d0.map ev0Q *ᵥ ((algebraMap ℤ_[2] ℚ_[2]) ∘ y) = 0 := by
    funext i
    have := congrArg (algebraMap ℤ_[2] ℚ_[2]) (congrFun hy i)
    rw [Pi.zero_apply, map_zero, RingHom.map_mulVec] at this
    rw [map_ev0Q, Pi.zero_apply]
    exact this
  funext i
  exact hinj (by simpa using congrFun (h _ hy') i)

/-- Over `ℚ₂` implies over `ℤ₂` for the class. Kind: PROVED. -/
theorem CentralClassNonzeroQ.toZ (h : CentralClassNonzeroQ d0 z) :
    CentralClassNonTorsion d0 z := by
  intro a y ha hy
  have ha' : (algebraMap ℤ_[2] ℚ_[2]) a ≠ 0 := by
    intro h0
    exact ha ((injective_iff_map_eq_zero _).1 (FaithfulSMul.algebraMap_injective _ _) _ h0)
  apply h (((algebraMap ℤ_[2] ℚ_[2]) a)⁻¹ • ((algebraMap ℤ_[2] ℚ_[2]) ∘ y))
  rw [Matrix.mulVec_smul, map_ev0Q]
  funext i
  have := congrArg (algebraMap ℤ_[2] ℚ_[2]) (congrFun hy i)
  rw [RingHom.map_mulVec] at this
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
  rw [← this, map_mul, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
  rfl

end OverQ

section Semicontinuity

/-- `Frac Λ`. -/
abbrev FracL : Type := FractionRing Lambda

variable {m : Type*} [Fintype m]

omit [Fintype m] in
/-- If the specializations at `t = 0` of finitely many vectors over `Λ` are linearly independent
over `ℚ₂`, a vanishing `Λ`-combination of the vectors has all coefficients divisible by every
power of `t`. Kind: PROVED. -/
theorem X_pow_dvd_of_combination {κ : Type*} [Fintype κ] (c : κ → m → Lambda)
    (hc : LinearIndependent ℚ_[2] fun j => ev0Q ∘ c j) (g : κ → Lambda)
    (hg : ∑ j, g j • c j = 0) : ∀ (k : ℕ) (j : κ), X ^ k ∣ g j := by
  intro k
  induction k generalizing g with
  | zero => exact fun j => by simp
  | succ k ih =>
    intro j0
    have hk := ih g hg
    choose h hh using hk
    have hX : (X : Lambda) ^ k ≠ 0 := pow_ne_zero _ X_ne_zero
    have hsum : ∑ j, h j • c j = 0 := by
      funext i
      have e := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hh] at e ⊢
      apply mul_left_cancel₀ hX
      rw [mul_zero, ← e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h0 : ∀ j, ev0Q (h j) = 0 := by
      have := (Fintype.linearIndependent_iff.1 hc) (fun j => ev0Q (h j)) (by
        funext i
        have e := congrArg ev0Q (congrFun hsum i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum,
          map_mul, map_zero] at e
        simpa [Finset.sum_apply] using e)
      exact this
    have h0' : ev0 (h j0) = 0 := by
      have := h0 j0
      simp only [ev0Q, RingHom.coe_comp, Function.comp_apply] at this
      exact (injective_iff_map_eq_zero (algebraMap ℤ_[2] ℚ_[2])).1
        (FaithfulSMul.algebraMap_injective _ _) _ this
    obtain ⟨q, hq⟩ := X_dvd_iff.2 h0'
    exact ⟨q, by rw [hh j0, hq]; ring⟩

omit [Fintype m] in
/-- **Linear independence at the central fibre gives generic linear independence.**
Kind: PROVED. -/
theorem linearIndependent_generic_of_central {κ : Type*} [Fintype κ] (c : κ → m → Lambda)
    (hc : LinearIndependent ℚ_[2] fun j => ev0Q ∘ c j) :
    LinearIndependent FracL fun j => (algebraMap Lambda FracL) ∘ c j := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j0
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Lambda)
    Finset.univ g
  have hb' : ∀ j, ∃ g' : Lambda, algebraMap Lambda FracL g' = (b : Lambda) • g j :=
    fun j => hb j (Finset.mem_univ j)
  choose g' hg' using hb'
  have hinj : Function.Injective (algebraMap Lambda FracL) := IsFractionRing.injective _ _
  have hsum : ∑ j, g' j • c j = 0 := by
    funext i
    apply hinj
    have e := congrArg (fun v => (b : Lambda) • v i) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, smul_zero,
      Finset.smul_sum, Function.comp_apply] at e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum, map_mul,
      map_zero]
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg' j, Algebra.smul_def, Algebra.smul_def]
    ring
  have hz : g' j0 = 0 := PowerSeries.ext fun k => by
    rw [map_zero]
    have hd := X_pow_dvd_of_combination c hc g' hsum (k + 1) j0
    exact (X_pow_dvd_iff.1 hd) k (Nat.lt_succ_self k)
  have hb0 : algebraMap Lambda FracL (b : Lambda) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have := hg' j0
  rw [hz, map_zero, Algebra.smul_def] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hb0

/-- **Semicontinuity of rank** (tex 4933–4934): the rank over `ℚ₂` of a matrix over `Λ` at the
central fibre `t = 0` is at most its rank over `Frac Λ`. Kind: PROVED. -/
theorem rank_central_le_rank_generic {n : Type*} [Fintype n] (A : Matrix m n Lambda) :
    (A.map ev0Q).rank ≤ (A.map (algebraMap Lambda FracL)).rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ_[2] (A.map ev0Q).col
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, ← hspan,
    finrank_span_eq_card hli]
  have hli' : LinearIndependent FracL fun j => (algebraMap Lambda FracL) ∘ A.col (a j) :=
    linearIndependent_generic_of_central (fun j => A.col (a j)) hli
  have hle : Submodule.span FracL (Set.range fun j => (algebraMap Lambda FracL) ∘ A.col (a j)) ≤
      Submodule.span FracL (Set.range (A.map (algebraMap Lambda FracL)).col) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨a j, rfl⟩
  rw [← finrank_span_eq_card hli']
  exact Submodule.finrank_mono hle

end Semicontinuity

end ZInQ.Contrib.OneProof.Ms3Eq35

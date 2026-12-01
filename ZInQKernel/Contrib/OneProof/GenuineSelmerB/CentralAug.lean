import ZInQKernel.Contrib.CloudB3RC53.Torsion.Exists

/-!
# The central fibre: rank arithmetic and an exact augmentation

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376), the central step
(tex 4350–4352): "Full Selmer corank one gives central dimensions `(1,1)` in degrees one and two
and zero in every other degree."

For a four-term complex `C⁰ → C¹ → C² → C³` of finite free modules over a field `K` the
cohomology dimensions are `dim Hⁱ = rⁱ − rank dⁱ − rank dⁱ⁻¹`. Central dimensions `(0,1,1,0)`
are therefore the four rank equations of `CentralRanks`. This file proves:

* `finrank_ker_add_rank`, `rank_add_rank_le_of_mul_eq_zero`: rank–nullity for matrices, and
  `rank d⁰ + rank d¹ ≤ r¹` when `d¹ d⁰ = 0`;
* `exists_vecMul_eq_of_forall_dotProduct_eq_zero`: a functional vanishing on `ker M` is a row
  combination of `M`;
* `exists_cycle_not_boundary`, `exists_closed_not_coboundary`: with central dimensions
  `(0,1,1,0)` there are a cycle `z̄` which is not a boundary and a closed functional `λ̄` which is
  not a coboundary;
* **`aug_isExact_of_centralRanks`**: for such `z̄`, `λ̄` the augmented complex
  `C⁰ ⊕ K --(d⁰, z̄)--> C¹ --d¹--> C² --(d², λ̄)--> C³ ⊕ K` is exact.

Kinds: definitions and PROVED.
-/

namespace ZInQ.Contrib.OneProof.GenuineSelmerB

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion

section Rank

variable {K : Type*} [Field K] {m n p : Type*} [Fintype n]

/-- **Rank–nullity for a matrix.** PROVED. -/
theorem finrank_ker_add_rank (M : Matrix m n K) :
    Module.finrank K (LinearMap.ker M.mulVecLin) + M.rank = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [Matrix.rank]
  omega

/-- A matrix with trivial kernel has full column rank. PROVED. -/
theorem rank_eq_card_of_injective (M : Matrix m n K) (h : ∀ x, M *ᵥ x = 0 → x = 0) :
    M.rank = Fintype.card n := by
  have hk : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact h x hx
  have := finrank_ker_add_rank M
  rw [hk, finrank_bot] at this
  omega

/-- A matrix of full column rank has trivial kernel. PROVED. -/
theorem eq_zero_of_rank_eq_card (M : Matrix m n K) (h : M.rank = Fintype.card n) (x : n → K)
    (hx : M *ᵥ x = 0) : x = 0 := by
  have := finrank_ker_add_rank M
  have hk : LinearMap.ker M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hx' : x ∈ LinearMap.ker M.mulVecLin := hx
  rw [hk] at hx'
  exact hx'

/-- A matrix of full row rank is surjective. PROVED. -/
theorem exists_mulVec_eq_of_rank_eq_card [Fintype m] (M : Matrix m n K) (h : M.rank = Fintype.card m)
    (y : m → K) : ∃ x, M *ᵥ x = y := by
  have hr : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, ← h, Matrix.rank]
  have hy : y ∈ LinearMap.range M.mulVecLin := by rw [hr]; trivial
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

/-- **`rank d⁰ + rank d¹ ≤ r¹` when `d¹ d⁰ = 0`.** PROVED. -/
theorem rank_add_rank_le_of_mul_eq_zero [Fintype m] (N : Matrix p n K) (M : Matrix n m K) (h : N * M = 0) :
    M.rank + N.rank ≤ Fintype.card n := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change N *ᵥ (M *ᵥ x) = 0
    rw [mulVec_mulVec, h, zero_mulVec]
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_ker_add_rank N
  have h3 : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
  omega

/-- **Vectors of `ker N` modulo `im M`**: if `N M = 0` and `rank M + rank N < r`, some cycle is not
a boundary. PROVED. -/
theorem exists_cycle_not_boundary [Fintype m] (N : Matrix p n K) (M : Matrix n m K) (h : N * M = 0)
    (hr : M.rank + N.rank < Fintype.card n) :
    ∃ z : n → K, N *ᵥ z = 0 ∧ ∀ w, M *ᵥ w ≠ z := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change N *ᵥ (M *ᵥ x) = 0
    rw [mulVec_mulVec, h, zero_mulVec]
  have h2 := finrank_ker_add_rank N
  have hlt : LinearMap.range M.mulVecLin < LinearMap.ker N.mulVecLin := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h3 := congrArg (fun S : Submodule K (n → K) => Module.finrank K S) heq
    have h4 : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
    omega
  obtain ⟨z, hz, hz'⟩ := IsConcreteLE.exists_of_lt hlt
  exact ⟨z, hz, fun w hw => hz' ⟨w, hw⟩⟩

/-- Two nested subspaces of the same dimension coincide (the inclusion used below). PROVED. -/
theorem mem_of_le_of_finrank_le {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {S T : Submodule K V} (hle : S ≤ T)
    (hr : Module.finrank K T ≤ Module.finrank K S) {v : V} (hv : v ∈ T) : v ∈ S := by
  have := Submodule.eq_of_le_of_finrank_le hle hr
  rw [this]
  exact hv

/-- **A functional vanishing on `ker M` is a row combination of `M`.** PROVED. -/
theorem exists_vecMul_eq_of_forall_dotProduct_eq_zero [Fintype m] (M : Matrix m n K) (lam : n → K)
    (h : ∀ y, M *ᵥ y = 0 → lam ⬝ᵥ y = 0) : ∃ μ : m → K, μ ᵥ* M = lam := by
  classical
  set M' : Matrix (m ⊕ Unit) n K := fromRows M (replicateRow Unit lam) with hM'
  have hker : LinearMap.ker M'.mulVecLin = LinearMap.ker M.mulVecLin := by
    ext y
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro hy
      funext i
      have := congrFun hy (Sum.inl i)
      simpa [M', fromRows_mulVec] using this
    · intro hy
      funext i
      rcases i with i | i
      · simpa [M', fromRows_mulVec] using congrFun hy i
      · have := h y hy
        simp only [M', fromRows_mulVec, Sum.elim_inr, Pi.zero_apply]
        exact this
  have hrank : M'.rank = M.rank := by
    have h1 := finrank_ker_add_rank M'
    have h2 := finrank_ker_add_rank M
    rw [hker] at h1
    omega
  have hrankT : M'ᵀ.rank = Mᵀ.rank := by rw [rank_transpose, rank_transpose, hrank]
  have hle : LinearMap.range Mᵀ.mulVecLin ≤ LinearMap.range M'ᵀ.mulVecLin := by
    rintro _ ⟨μ, rfl⟩
    refine ⟨Sum.elim μ 0, ?_⟩
    funext j
    simp [M']
  have hmem : lam ∈ LinearMap.range M'ᵀ.mulVecLin := by
    refine ⟨Sum.elim 0 1, ?_⟩
    funext j
    simp [M', vecMul, dotProduct]
  have hmem' := mem_of_le_of_finrank_le hle (by rw [← Matrix.rank, ← Matrix.rank, hrankT]) hmem
  obtain ⟨μ, hμ⟩ := hmem'
  refine ⟨μ, ?_⟩
  rw [← hμ]
  change μ ᵥ* M = Mᵀ *ᵥ μ
  rw [mulVec_transpose]

end Rank

/-! ### Central dimensions `(0,1,1,0)` -/

section Central

variable {K : Type*} [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **Central dimensions `(0,1,1,0)`** of a four-term complex over a field, in rank form
(`dim Hⁱ = rⁱ − rank dⁱ − rank dⁱ⁻¹`; tex 4350–4352). Definition. -/
structure CentralRanks (C : FourCx K ι0 ι1 ι2 ι3) : Prop where
  /-- `H⁰ = 0` -/
  h0 : C.d0.rank = Fintype.card ι0
  /-- `dim H¹ = 1` -/
  h1 : C.d0.rank + C.d1.rank + 1 = Fintype.card ι1
  /-- `dim H² = 1` -/
  h2 : C.d1.rank + C.d2.rank + 1 = Fintype.card ι2
  /-- `H³ = 0` -/
  h3 : C.d2.rank = Fintype.card ι3

variable {C : FourCx K ι0 ι1 ι2 ι3}

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- A cycle that is not a boundary exists. PROVED. -/
theorem CentralRanks.exists_cycle (hC : CentralRanks C) :
    ∃ z : ι1 → K, C.d1 *ᵥ z = 0 ∧ ∀ w, C.d0 *ᵥ w ≠ z :=
  exists_cycle_not_boundary C.d1 C.d0 C.d10 (by have := hC.h1; omega)

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- A closed functional that is not a coboundary exists. PROVED. -/
theorem CentralRanks.exists_closed (hC : CentralRanks C) :
    ∃ lam : ι2 → K, lam ᵥ* C.d1 = 0 ∧ ∀ μ, μ ᵥ* C.d2 ≠ lam := by
  have h21 : C.d1ᵀ * C.d2ᵀ = 0 := by rw [← transpose_mul, C.d21, transpose_zero]
  obtain ⟨lam, hl, hl'⟩ := exists_cycle_not_boundary C.d1ᵀ C.d2ᵀ h21
    (by rw [rank_transpose, rank_transpose]; have := hC.h2; omega)
  refine ⟨lam, ?_, fun μ hμ => hl' μ ?_⟩
  · rw [← mulVec_transpose]; exact hl
  · rw [mulVec_transpose]; exact hμ

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- The augmented differential in degree zero. PROVED. -/
theorem aug_d0_mulVec (z : ι1 → K) (lam : ι2 → K) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C.d1 = 0) (x : ι0 ⊕ Unit → K) :
    (C.aug z lam hz hlam).d0 *ᵥ x = C.d0 *ᵥ (x ∘ Sum.inl) + x (Sum.inr ()) • z := by
  funext i
  simp [FourCx.aug, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- The augmented differential in degree two. PROVED. -/
theorem aug_d2_mulVec (z : ι1 → K) (lam : ι2 → K) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C.d1 = 0) (y : ι2 → K) :
    (C.aug z lam hz hlam).d2 *ᵥ y = Sum.elim (C.d2 *ᵥ y) (fun _ => lam ⬝ᵥ y) := by
  funext i
  rcases i with i | i
  · simp [FourCx.aug, mulVec, dotProduct]
  · simp [FourCx.aug, mulVec, dotProduct]

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **The augmented central complex is exact** (tex 3877–3892, 4350–4352): with central dimensions
`(0,1,1,0)`, a cycle `z̄` that is not a boundary and a closed functional `λ̄` that is not a
coboundary, `C⁰ ⊕ K --(d⁰, z̄)--> C¹ --d¹--> C² --(d², λ̄)--> C³ ⊕ K` is exact. PROVED. -/
theorem aug_isExact_of_centralRanks (hC : CentralRanks C) {z : ι1 → K} {lam : ι2 → K}
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (hzb : ∀ w, C.d0 *ᵥ w ≠ z)
    (hlb : ∀ μ, μ ᵥ* C.d2 ≠ lam) : (C.aug z lam hz hlam).IsExact := by
  classical
  -- degree zero: `(d⁰, z̄)` is injective
  have hinj : ∀ x, (C.aug z lam hz hlam).d0 *ᵥ x = 0 → x = 0 := by
    intro x hx
    rw [aug_d0_mulVec] at hx
    have hc : x (Sum.inr ()) = 0 := by
      by_contra hc
      apply hzb (-(x (Sum.inr ()))⁻¹ • (x ∘ Sum.inl))
      rw [mulVec_smul]
      have : C.d0 *ᵥ (x ∘ Sum.inl) = -(x (Sum.inr ()) • z) := eq_neg_of_add_eq_zero_left hx
      rw [this, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hc]
      simp
    rw [hc, zero_smul, add_zero] at hx
    have h0 := eq_zero_of_rank_eq_card C.d0 hC.h0 _ hx
    funext i
    rcases i with i | i
    · exact congrFun h0 i
    · exact hc
  -- degree three: `(d², λ̄)` is surjective
  have hy0 : ∃ y0, C.d2 *ᵥ y0 = 0 ∧ lam ⬝ᵥ y0 ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    obtain ⟨μ, hμ⟩ := exists_vecMul_eq_of_forall_dotProduct_eq_zero C.d2 lam hno
    exact hlb μ hμ
  obtain ⟨y0, hy0, hly0⟩ := hy0
  have hsurj : ∀ u, ∃ y, (C.aug z lam hz hlam).d2 *ᵥ y = u := by
    intro u
    obtain ⟨y1, hy1⟩ := exists_mulVec_eq_of_rank_eq_card C.d2 hC.h3 (u ∘ Sum.inl)
    refine ⟨y1 + ((u (Sum.inr ()) - lam ⬝ᵥ y1) / (lam ⬝ᵥ y0)) • y0, ?_⟩
    rw [aug_d2_mulVec]
    funext i
    rcases i with i | i
    · simp [mulVec_add, mulVec_smul, hy0, hy1]
    · simp only [Sum.elim_inr, dotProduct_add, dotProduct_smul, smul_eq_mul]
      field_simp
      ring
  have hrank3 : (C.aug z lam hz hlam).d2.rank = Fintype.card (ι3 ⊕ Unit) := by
    rw [Matrix.rank]
    have : LinearMap.range (C.aug z lam hz hlam).d2.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro u
      obtain ⟨y, hy⟩ := hsurj u
      exact ⟨y, hy⟩
    rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hrank0 := rank_eq_card_of_injective _ hinj
  refine ⟨hinj, ?_, ?_, hsurj⟩
  · -- degree one: `ker d¹ = im (d⁰, z̄)`
    intro y hy
    have hle : LinearMap.range (C.aug z lam hz hlam).d0.mulVecLin ≤
        LinearMap.ker C.d1.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      change C.d1 *ᵥ ((C.aug z lam hz hlam).d0 *ᵥ x) = 0
      rw [mulVec_mulVec]
      exact (congrArg (· *ᵥ x) (C.aug z lam hz hlam).d10).trans (zero_mulVec x)
    have h1 := finrank_ker_add_rank C.d1
    have hmem := mem_of_le_of_finrank_le hle (by
      rw [← Matrix.rank, hrank0, Fintype.card_sum, Fintype.card_unit]
      have := hC.h1; have := hC.h0; omega) (show y ∈ LinearMap.ker C.d1.mulVecLin from hy)
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, hx⟩
  · -- degree two: `ker (d², λ̄) = im d¹`
    intro y hy
    have hle : LinearMap.range C.d1.mulVecLin ≤
        LinearMap.ker (C.aug z lam hz hlam).d2.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      change (C.aug z lam hz hlam).d2 *ᵥ (C.d1 *ᵥ x) = 0
      rw [mulVec_mulVec]
      exact (congrArg (· *ᵥ x) (C.aug z lam hz hlam).d21).trans (zero_mulVec x)
    have h2 := finrank_ker_add_rank (C.aug z lam hz hlam).d2
    rw [hrank3, Fintype.card_sum, Fintype.card_unit] at h2
    have hmem := mem_of_le_of_finrank_le hle (by
      rw [← Matrix.rank]; have := hC.h2; have := hC.h3; omega)
      (show y ∈ LinearMap.ker (C.aug z lam hz hlam).d2.mulVecLin from hy)
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, hx⟩

/-! ### Central dimensions from a comparison with a complex of known cohomology -/

/-- The matrix cohomology of `C⁰ → C¹ → C² → C³` in degree one, `ker d¹ / im d⁰`. -/
abbrev matH1 (C : FourCx K ι0 ι1 ι2 ι3) : Type _ :=
  LinearMap.ker C.d1.mulVecLin ⧸
    (LinearMap.range C.d0.mulVecLin).comap (LinearMap.ker C.d1.mulVecLin).subtype

/-- The matrix cohomology in degree two, `ker d² / im d¹`. -/
abbrev matH2 (C : FourCx K ι0 ι1 ι2 ι3) : Type _ :=
  LinearMap.ker C.d2.mulVecLin ⧸
    (LinearMap.range C.d1.mulVecLin).comap (LinearMap.ker C.d2.mulVecLin).subtype

/-- The matrix cohomology in degree three, `C³ / im d²`. -/
abbrev matH3 (C : FourCx K ι0 ι1 ι2 ι3) : Type _ :=
  (ι3 → K) ⧸ LinearMap.range C.d2.mulVecLin

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- `dim (ker dⁱ / im dⁱ⁻¹) + rank dⁱ⁻¹ + rank dⁱ = rⁱ`. PROVED. -/
theorem finrank_quot_add {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (N : Matrix γ β K) (M : Matrix β α K) (h : N * M = 0) :
    Module.finrank K (LinearMap.ker N.mulVecLin ⧸
        (LinearMap.range M.mulVecLin).comap (LinearMap.ker N.mulVecLin).subtype) +
      M.rank + N.rank = Fintype.card β := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change N *ᵥ (M *ᵥ x) = 0
    rw [mulVec_mulVec, h, zero_mulVec]
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range M.mulVecLin).comap (LinearMap.ker N.mulVecLin).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hq
  have hk := finrank_ker_add_rank N
  have hr : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
  omega

/-- **The central comparison** (Lemma 8.8, map `i`; tex 3952–3974): a complex `K₀` of
`K`-vector spaces (in the use, the ordinary rational Kummer complex `C_K ⊗ ℚ₂`) whose cohomology
has dimensions `(0,1,1,0)` in degrees `0, …, 3` (full Selmer corank one, including a divisible part
of `Ш`; tex 4350–4352), and isomorphisms `Hⁱ(K₀) ≃ Hⁱ(C)` with the matrix cohomology of `C` in
these degrees (the quasi-isomorphism `i : K₀ → R₀`, read in cohomology). Definition. -/
structure CentralKummerDims (C : FourCx K ι0 ι1 ι2 ι3)
    (K₀ : CochainComplex (ModuleCat.{0} K) ℤ) : Prop where
  /-- `H⁰(K₀) = 0` -/
  dim0 : Module.finrank K (K₀.homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank K (K₀.homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank K (K₀.homology 2) = 1
  /-- `H³(K₀) = 0` -/
  dim3 : Module.finrank K (K₀.homology 3) = 0
  /-- `i` in degree `0` -/
  qi0 : Nonempty (K₀.homology 0 ≃ₗ[K] LinearMap.ker C.d0.mulVecLin)
  /-- `i` in degree `1` -/
  qi1 : Nonempty (K₀.homology 1 ≃ₗ[K] matH1 C)
  /-- `i` in degree `2` -/
  qi2 : Nonempty (K₀.homology 2 ≃ₗ[K] matH2 C)
  /-- `i` in degree `3` -/
  qi3 : Nonempty (K₀.homology 3 ≃ₗ[K] matH3 C)

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **Central dimensions from the comparison with `K₀`** (tex 3952–3974, 4350–4352). PROVED. -/
theorem centralRanks_of_kummer {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
    (h : CentralKummerDims C K₀) : CentralRanks C := by
  obtain ⟨e0⟩ := h.qi0
  obtain ⟨e1⟩ := h.qi1
  obtain ⟨e2⟩ := h.qi2
  obtain ⟨e3⟩ := h.qi3
  have f0 := e0.finrank_eq
  have f1 := e1.finrank_eq
  have f2 := e2.finrank_eq
  have f3 := e3.finrank_eq
  rw [h.dim0] at f0
  rw [h.dim1] at f1
  rw [h.dim2] at f2
  rw [h.dim3] at f3
  dsimp only [matH1, matH2, matH3] at f1 f2 f3
  have k0 := finrank_ker_add_rank C.d0
  have q1 := finrank_quot_add C.d1 C.d0 C.d10
  have q2 := finrank_quot_add C.d2 C.d1 C.d21
  have q3 := Submodule.finrank_quotient_add_finrank (LinearMap.range C.d2.mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card] at q3
  have r2 : C.d2.rank = Module.finrank K (LinearMap.range C.d2.mulVecLin) := rfl
  have r0 := rank_le_card_width C.d0
  refine ⟨by omega, by omega, ?_, by omega⟩
  have := rank_le_card_height C.d2
  omega

end Central

end ZInQ.Contrib.OneProof.GenuineSelmerB

import ZInQKernel.Contrib.CloudB3RC53.Torsion.Exists

/-!
# Lifting central cycles when the generic and central ranks agree

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4353–4364): "In the second case
the generic and central dimensions agree in every degree. Hence no disk with `r > 0` occurs."

Over a local domain `A` with fraction field `F` and a surjective residue map `ρ : A → k` killing
the maximal ideal, let `M` be an integral matrix whose generic rank is at most its central rank
(no disk `[A --t^r--> A]` with `r > 0` at `M`). Then every central solution of `M̄ x̄ = 0` lifts to
an integral solution of `M x = 0` (`exists_lift_of_mulVec_eq_zero`), and dually every central
closed functional lifts (`exists_lift_of_vecMul_eq_zero`).

Proof: choose columns `a : κ → q` of `M̄` forming a basis of its column space; a left inverse of
`M̄ ∘ a` over `k` lifts to `A` and is corrected by the inverse of a matrix reducing to `1`
(a unit, `A` being local) to an integral left inverse `G` of `M ∘ a`. Generically the columns
`a` span the column space of `M` (the generic rank is at most `#κ`), so `(M ∘ a) G M = M`. A lift
`x₀` of `x̄` is then corrected to `x₀ − E G M x₀`, a solution reducing to `x̄`.

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.GenuineSelmerB

open Matrix

section Lift

variable {A F k : Type*} [CommRing A] [IsLocalRing A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Field k]

/-- A square matrix over a field equals its product with `X` when `X` fixes every column. -/
theorem mul_eq_self_of_mulVec {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m m K) (Y : Matrix m n K)
    (h : ∀ v, X *ᵥ (Y *ᵥ v) = Y *ᵥ v) : X * Y = Y := by
  apply toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [toLin'_mul]
  exact h v

/-- **An integral matrix reducing to the identity is invertible** over a local ring. PROVED. -/
theorem isUnit_det_of_map_eq_one' (ρ : A →+* k) (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0)
    {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m A} (h : U.map ρ = 1) :
    IsUnit U.det := by
  by_contra hU
  have h0 : ρ U.det = 0 := hρ _ ((IsLocalRing.mem_maximalIdeal _).mpr hU)
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, det_one] at h0
  exact one_ne_zero h0

universe u

variable {p : Type*} {q : Type u} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- **Integral left inverse of a basis of central columns, and the generic column space**: under
`rank_F M ≤ rank_k M̄` there are `κ`, `E : q × κ` and `G : κ × p` over `A` with `G (M E) = 1` and
`(M E) G M = M`. PROVED. -/
theorem exists_column_retraction (ρ : A →+* k)
    (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0) (hs : Function.Surjective ρ)
    (M : Matrix p q A) (hr : (M.map (algebraMap A F)).rank ≤ (M.map ρ).rank) :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (E : Matrix q κ A) (G : Matrix κ p A),
      G * (M * E) = 1 ∧ M * E * G * M = M := by
  classical
  set Mb := M.map ρ
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k Mb.col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  set E : Matrix q κ A := Matrix.of fun j l => if a l = j then 1 else 0 with hE
  -- the central columns `a`
  have hME : Mb * E.map ρ = Mb.submatrix id a := by
    ext i l
    simp [mul_apply, E, map_apply, apply_ite]
  have hMEb : ∀ c : κ → k, (Mb * E.map ρ) *ᵥ c = ∑ l, c l • Mb.col (a l) := by
    intro c
    rw [hME]
    funext i
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinjb : ∀ c : κ → k, (Mb * E.map ρ) *ᵥ c = 0 → c = 0 := by
    intro c hc
    rw [hMEb] at hc
    have := (Fintype.linearIndependent_iff.mp hli) c hc
    funext l
    exact this l
  -- a left inverse over `k`
  obtain ⟨Gb0, hGb0⟩ := ZInQ.Contrib.CloudB3RC53.Torsion.exists_inner_inverse (Mb * E.map ρ)
  have hGb : Gb0 * (Mb * E.map ρ) = 1 := by
    have h1 : (Mb * E.map ρ) * (Gb0 * (Mb * E.map ρ) - 1) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hGb0, sub_self]
    have h2 : ∀ v, (Gb0 * (Mb * E.map ρ) - 1) *ᵥ v = 0 := fun v =>
      hinjb _ (by rw [mulVec_mulVec, h1, zero_mulVec])
    have h3 : Gb0 * (Mb * E.map ρ) - 1 = 0 := by
      apply toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [map_zero, LinearMap.zero_apply, toLin'_apply]
      exact h2 v
    exact sub_eq_zero.mp h3
  -- lift it, and correct by the inverse of a matrix reducing to `1`
  set G0 : Matrix κ p A := fun l i => Function.surjInv hs (Gb0 l i)
  have hG0 : G0.map ρ = Gb0 := by
    ext l i
    exact Function.surjInv_eq hs _
  set U := G0 * (M * E)
  have hU : U.map ρ = 1 := by
    simp only [U, Matrix.map_mul, hG0]
    exact hGb
  have hdet := isUnit_det_of_map_eq_one' ρ hρ hU
  refine ⟨κ, inferInstance, inferInstance, E, U⁻¹ * G0, ?_, ?_⟩
  · rw [Matrix.mul_assoc]
    exact nonsing_inv_mul U hdet
  · -- generically the columns `a` span the column space
    set ι := algebraMap A F
    have hι : Function.Injective ι := IsFractionRing.injective A F
    apply Matrix.map_injective hι
    set MF := M.map ι
    set MEF := M.map ι * E.map ι
    set GF := (U⁻¹ * G0).map ι
    have hGF : GF * MEF = 1 := by
      have h := congrArg (Matrix.map · ι) (show (U⁻¹ * G0) * (M * E) = 1 by
        rw [Matrix.mul_assoc]; exact nonsing_inv_mul U hdet)
      simpa [Matrix.map_mul, MEF, GF] using h
    have hinjF : ∀ c, MEF *ᵥ c = 0 → c = 0 := by
      intro c hc
      calc c = (GF * MEF) *ᵥ c := by rw [hGF, one_mulVec]
        _ = 0 := by rw [← mulVec_mulVec, hc, mulVec_zero]
    have hrkMEF : Module.finrank F (LinearMap.range MEF.mulVecLin) = Fintype.card κ := by
      have hk : LinearMap.ker MEF.mulVecLin = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        exact hinjF
      have := LinearMap.finrank_range_add_finrank_ker MEF.mulVecLin
      rw [hk, finrank_bot, Module.finrank_fintype_fun_eq_card] at this
      omega
    have hrkMb : Mb.rank ≤ Fintype.card κ := by
      rw [rank_eq_finrank_span_cols, ← hspan]
      have := finrank_span_le_card (R := k) (Set.range (Mb.col ∘ a))
      refine this.trans ?_
      rw [Set.toFinset_card]
      exact Fintype.card_range_le _
    have hle : LinearMap.range MEF.mulVecLin ≤ LinearMap.range MF.mulVecLin := by
      rintro _ ⟨c, rfl⟩
      refine ⟨E.map ι *ᵥ c, ?_⟩
      change MF *ᵥ (E.map ι *ᵥ c) = MEF *ᵥ c
      rw [mulVec_mulVec]
    have heq : LinearMap.range MEF.mulVecLin = LinearMap.range MF.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hle (by
        rw [hrkMEF]
        have : MF.rank = Module.finrank F (LinearMap.range MF.mulVecLin) := rfl
        omega)
    have hrw : (M * E * (U⁻¹ * G0) * M).map ι = MEF * GF * MF := by
      simp only [Matrix.map_mul, MEF, GF, MF]
    change (M * E * (U⁻¹ * G0) * M).map ι = MF
    rw [hrw]
    apply mul_eq_self_of_mulVec
    intro v
    have hv : MF *ᵥ v ∈ LinearMap.range MEF.mulVecLin := by
      rw [heq]; exact ⟨v, rfl⟩
    obtain ⟨c, hc⟩ := hv
    change MEF *ᵥ c = MF *ᵥ v at hc
    rw [← hc, mulVec_mulVec, Matrix.mul_assoc, hGF, Matrix.mul_one]

/-- **Lifting central solutions** (tex 4353–4364): if the generic rank of `M` is at most its
central rank, every `x̄` with `M̄ x̄ = 0` is the reduction of an integral `x` with `M x = 0`.
PROVED. -/
theorem exists_lift_of_mulVec_eq_zero (ρ : A →+* k)
    (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0) (hs : Function.Surjective ρ)
    (M : Matrix p q A) (hr : (M.map (algebraMap A F)).rank ≤ (M.map ρ).rank) (xb : q → k)
    (hxb : M.map ρ *ᵥ xb = 0) : ∃ x : q → A, M *ᵥ x = 0 ∧ (fun j => ρ (x j)) = xb := by
  classical
  obtain ⟨κ, _, _, E, G, -, hMG⟩ := exists_column_retraction (F := F) ρ hρ hs M hr
  set x0 : q → A := fun j => Function.surjInv hs (xb j)
  have hx0 : (fun j => ρ (x0 j)) = xb := funext fun j => Function.surjInv_eq hs _
  refine ⟨x0 - (E * G) *ᵥ (M *ᵥ x0), ?_, ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hMG, sub_self]
  · have hmap : ∀ (N : Matrix p q A) (y : q → A),
        (fun i => ρ ((N *ᵥ y) i)) = N.map ρ *ᵥ fun j => ρ (y j) := by
      intro N y
      funext i
      simp [mulVec, dotProduct, map_sum]
    have hmap' : ∀ (N : Matrix q p A) (y : p → A),
        (fun i => ρ ((N *ᵥ y) i)) = N.map ρ *ᵥ fun j => ρ (y j) := by
      intro N y
      funext i
      simp [mulVec, dotProduct, map_sum]
    funext j
    have h1 := congrFun (hmap' (E * G) (M *ᵥ x0)) j
    rw [hmap M x0, hx0, hxb, mulVec_zero] at h1
    simp only [Pi.sub_apply, map_sub, h1, Pi.zero_apply, sub_zero]
    exact congrFun hx0 j

/-- **Lifting central closed functionals** (tex 4353–4364): the dual statement, through the
transpose. PROVED. -/
theorem exists_lift_of_vecMul_eq_zero (ρ : A →+* k)
    (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0) (hs : Function.Surjective ρ)
    (M : Matrix p q A) (hr : (M.map (algebraMap A F)).rank ≤ (M.map ρ).rank) (yb : p → k)
    (hyb : yb ᵥ* M.map ρ = 0) : ∃ y : p → A, y ᵥ* M = 0 ∧ (fun i => ρ (y i)) = yb := by
  have hrT : (Mᵀ.map (algebraMap A F)).rank ≤ (Mᵀ.map ρ).rank := by
    rw [transpose_map, transpose_map, rank_transpose, rank_transpose]
    exact hr
  obtain ⟨y, hy, hy'⟩ := exists_lift_of_mulVec_eq_zero (F := F) ρ hρ hs Mᵀ hrT yb (by
    rw [transpose_map, mulVec_transpose]; exact hyb)
  exact ⟨y, by rw [← mulVec_transpose]; exact hy, hy'⟩

end Lift

end ZInQ.Contrib.OneProof.GenuineSelmerB

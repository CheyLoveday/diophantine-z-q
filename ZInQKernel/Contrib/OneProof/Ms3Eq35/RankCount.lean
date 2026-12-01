import Mathlib

/-!
# Rank counts for the cancellation of disks over a field

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4927–4934): "Over `Λ_{(t)}` cancel the degree-zero and degree-three disks. If the generic
kernel of the resulting two-term free complex vanished [...]. Semicontinuity bounds that kernel by
the central dimension one."

Linear algebra over a field `K` for the two cancellations of the ring-instance package:

* **`rank_le_rank_of_twoTerm`** (PROVED): for a two-term reduction `D` of a four-term complex
  (chain maps `ι₁, π₁` with `π₁ ι₁ = 1`, `d₁ ι₁ = ι₂ D`, `π₁ d₀ = 0`, sizes `b₁ + a₀ = a₁`) with
  `d₀` injective, `rank d₁ ≤ rank D`: the kernel of `D` injects into the cohomology of the
  four-term complex in degree one;
* **`rank_le_of_minimal`** (PROVED): if `P M Q = diag(1_c, M')` with `P`, `Q` invertible, then
  `rank M ≤ c + rank M'`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open Matrix Module

variable {K : Type*} [Field K]

/-- `rank A + dim ker A = width`. Kind: PROVED. -/
theorem rank_add_finrank_ker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) :
    A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- **The two-term reduction does not lower the rank of `d₁`** (tex 4930–4934). Over a field, let
`D` be obtained from the four-term complex `d₀, d₁` by chain maps `ι₁, π₁, ι₂` with `π₁ ι₁ = 1`,
`d₁ ι₁ = ι₂ D`, `π₁ d₀ = 0`, `b₁ + a₀ = a₁`, and let `d₀` be injective. Then `rank d₁ ≤ rank D`.
Kind: PROVED. -/
theorem rank_le_rank_of_twoTerm {a0 a1 a2 b1 b2 : ℕ} (d0 : Matrix (Fin a1) (Fin a0) K)
    (d1 : Matrix (Fin a2) (Fin a1) K) (D : Matrix (Fin b2) (Fin b1) K)
    (ι1 : Matrix (Fin a1) (Fin b1) K) (π1 : Matrix (Fin b1) (Fin a1) K)
    (ι2 : Matrix (Fin a2) (Fin b2) K) (h10 : d1 * d0 = 0) (hπι1 : π1 * ι1 = 1)
    (hcommι : d1 * ι1 = ι2 * D) (hπd0 : π1 * d0 = 0) (hb1 : b1 + a0 = a1)
    (hd0 : d0.rank = a0) : d1.rank ≤ D.rank := by
  set V1 := (LinearMap.ker D.mulVecLin).map ι1.mulVecLin
  set V2 := LinearMap.range d0.mulVecLin
  have hinj : Function.Injective ι1.mulVecLin := by
    intro x y hxy
    have := congrArg (fun v => π1 *ᵥ v) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hπι1] using this
  have hV1 : finrank K V1 = finrank K (LinearMap.ker D.mulVecLin) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm
  have hV2 : finrank K V2 = a0 := hd0
  have hle : V1 ⊔ V2 ≤ LinearMap.ker d1.mulVecLin := by
    refine sup_le ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : D *ᵥ w = 0 := hw
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hcommι, ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_zero]
    · rintro _ ⟨y, rfl⟩
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, h10, Matrix.zero_mulVec]
  have hinf : V1 ⊓ V2 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨w, hw, rfl⟩, ⟨y, hy⟩⟩
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    have e1 : π1 *ᵥ (ι1 *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hπι1, Matrix.one_mulVec]
    have e2 : π1 *ᵥ (d0 *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, hπd0, Matrix.zero_mulVec]
    rw [hy] at e2
    rw [e1] at e2
    simp [e2]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
  rw [hinf, finrank_bot, add_zero, hV1, hV2] at hsum
  have hmono := Submodule.finrank_mono hle
  have hD := rank_add_finrank_ker D
  have hd1 := rank_add_finrank_ker d1
  simp only [Fintype.card_fin] at hD hd1
  omega

/-- `rank (P M Q) = rank M` for invertible `P`, `Q`. Kind: PROVED. -/
theorem rank_mul_mul_of_inv {n : ℕ} (M P P' Q Q' : Matrix (Fin n) (Fin n) K)
    (hP : P * P' = 1) (hQ : Q * Q' = 1) : (P * M * Q).rank = M.rank := by
  have hPu : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hP
  have hQu : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQ
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Q _ hQu, Matrix.rank_mul_eq_right_of_isUnit_det P _ hPu]

/-- `rank (diag(1_c, M')) ≤ c + rank M'`. Kind: PROVED. -/
theorem rank_fromBlocks_one_le {c k : ℕ} (M' : Matrix (Fin k) (Fin k) K) :
    (fromBlocks (1 : Matrix (Fin c) (Fin c) K) 0 0 M').rank ≤ c + M'.rank := by
  classical
  set B := fromBlocks (1 : Matrix (Fin c) (Fin c) K) 0 0 M'
  let j : (Fin k → K) →ₗ[K] (Fin c ⊕ Fin k → K) :=
    { toFun := fun v => Sum.elim 0 v
      map_add' := fun v w => by funext x; cases x <;> simp
      map_smul' := fun a v => by funext x; cases x <;> simp }
  have hjinj : Function.Injective j := by
    intro v w h
    funext i
    exact congrFun h (Sum.inr i)
  have hmap : (LinearMap.ker M'.mulVecLin).map j ≤ LinearMap.ker B.mulVecLin := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : M' *ᵥ v = 0 := hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext x
    cases x with
    | inl i => simp [B, j, Matrix.fromBlocks_mulVec]
    | inr i =>
      have := congrFun hv' i
      simp [B, j, Matrix.fromBlocks_mulVec, this]
  have h1 : finrank K ((LinearMap.ker M'.mulVecLin).map j) =
      finrank K (LinearMap.ker M'.mulVecLin) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hjinj _)).symm
  have h2 := Submodule.finrank_mono hmap
  have hB := rank_add_finrank_ker B
  have hM := rank_add_finrank_ker M'
  simp only [Fintype.card_sum, Fintype.card_fin] at hB hM
  omega

/-- **Rank across a minimal reduction** (tex 4637–4647, 4938): if `P M Q` is `diag(1_c, M')`
relabelled along `e`, with `P`, `Q` invertible, then `rank M ≤ c + rank M'`. Kind: PROVED. -/
theorem rank_le_of_minimal {n c k : ℕ} (M P P' Q Q' : Matrix (Fin n) (Fin n) K)
    (M' : Matrix (Fin k) (Fin k) K) (e : Fin c ⊕ Fin k ≃ Fin n) (hP : P * P' = 1)
    (hQ : Q * Q' = 1)
    (hD : P * M * Q = (fromBlocks (1 : Matrix (Fin c) (Fin c) K) 0 0 M').submatrix e.symm e.symm) :
    M.rank ≤ c + M'.rank := by
  rw [← rank_mul_mul_of_inv M P P' Q Q' hP hQ, hD, Matrix.rank_submatrix]
  exact rank_fromBlocks_one_le M'

end ZInQ.Contrib.OneProof.Ms3Eq35

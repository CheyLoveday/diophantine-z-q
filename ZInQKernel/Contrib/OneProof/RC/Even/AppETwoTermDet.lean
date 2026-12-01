import Mathlib.LinearAlgebra.Dimension.Localization
import ZInQKernel.Contrib.OneProof.RC.Even.AppEDetLength

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the determinant lattice of a two-term complex

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7545–7589 (the Smith entries of the
model differential and the inverse determinant lattice). For a matrix `D : Matrix ι₂ ι₁ R` over a discrete valuation ring `R` with fraction field `K`,
an `R`-basis `h` of `ker D` and rational vectors `s j` with `D s j = e j`, the determinant of the
square matrix with columns `h k` and `s j` is, up to a unit of `R`, the inverse of an element `δ`
of `R` whose valuation is the length of `coker D`.

The length of the cokernel of a square matrix with nonzero determinant is
`length_quotient_mulVecLin_eq_addVal_det` (`AppEDetLength.lean`).

* `exists_square_colsMatrix` (PROVED, over a principal ideal domain): a square matrix `G` with the
  range of `D`, `det G ≠ 0`, and `det G · det[h | s] ∈ R^×`. Its columns are a basis of the image
  of `D`; the integral matrix with columns `h k` and preimages `t j` of that basis is invertible.
* `exists_det_colsMatrix` (PROVED, over a DVR): `δ · det[h | s] ∈ R^×` with
  `v(δ) = ℓ(coker D)`.
* `det_colsMatrix_eq_of_sections` (PROVED, over a domain): `det[h | s]` does not depend on the
  `K`-sections `s` of `D`.
-/

universe u

namespace ZInQ.Manuscript.RC.Even.AppE

open Module

/-- The matrix whose columns are `h k` (k : Fin m) and `s j` (j : ι₂), reindexed to a square
matrix by `e`. -/
def colsMatrix {K : Type u} {ι₁ ι₂ : Type} {m : ℕ} (e : Fin m ⊕ ι₂ ≃ ι₁) (h : Fin m → ι₁ → K)
    (s : ι₂ → ι₁ → K) : Matrix ι₁ ι₁ K :=
  Matrix.of fun r c => Sum.elim h s (e.symm c) r

/-- The square matrix `G` whose columns form an `R`-basis of the image of `D`: its range is the
range of `D`, and `det G` times the determinant of the matrix with columns `h k` and `s j` is a
unit of `R`. -/
theorem exists_square_colsMatrix {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {m : ℕ}
    (D : Matrix ι₂ ι₁ R)
    (h : Module.Basis (Fin m) R (LinearMap.ker D.mulVecLin))
    (s : ι₂ → ι₁ → K) (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (e : Fin m ⊕ ι₂ ≃ ι₁) :
    ∃ G : Matrix ι₂ ι₂ R, G.det ≠ 0 ∧
      LinearMap.range G.mulVecLin = LinearMap.range D.mulVecLin ∧
      ∃ w : Rˣ, algebraMap R K G.det *
        (colsMatrix e (fun k r => algebraMap R K ((h k : ι₁ → R) r)) s).det = algebraMap R K w := by
  classical
  -- A basis of the image of `D`, indexed by `ι₂` (rank-nullity).
  obtain ⟨n, bQ0⟩ := Submodule.basisOfPid (Pi.basisFun R ι₂) (LinearMap.range D.mulVecLin)
  have hn : n = Fintype.card ι₂ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    rw [Module.finrank_eq_card_basis bQ0, Module.finrank_eq_card_basis h,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin,
      ← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  let bQ : Module.Basis ι₂ R (LinearMap.range D.mulVecLin) :=
    bQ0.reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hn]))
  -- Integral preimages of the basis vectors of the image.
  have hpre : ∀ j, ∃ x : ι₁ → R, D.mulVec x = (bQ j : ι₂ → R) := by
    intro j
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (bQ j).2
    exact ⟨x, hx⟩
  choose t ht using hpre
  have hDh : ∀ k, D.mulVec (h k : ι₁ → R) = 0 := fun k => LinearMap.mem_ker.mp (h k).2
  -- The integral matrix with columns `h k` and `t j` is invertible.
  set T : Matrix ι₁ ι₁ R := colsMatrix e (fun k => (h k : ι₁ → R)) t with hTdef
  have hT : IsUnit T.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    intro v
    have hDv : D.mulVecLin v ∈ LinearMap.range D.mulVecLin := LinearMap.mem_range_self _ v
    set b := bQ.repr ⟨D.mulVecLin v, hDv⟩ with hb
    have hsum : ∑ j, b j • (bQ j : ι₂ → R) = D.mulVec v := by
      have h2 := congrArg Subtype.val (bQ.sum_repr ⟨D.mulVecLin v, hDv⟩)
      rw [Submodule.coe_sum] at h2
      simp only [Submodule.coe_smul] at h2
      exact h2
    have hker : v - ∑ j, b j • t j ∈ LinearMap.ker D.mulVecLin := by
      rw [LinearMap.mem_ker, map_sub, map_sum]
      simp only [map_smul, Matrix.mulVecLin_apply, ht]
      rw [hsum, sub_self]
    set a := h.repr ⟨_, hker⟩ with ha
    have hsum2 : ∑ k, a k • (h k : ι₁ → R) = v - ∑ j, b j • t j := by
      have h2 := congrArg Subtype.val (h.sum_repr ⟨_, hker⟩)
      rw [Submodule.coe_sum] at h2
      simp only [Submodule.coe_smul] at h2
      exact h2
    refine ⟨fun c => Sum.elim a b (e.symm c), ?_⟩
    funext r
    have h3 := congrFun hsum2 r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h3
    show ∑ c, T r c * Sum.elim a b (e.symm c) = v r
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [hTdef, colsMatrix, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
    have e1 : ∑ k, (h k : ι₁ → R) r * a k = ∑ k, a k * (h k : ι₁ → R) r :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e2 : ∑ j, t j r * b j = ∑ j, b j * t j r :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1, e2, h3, sub_add_cancel]
  -- The matrix of the basis of the image.
  set G : Matrix ι₂ ι₂ R := Matrix.of fun i j => (bQ j : ι₂ → R) i with hGdef
  have hGx : ∀ x, G.mulVec x = ((bQ.equivFun.symm x : LinearMap.range D.mulVecLin) : ι₂ → R) := by
    intro x
    funext i
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, hGdef, Matrix.of_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hGrange : LinearMap.range G.mulVecLin = LinearMap.range D.mulVecLin := by
    have hG : G.mulVecLin = (LinearMap.range D.mulVecLin).subtype ∘ₗ
        (bQ.equivFun.symm : (ι₂ → R) →ₗ[R] LinearMap.range D.mulVecLin) :=
      LinearMap.ext fun x => hGx x
    rw [hG, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      Submodule.range_subtype]
  -- The determinant identity over `K`.
  set M := colsMatrix e (fun k r => algebraMap R K ((h k : ι₁ → R) r)) s with hMdef
  set TK : Matrix ι₁ ι₁ K := T.map (algebraMap R K) with hTKdef
  set DK : Matrix ι₂ ι₁ K := D.map (algebraMap R K) with hDKdef
  set GK : Matrix ι₂ ι₂ K := G.map (algebraMap R K) with hGKdef
  have hdetTK : TK.det = algebraMap R K T.det := by
    rw [RingHom.map_det]
    rfl
  have hTKu : IsUnit TK.det := by
    rw [hdetTK]
    exact hT.map _
  set X := TK⁻¹ * M with hXdef
  have hTX : TK * X = M := Matrix.mul_nonsing_inv_cancel_left TK M hTKu
  set Y : Matrix (Fin m ⊕ ι₂) (Fin m ⊕ ι₂) K := X.submatrix e e with hYdef
  have hY1 : ∀ i k, Y i (Sum.inl k) = if i = Sum.inl k then 1 else 0 := by
    intro i k
    have hcol : ∀ r, M r (e (Sum.inl k)) = TK r (e (Sum.inl k)) := by
      intro r
      simp [hMdef, hTKdef, hTdef, colsMatrix]
    have h4 : X (e i) (e (Sum.inl k)) = (TK⁻¹ * TK) (e i) (e (Sum.inl k)) := by
      rw [hXdef, Matrix.mul_apply, Matrix.mul_apply]
      simp only [hcol]
    rw [Matrix.nonsing_inv_mul TK hTKu, Matrix.one_apply] at h4
    simp only [hYdef, Matrix.submatrix_apply, h4, EmbeddingLike.apply_eq_iff_eq]
  have hDM : ∀ i j, (DK * M) i (e (Sum.inr j)) = (1 : Matrix ι₂ ι₂ K) i j := by
    intro i j
    have h1 : (DK * M) i (e (Sum.inr j)) = DK.mulVec (s j) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hMdef, colsMatrix, Matrix.of_apply,
        Equiv.symm_apply_apply, Sum.elim_inr]
    rw [h1, hs j, Pi.single_apply, Matrix.one_apply]
  have hDT : ∀ i c, (DK * TK) i c = Sum.elim (fun _ => (0 : K)) (fun j => GK i j) (e.symm c) := by
    intro i c
    have h1 : (DK * TK) i c = algebraMap R K (D.mulVec (fun r => T r c) i) := by
      rw [hDKdef, hTKdef, ← Matrix.map_mul, Matrix.map_apply]
      rfl
    rw [h1]
    rcases hc : e.symm c with k | j
    · have h5 : (fun r => T r c) = (h k : ι₁ → R) := by
        funext r
        simp [hTdef, colsMatrix, hc]
      simp [h5, hDh]
    · have h5 : (fun r => T r c) = t j := by
        funext r
        simp [hTdef, colsMatrix, hc]
      simp [h5, ht, hGKdef, hGdef]
  have hGY : GK * Y.toBlocks₂₂ = 1 := by
    ext i j
    have h1 : (DK * M) i (e (Sum.inr j)) = (DK * TK * X) i (e (Sum.inr j)) := by
      rw [Matrix.mul_assoc, hTX]
    rw [hDM, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type] at h1
    simp only [hDT, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add] at h1
    rw [h1, Matrix.mul_apply]
    rfl
  have hY11 : Y.toBlocks₁₁ = 1 := by
    ext k k'
    simp [Matrix.toBlocks₁₁, hY1, Matrix.one_apply]
  have hY21 : Y.toBlocks₂₁ = 0 := by
    ext j k
    simp [Matrix.toBlocks₂₁, hY1]
  have hdetY : Y.det = Y.toBlocks₂₂.det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y, hY11, hY21]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have key : algebraMap R K G.det * M.det = algebraMap R K T.det := by
    have hX : M.det = TK.det * X.det := by rw [← hTX, Matrix.det_mul]
    have hXY : X.det = Y.det := (Matrix.det_submatrix_equiv_self e X).symm
    have hGdet : algebraMap R K G.det = GK.det := by
      rw [RingHom.map_det]
      rfl
    rw [hX, hXY, hdetY, hGdet, ← hdetTK, mul_left_comm, ← Matrix.det_mul, hGY, Matrix.det_one,
      mul_one]
  have hG0 : G.det ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at key
    exact (hT.map (algebraMap R K)).ne_zero key.symm
  refine ⟨G, hG0, hGrange, hT.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact key

/-- The determinant lattice of the two-term complex `[R^ι₁ → R^ι₂]` given by `D`: the determinant
of the matrix with columns `h k` and `s j` is `w / δ` for a unit `w` and an element `δ ≠ 0` of
`R` whose valuation is the length of the cokernel of `D`. -/
theorem exists_det_colsMatrix {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {m : ℕ}
    (D : Matrix ι₂ ι₁ R)
    (h : Module.Basis (Fin m) R (LinearMap.ker D.mulVecLin))
    (s : ι₂ → ι₁ → K) (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (e : Fin m ⊕ ι₂ ≃ ι₁) :
    ∃ δ : R, δ ≠ 0 ∧ ∃ w : Rˣ,
      algebraMap R K δ * (colsMatrix e (fun k r => algebraMap R K ((h k : ι₁ → R) r)) s).det =
        algebraMap R K w ∧
      Module.length R ((ι₂ → R) ⧸ LinearMap.range D.mulVecLin) =
        IsDiscreteValuationRing.addVal R δ := by
  obtain ⟨G, hG0, hGrange, w, hw⟩ := exists_square_colsMatrix (K := K) D h s hs e
  refine ⟨G.det, hG0, w, hw, ?_⟩
  rw [← hGrange]
  exact length_quotient_mulVecLin_eq_addVal_det G hG0

/-- **The determinant does not depend on the sections** (PROVED). For two families `s, s'` of
`K`-sections of `D`, `det[h | s] = det[h | s']`: the differences `s'_j − s_j` lie in `ker D_K`,
which the columns `h k` span, so the two matrices differ by a unipotent column operation. -/
theorem det_colsMatrix_eq_of_sections {R : Type u} [CommRing R] [IsDomain R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {m : ℕ}
    (D : Matrix ι₂ ι₁ R)
    (h : Module.Basis (Fin m) R (LinearMap.ker D.mulVecLin))
    (s s' : ι₂ → ι₁ → K) (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (hs' : ∀ j, (D.map (algebraMap R K)).mulVec (s' j) = Pi.single j 1)
    (e : Fin m ⊕ ι₂ ≃ ι₁) :
    (colsMatrix e (fun k r => algebraMap R K ((h k : ι₁ → R) r)) s).det =
      (colsMatrix e (fun k r => algebraMap R K ((h k : ι₁ → R) r)) s').det := by
  classical
  set DK : Matrix ι₂ ι₁ K := D.map (algebraMap R K) with hDK
  set hK : Fin m → ι₁ → K := fun k r => algebraMap R K ((h k : ι₁ → R) r) with hhK
  -- the columns `h k` lie in `ker D_K`
  have hDh : ∀ k, DK.mulVec (hK k) = 0 := by
    intro k
    have h0 : D.mulVec (h k : ι₁ → R) = 0 := LinearMap.mem_ker.mp (h k).2
    funext i
    have hi := RingHom.map_mulVec (algebraMap R K) D (h k : ι₁ → R) i
    rw [h0, Pi.zero_apply, map_zero] at hi
    rw [Pi.zero_apply, hi]
    rfl
  -- they are `K`-linearly independent
  have hliR : LinearIndependent R (fun k => (h k : ι₁ → R)) :=
    h.linearIndependent.map' (LinearMap.ker D.mulVecLin).subtype (Submodule.ker_subtype _)
  have hinj : Function.Injective (LinearMap.compLeft (Algebra.linearMap R K) ι₁) := by
    intro v w hvw
    funext r
    exact IsFractionRing.injective R K (congrFun hvw r)
  have hliR' : LinearIndependent R hK :=
    hliR.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  have hliK : LinearIndependent K hK := (LinearIndependent.iff_fractionRing R K).mp hliR'
  -- `ker D_K` has dimension `m`
  have hsurj : Function.Surjective DK.mulVecLin := by
    intro v
    refine ⟨∑ j, v j • s j, ?_⟩
    rw [map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply, hs]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hrange : LinearMap.range DK.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hcard : Fintype.card ι₁ = m + Fintype.card ι₂ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
  have hker : Module.finrank K (LinearMap.ker DK.mulVecLin) = m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker DK.mulVecLin
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, hcard] at h1
    omega
  have hspan : Submodule.span K (Set.range hK) = LinearMap.ker DK.mulVecLin := by
    have hle : Submodule.span K (Set.range hK) ≤ LinearMap.ker DK.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact LinearMap.mem_ker.mpr (hDh k)
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [hker, finrank_span_eq_card hliK, Fintype.card_fin]
  -- the differences of the sections lie in the span of the columns `h k`
  have hdiff : ∀ j, ∃ a : Fin m → K, ∑ k, a k • hK k = s' j - s j := by
    intro j
    have hmem : s' j - s j ∈ Submodule.span K (Set.range hK) := by
      rw [hspan, LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hs j,
        hs' j, sub_self]
    exact (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  choose a ha using hdiff
  -- the column operation
  set A : Matrix (Fin m) ι₂ K := Matrix.of fun k j => a j k with hA
  set U : Matrix ι₁ ι₁ K := (Matrix.fromBlocks 1 A 0 1).submatrix e.symm e.symm with hU
  have hUdet : U.det = 1 := by
    rw [hU, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      Matrix.det_one, one_mul]
  have hMU : colsMatrix e hK s * U = colsMatrix e hK s' := by
    ext r c
    obtain ⟨y, rfl⟩ := e.surjective c
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    rcases y with k | j
    · simp [colsMatrix, hU, Matrix.fromBlocks, Matrix.one_apply]
    · have hj := congrFun (ha j) r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hj
      simp only [colsMatrix, hU, Matrix.of_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, hA,
        Matrix.one_apply]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [show ∑ x, hK x r * a j x = ∑ x, a j x * hK x r from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _, hj]
      ring
  rw [← hMU, Matrix.det_mul, hUdet, mul_one]

end ZInQ.Manuscript.RC.Even.AppE

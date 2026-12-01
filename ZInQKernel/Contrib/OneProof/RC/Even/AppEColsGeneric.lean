import ZInQKernel.Contrib.OneProof.RC.Even.AppETwoTermDet

/-!
# Generic linear algebra for the columns determinant of a two-term complex

For a matrix `D` with rows `ι₂` and columns `ι₁`, an ordering `e : Fin 2 ⊕ ι₂ ≃ ι₁` of the
columns, two kernel vectors `h 0, h 1` and sections `s j` (`D s_j = e_j`), the square matrix
`colsMatrix e h s` has the columns `h k` and `s j`. This file collects generic facts about it.

* `det_colsMatrix_sections_eq`: over a field, its determinant does not depend on the sections.
* `pivotBlock`, `adjSections`, `mulVec_adjSections`: the square block `P` of `D` at the pivot
  columns `e₀ (inr j)`, and the vectors built from the adjugate of `P`, which satisfy
  `D · adjSections D e₀ j = det P • e_j`; both commute with ring homomorphisms
  (`pivotBlock_map`, `adjSections_map`).
* `det_colsMatrix_smul_sections`: scaling all sections by `c` scales the determinant by
  `c ^ #ι₂`.
* `exists_pivot_of_surjective`: a surjective matrix over a field has an ordering of its columns
  with invertible pivot block.
* `AlternatingMap.map_pair_lin`: an alternating map in two variables on two linear combinations
  of `x, y` is the determinant of the coefficients times its value on `(x, y)`.
* `surjective_map_of_length_lt_top`: a matrix over a discrete valuation ring whose cokernel has
  finite length is surjective over the fraction field.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

/-- **The columns determinant does not depend on the sections.** Let `D` be a matrix over a field
`K` whose kernel contains the vectors `h 0, h 1`, and let `s, s'` be two families of sections of
`D` (`D s_j = e_j = D s'_j`). Then the square matrices with the columns `h k, s' j` and `h k, s j`
have the same determinant. If `h 0, h 1` are linearly dependent, both determinants vanish.
Otherwise they span `ker D`, which has dimension `#ι₁ − #ι₂ = 2` because `D` is surjective; so
each difference `s'_j − s_j` is a combination of `h 0, h 1`, and the two matrices differ by a
unipotent column operation. -/
theorem det_colsMatrix_sections_eq {K : Type} [Field K] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (DK : Matrix ι₂ ι₁ K) (e : Fin 2 ⊕ ι₂ ≃ ι₁) (h : Fin 2 → ι₁ → K)
    (hh : ∀ k, DK.mulVec (h k) = 0) (s s' : ι₂ → ι₁ → K)
    (hs : ∀ j, DK.mulVec (s j) = Pi.single j 1) (hs' : ∀ j, DK.mulVec (s' j) = Pi.single j 1) :
    (colsMatrix e h s').det = (colsMatrix e h s).det := by
  by_cases hli : LinearIndependent K h
  · -- `D` is surjective, so its kernel has dimension `2`
    have hsurj : Function.Surjective DK.mulVecLin := by
      intro v
      refine ⟨∑ j, v j • s j, ?_⟩
      rw [map_sum]
      simp only [map_smul, Matrix.mulVecLin_apply, hs]
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hrange : LinearMap.range DK.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hcard : Fintype.card ι₁ = 2 + Fintype.card ι₂ := by
      rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    have hker : Module.finrank K (LinearMap.ker DK.mulVecLin) = 2 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker DK.mulVecLin
      rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, hcard] at h1
      omega
    have hspan : Submodule.span K (Set.range h) = LinearMap.ker DK.mulVecLin := by
      have hle : Submodule.span K (Set.range h) ≤ LinearMap.ker DK.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact LinearMap.mem_ker.mpr (hh k)
      refine Submodule.eq_of_le_of_finrank_le hle ?_
      rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
    -- the differences of the sections are combinations of `h 0, h 1`
    have hdiff : ∀ j, ∃ a : Fin 2 → K, ∑ k, a k • h k = s' j - s j := by
      intro j
      have hmem : s' j - s j ∈ Submodule.span K (Set.range h) := by
        rw [hspan, LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
          hs j, hs' j, sub_self]
      exact (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    choose a ha using hdiff
    -- the unipotent column operation
    set A : Matrix (Fin 2) ι₂ K := Matrix.of fun k j => a j k with hA
    set U : Matrix ι₁ ι₁ K := (Matrix.fromBlocks 1 A 0 1).submatrix e.symm e.symm with hU
    have hUdet : U.det = 1 := by
      rw [hU, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        Matrix.det_one, one_mul]
    have hMU : colsMatrix e h s * U = colsMatrix e h s' := by
      ext r c
      obtain ⟨y, rfl⟩ := e.surjective c
      rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
      rcases y with k | j
      · simp [colsMatrix, hU, Matrix.fromBlocks, Matrix.one_apply]
      · have hj := congrFun (ha j) r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hj
        simp only [colsMatrix, hU, Matrix.of_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, hA, Matrix.one_apply]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [show ∑ x, h x r * a j x = ∑ x, a j x * h x r from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _, hj]
        ring
    rw [← hMU, Matrix.det_mul, hUdet, mul_one]
  · -- both determinants vanish
    have key : ∀ t : ι₂ → ι₁ → K, (colsMatrix e h t).det = 0 := by
      intro t
      by_contra hne
      apply hli
      have hu : IsUnit (colsMatrix e h t) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
      have hcols := Matrix.linearIndependent_col_iff_isUnit.mpr hu
      have heq : (colsMatrix e h t).col ∘ (fun k => e (Sum.inl k)) = h := by
        funext k r
        simp [colsMatrix, Matrix.col_apply]
      rw [← heq]
      exact hcols.comp _ (e.injective.comp Sum.inl_injective)
    rw [key s', key s]

/-- **The pivot block of `D` along an ordering.** For a matrix `D` with rows `ι₂` and columns
`ι₁`, and an ordering `e₀ : Fin 2 ⊕ ι₂ ≃ ι₁` of the columns, the square block of `D` formed by the
columns `e₀ (inr j)`. -/
def pivotBlock {R : Type} [CommRing R] {ι₁ ι₂ : Type} (D : Matrix ι₂ ι₁ R) (e₀ : Fin 2 ⊕ ι₂ ≃ ι₁) :
    Matrix ι₂ ι₂ R := Matrix.of fun i j => D i (e₀ (Sum.inr j))

/-- **The adjugate sections.** For the pivot block `P` of `D` along `e₀`, the vector
`adjSections D e₀ j` has the coordinate `adj(P) j' j` at the pivot column `e₀ (inr j')` and the
coordinate `0` at the two columns `e₀ (inl k)`. -/
def adjSections {R : Type} [CommRing R] {ι₁ ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂]
    (D : Matrix ι₂ ι₁ R) (e₀ : Fin 2 ⊕ ι₂ ≃ ι₁) : ι₂ → ι₁ → R :=
  fun j c => Sum.elim (fun _ => 0) (fun j' => (pivotBlock D e₀).adjugate j' j) (e₀.symm c)

/-- The adjugate sections are sections of `D` up to the pivot determinant:
`D · adjSections D e₀ j = det P • e_j`, since `P · adj(P) = det P • 1`. -/
theorem mulVec_adjSections {R : Type} [CommRing R] {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R) (e₀ : Fin 2 ⊕ ι₂ ≃ ι₁) (j : ι₂) :
    D.mulVec (adjSections D e₀ j) = (pivotBlock D e₀).det • Pi.single j 1 := by
  funext i
  have h1 : D.mulVec (adjSections D e₀ j) i =
      (pivotBlock D e₀ * (pivotBlock D e₀).adjugate) i j := by
    simp only [Matrix.mulVec, dotProduct, adjSections, Matrix.mul_apply]
    rw [← e₀.sum_comp, Fintype.sum_sum_type]
    simp [pivotBlock]
  rw [h1, Matrix.mul_adjugate]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The pivot determinant commutes with a ring homomorphism `φ`:
`det P(φ D) = φ (det P(D))`. -/
theorem pivotBlock_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {ι₁ ι₂ : Type}
    [Fintype ι₂] [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R) (e₀ : Fin 2 ⊕ ι₂ ≃ ι₁) :
    (pivotBlock (D.map φ) e₀).det = φ (pivotBlock D e₀).det := by
  rw [RingHom.map_det]
  rfl

/-- The adjugate sections commute with a ring homomorphism `φ`, coordinatewise. -/
theorem adjSections_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {ι₁ ι₂ : Type}
    [Fintype ι₂] [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R) (e₀ : Fin 2 ⊕ ι₂ ≃ ι₁) (j : ι₂) :
    adjSections (D.map φ) e₀ j = fun c => φ (adjSections D e₀ j c) := by
  have hP : pivotBlock (D.map φ) e₀ = φ.mapMatrix (pivotBlock D e₀) := rfl
  funext c
  simp only [adjSections]
  cases e₀.symm c with
  | inl k => simp
  | inr j' =>
    simp only [Sum.elim_inr]
    rw [hP, ← RingHom.map_adjugate]
    rfl

/-- **Scaling the sections.** Replacing every section `s j` by `c • s j` multiplies the
determinant of the columns matrix by `c ^ #ι₂`: the columns `s j` are scaled by `c` and the
columns `h k` are kept. -/
theorem det_colsMatrix_smul_sections {R : Type} [CommRing R] {ι₁ ι₂ : Type} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] (e : Fin 2 ⊕ ι₂ ≃ ι₁) (h : Fin 2 → ι₁ → R) (s : ι₂ → ι₁ → R)
    (c : R) :
    (colsMatrix e h (fun j => c • s j)).det = c ^ Fintype.card ι₂ * (colsMatrix e h s).det := by
  have hM : colsMatrix e h (fun j => c • s j) = Matrix.of fun r col =>
      Sum.elim (fun _ => (1 : R)) (fun _ => c) (e.symm col) * colsMatrix e h s r col := by
    ext r col
    simp only [colsMatrix, Matrix.of_apply]
    cases e.symm col <;> simp
  rw [hM, Matrix.det_mul_row]
  congr 1
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp

/-- **Existence of an invertible pivot block.** If a matrix `D` over a field with `n₂` rows and
`n₁ = 2 + n₂` columns is surjective, then some ordering `e₀` of its columns has an invertible
pivot block: the columns of `D` span `K ^ n₂`, so `n₂` of them form a basis, and the two remaining
columns are put first. -/
theorem exists_pivot_of_surjective {K : Type} [Field K] {n₁ n₂ : ℕ}
    (DK : Matrix (Fin n₂) (Fin n₁) K) (hn : n₁ = 2 + n₂)
    (hsurj : Function.Surjective DK.mulVecLin) :
    ∃ e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁, (pivotBlock DK e₀).det ≠ 0 := by
  classical
  -- the columns of `D` span
  have hspan : Submodule.span K (Set.range DK.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hsurj
  -- a linearly independent spanning subfamily of the columns
  obtain ⟨κ, a, ha, hspan', hli⟩ := exists_linearIndependent' K DK.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n₂ := by
    have b := Module.Basis.mk hli (by rw [hspan', hspan])
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  -- the pivot columns
  let eκ : Fin n₂ ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  have hjinj : Function.Injective (a ∘ eκ) := ha.comp eκ.injective
  -- the two remaining columns
  have hcompl : Fintype.card ↑(Set.range (a ∘ eκ))ᶜ = 2 := by
    rw [Fintype.card_compl_set, Fintype.card_fin, Set.card_range_of_injective hjinj,
      Fintype.card_fin]
    omega
  let eC : Fin 2 ≃ ↑(Set.range (a ∘ eκ))ᶜ := (Fintype.equivFinOfCardEq hcompl).symm
  let e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁ :=
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.ofInjective (a ∘ eκ) hjinj) eC)).trans
      (Equiv.Set.sumCompl (Set.range (a ∘ eκ)))
  have he₀ : ∀ i, e₀ (Sum.inr i) = a (eκ i) := by
    intro i
    simp [e₀]
  refine ⟨e₀, ?_⟩
  have hcols : (pivotBlock DK e₀).col = (DK.col ∘ a) ∘ eκ := by
    funext i r
    simp [pivotBlock, Matrix.col_apply, he₀]
  have hli' : LinearIndependent K (pivotBlock DK e₀).col := by
    rw [hcols]
    exact hli.comp _ eκ.injective
  have hu := Matrix.linearIndependent_col_iff_isUnit.mp hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- **An alternating map in two variables on two linear combinations.** For an alternating map
`f` in two variables, `f (a x + b y, c x + d y) = (a d − b c) f (x, y)`. -/
theorem AlternatingMap.map_pair_lin {R : Type} [CommRing R] {M N : Type} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x y : M) (a b c d : R) :
    f ![a • x + b • y, c • x + d • y] = (a * d - b * c) • f ![x, y] := by
  have hswap : ∀ p q : M, f ![p, q] = -f ![q, p] := by
    intro p q
    have h := f.map_swap ![q, p] (i := 0) (j := 1) (by decide)
    have h2 : ![q, p] ∘ Equiv.swap (0 : Fin 2) 1 = ![p, q] := by
      funext i
      fin_cases i <;> rfl
    rw [h2] at h
    exact h
  have hsame : ∀ p : M, f ![p, p] = 0 := fun p =>
    f.map_eq_zero_of_eq ![p, p] (i := 0) (j := 1) rfl (by decide)
  have h1 : ∀ p : M, f ![p, c • x + d • y] = c • f ![p, x] + d • f ![p, y] := by
    intro p
    rw [hswap p (c • x + d • y), hswap p x, hswap p y, AlternatingMap.map_vecCons_add,
      AlternatingMap.map_vecCons_smul, AlternatingMap.map_vecCons_smul, neg_add, smul_neg,
      smul_neg]
  rw [AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_smul,
    AlternatingMap.map_vecCons_smul, h1 x, h1 y, hsame x, hsame y, hswap y x]
  module

/-- **Finite-length cokernel implies surjectivity over the fraction field.** Let `R` be a discrete
valuation ring with fraction field `K`, and `D` a matrix over `R` whose cokernel has finite length.
Every element of the cokernel is torsion (otherwise `R` would embed into it, but `R`, which is not
a field, has infinite length), so `r • e_i` lies in the image of `D` for some `r ≠ 0`, and every
basis vector `e_i` lies in the image of `D` over `K`. -/
theorem surjective_map_of_length_lt_top {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (D : Matrix ι₂ ι₁ R)
    (hfin : Module.length R ((ι₂ → R) ⧸ LinearMap.range D.mulVecLin) < ⊤) :
    Function.Surjective (D.map (algebraMap R K)).mulVecLin := by
  -- `R` has infinite length
  have hR : Module.length R R = ⊤ := by
    by_contra hne
    have hfl : IsFiniteLength R R := Module.length_ne_top_iff.mp hne
    have hart : IsArtinianRing R := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
    exact IsDiscreteValuationRing.not_isField R (IsArtinianRing.isField_of_isDomain R)
  -- every element of the cokernel is torsion
  have htors : ∀ q : (ι₂ → R) ⧸ LinearMap.range D.mulVecLin, ∃ r : R, r ≠ 0 ∧ r • q = 0 := by
    intro q
    by_contra hcon
    have hinj : Function.Injective (LinearMap.toSpanSingleton R _ q) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      rw [LinearMap.toSpanSingleton_apply] at hr
      by_contra h0
      exact hcon ⟨r, h0, hr⟩
    have hle := Module.length_le_of_injective _ hinj
    rw [hR] at hle
    exact hfin.ne (top_le_iff.mp hle)
  -- every basis vector lies in the image of `D` after scaling
  have hbasis : ∀ i : ι₂, ∃ r : R, r ≠ 0 ∧ ∃ v : ι₁ → R, D.mulVec v = r • Pi.single i 1 := by
    intro i
    obtain ⟨r, hr0, hr⟩ := htors (Submodule.Quotient.mk (Pi.single i 1))
    refine ⟨r, hr0, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hr
    obtain ⟨v, hv⟩ := hr
    exact ⟨v, hv⟩
  -- over `K`
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun K ι₂).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  obtain ⟨r, hr0, v, hv⟩ := hbasis i
  have hr0' : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
  have h3 : (D.map (algebraMap R K)).mulVec ((algebraMap R K) ∘ v) =
      algebraMap R K r • Pi.single i 1 := by
    funext i'
    rw [← RingHom.map_mulVec, hv]
    by_cases hi : i' = i
    · subst hi
      simp
    · simp [hi]
  refine ⟨(algebraMap R K r)⁻¹ • ((algebraMap R K) ∘ v), ?_⟩
  rw [map_smul, Matrix.mulVecLin_apply, h3, smul_smul, inv_mul_cancel₀ hr0', one_smul]

end ZInQ.Manuscript.RC.Even.AppE

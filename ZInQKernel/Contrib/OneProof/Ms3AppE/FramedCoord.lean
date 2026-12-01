import Mathlib

/-!
# The framed determinant coordinate of a three-term finite free complex

Manuscript App. E, (E.4) and its specialization (tex 7519–7543, 7567–7583, 7776–7777).

A finite free model of the positive complex in degrees `0, 1, 2` is a pair of matrices
`D₀ : R^σ → R^{(2 ⊕ σ) ⊕ ρ}` and `D₁ : R^{(2 ⊕ σ) ⊕ ρ} → R^ρ` with `D₁ D₀ = 0`. A frame is a pair
of degree-one cocycles `a, b` (`D₁ a = D₁ b = 0`). The coordinate of `a ∧ b` on the inverse
determinant line of the model is the determinant of the square matrix `[a b D₀ | S]`, where `S`
is any right inverse of `D₁` (`D₁ S = 1`): the frame and the coboundaries fill the cocycles, and
`S` splits the degree-two term. Over a field this does not depend on `S` (`det_framedSq_indep`);
`framedCoord` is this determinant, and `0` when `D₁` has no right inverse.

## Results (all PROVED)

* `det_framedSq_indep` — independence of the right inverse;
* `framedCoord_eq` — `framedCoord` is `det [a b D₀ | S]` for every right inverse `S`;
* `framedCoord_map` — base change along a ring map from a ring over which a right inverse exists;
* `exists_rightInverse_powerSeries` — a right inverse modulo `t` lifts to `k[[t]]`;
* `framedCoord_powerSeries` — **specialization at `t = 0`**: when the reduction of `D₁` modulo `t`
  has a right inverse, the coordinate over any field receiving `k[[t]]` is the image of a power
  series whose constant coefficient is the coordinate of the reduction;
* `framedCoord_smith` — for the Smith model `D₀ = (0; diag e; 0)`, `D₁ = (0 | 0 | diag d)`, the
  coordinate is `det(f₁, f₂)_{free} · ∏ e / ∏ d` (up to the sign fixed by the ordering).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open Matrix

/-- The index type of degree one: the two frame slots, the coboundary slots `σ`, and the slots
`ρ` mapping onto degree two. -/
abbrev Deg1 (σ ρ : Type*) : Type _ := (Fin 2 ⊕ σ) ⊕ ρ

section General

variable {R : Type*} [CommRing R] {σ ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ρ]
  [DecidableEq ρ]

/-- The frame as a matrix with two columns. -/
def frameCols (a b : Deg1 σ ρ → R) : Matrix (Deg1 σ ρ) (Fin 2) R :=
  Matrix.of fun i j => ![a, b] j i

/-- The degree-zero matrix augmented by the frame: columns `a, b`, then the columns of `D₀`. -/
def framedA (D₀ : Matrix (Deg1 σ ρ) σ R) (a b : Deg1 σ ρ → R) :
    Matrix (Deg1 σ ρ) (Fin 2 ⊕ σ) R :=
  Matrix.fromCols (frameCols a b) D₀

/-- The square matrix `[a b D₀ | S]`. -/
def framedSq (D₀ : Matrix (Deg1 σ ρ) σ R) (a b : Deg1 σ ρ → R) (S : Matrix (Deg1 σ ρ) ρ R) :
    Matrix (Deg1 σ ρ) (Deg1 σ ρ) R :=
  Matrix.fromCols (framedA D₀ a b) S

omit [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] in
theorem framedSq_map {R' : Type*} [CommRing R'] (φ : R →+* R') (D₀ : Matrix (Deg1 σ ρ) σ R)
    (a b : Deg1 σ ρ → R) (S : Matrix (Deg1 σ ρ) ρ R) :
    (framedSq D₀ a b S).map φ = framedSq (D₀.map φ) (φ ∘ a) (φ ∘ b) (S.map φ) := by
  ext i (j | j)
  · rcases j with j | j
    · fin_cases j <;> rfl
    · rfl
  · rfl

omit [DecidableEq σ] [DecidableEq ρ] in
/-- `D₁` kills the framed degree-zero matrix when `D₁ D₀ = 0` and `a, b` are cocycles. -/
theorem mul_framedA (D₀ : Matrix (Deg1 σ ρ) σ R) (D₁ : Matrix ρ (Deg1 σ ρ) R)
    (a b : Deg1 σ ρ → R) (hD : D₁ * D₀ = 0) (ha : D₁ *ᵥ a = 0) (hb : D₁ *ᵥ b = 0) :
    D₁ * framedA D₀ a b = 0 := by
  have hF : D₁ * frameCols a b = 0 := by
    ext i j
    fin_cases j
    · simpa [frameCols, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun ha i
    · simpa [frameCols, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hb i
  rw [framedA, Matrix.mul_fromCols, hF, hD, Matrix.fromCols_zero]

end General

section Field

variable {K : Type*} [Field K] {σ ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ρ]
  [DecidableEq ρ]

/-- If `[a b D₀ | S]` is invertible and `S'` is another right inverse of `D₁`, the two squares
differ by a unipotent block matrix. -/
theorem det_framedSq_eq_of_isUnit (D₀ : Matrix (Deg1 σ ρ) σ K) (D₁ : Matrix ρ (Deg1 σ ρ) K)
    (a b : Deg1 σ ρ → K) (hD : D₁ * D₀ = 0) (ha : D₁ *ᵥ a = 0) (hb : D₁ *ᵥ b = 0)
    {S S' : Matrix (Deg1 σ ρ) ρ K} (hS : D₁ * S = 1) (hS' : D₁ * S' = 1)
    (hu : IsUnit (framedSq D₀ a b S).det) :
    (framedSq D₀ a b S').det = (framedSq D₀ a b S).det := by
  set M := framedSq D₀ a b S with hM
  set A := framedA D₀ a b with hA
  have hDA : D₁ * A = 0 := mul_framedA D₀ D₁ a b hD ha hb
  set Y := M⁻¹ * framedSq D₀ a b S' with hY
  have hMY : M * Y = framedSq D₀ a b S' := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hYb : Y = fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks Y).symm
  have hprod : M * Y = Matrix.fromCols (A * Y.toBlocks₁₁ + S * Y.toBlocks₂₁)
      (A * Y.toBlocks₁₂ + S * Y.toBlocks₂₂) := by
    conv_lhs => rw [hYb]
    rw [hM, framedSq, Matrix.fromCols_mul_fromBlocks]
  have h1 : A * Y.toBlocks₁₁ + S * Y.toBlocks₂₁ = A := by
    have := congrArg Matrix.toCols₁ (hprod.symm.trans hMY)
    simpa [framedSq] using this
  have h2 : A * Y.toBlocks₁₂ + S * Y.toBlocks₂₂ = S' := by
    have := congrArg Matrix.toCols₂ (hprod.symm.trans hMY)
    simpa [framedSq] using this
  -- apply `D₁`
  have h21 : Y.toBlocks₂₁ = 0 := by
    have := congrArg (D₁ * ·) h1
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hDA, hS, Matrix.zero_mul, Matrix.one_mul,
      zero_add] at this
    exact this
  have h22 : Y.toBlocks₂₂ = 1 := by
    have := congrArg (D₁ * ·) h2
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hDA, hS, hS', Matrix.zero_mul, Matrix.one_mul,
      zero_add] at this
    exact this
  -- the columns of `A` are independent, since `M` is invertible
  have h11 : Y.toBlocks₁₁ = 1 := by
    rw [h21, Matrix.mul_zero, add_zero] at h1
    have hMinj : ∀ v : Deg1 σ ρ → K, M *ᵥ v = 0 → v = 0 := by
      intro v hv
      have := congrArg (M⁻¹ *ᵥ ·) hv
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this
    ext i j
    have hcol : A *ᵥ (Y.toBlocks₁₁ *ᵥ Pi.single j 1 - Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, sub_self]
    have hv : M *ᵥ Sum.elim (Y.toBlocks₁₁ *ᵥ Pi.single j 1 - Pi.single j 1) 0 = 0 := by
      rw [← hcol]
      ext r
      simp [hM, hA, framedSq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have := congrFun (hMinj _ hv) (Sum.inl i)
    simp only [Sum.elim_inl, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hdetY : Y.det = 1 := by
    rw [hYb, h21, h11, h22, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
      mul_one]
  rw [← hMY, Matrix.det_mul, hdetY, mul_one]

/-- **Independence of the right inverse.** PROVED. -/
theorem det_framedSq_indep (D₀ : Matrix (Deg1 σ ρ) σ K) (D₁ : Matrix ρ (Deg1 σ ρ) K)
    (a b : Deg1 σ ρ → K) (hD : D₁ * D₀ = 0) (ha : D₁ *ᵥ a = 0) (hb : D₁ *ᵥ b = 0)
    {S S' : Matrix (Deg1 σ ρ) ρ K} (hS : D₁ * S = 1) (hS' : D₁ * S' = 1) :
    (framedSq D₀ a b S').det = (framedSq D₀ a b S).det := by
  by_cases h : (framedSq D₀ a b S).det = 0
  · by_cases h' : (framedSq D₀ a b S').det = 0
    · rw [h, h']
    · have := det_framedSq_eq_of_isUnit D₀ D₁ a b hD ha hb hS' hS (isUnit_iff_ne_zero.2 h')
      exact absurd (this.symm.trans h) h'
  · exact det_framedSq_eq_of_isUnit D₀ D₁ a b hD ha hb hS hS' (isUnit_iff_ne_zero.2 h)

open Classical in
/-- **The framed coordinate over a field**: `det [a b D₀ | S]` for a right inverse `S` of `D₁`,
and `0` when `D₁` has none. -/
def framedCoord (D₀ : Matrix (Deg1 σ ρ) σ K) (D₁ : Matrix ρ (Deg1 σ ρ) K) (a b : Deg1 σ ρ → K) :
    K :=
  if h : ∃ S : Matrix (Deg1 σ ρ) ρ K, D₁ * S = 1 then (framedSq D₀ a b h.choose).det else 0

theorem framedCoord_eq (D₀ : Matrix (Deg1 σ ρ) σ K) (D₁ : Matrix ρ (Deg1 σ ρ) K)
    (a b : Deg1 σ ρ → K) (hD : D₁ * D₀ = 0) (ha : D₁ *ᵥ a = 0) (hb : D₁ *ᵥ b = 0)
    {S : Matrix (Deg1 σ ρ) ρ K} (hS : D₁ * S = 1) :
    framedCoord D₀ D₁ a b = (framedSq D₀ a b S).det := by
  unfold framedCoord
  split_ifs with h
  · exact det_framedSq_indep D₀ D₁ a b hD ha hb hS h.choose_spec
  · exact absurd ⟨S, hS⟩ h

end Field

section BaseChange

variable {R : Type*} [CommRing R] {K : Type*} [Field K] {σ ρ : Type*} [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ]

/-- **Base change of the framed coordinate.** If `D₁` has a right inverse `S` over `R`, the
coordinate of the image over any field is the image of `det [a b D₀ | S]`. PROVED. -/
theorem framedCoord_map (φ : R →+* K) (D₀ : Matrix (Deg1 σ ρ) σ R) (D₁ : Matrix ρ (Deg1 σ ρ) R)
    (a b : Deg1 σ ρ → R) (hD : D₁ * D₀ = 0) (ha : D₁ *ᵥ a = 0) (hb : D₁ *ᵥ b = 0)
    {S : Matrix (Deg1 σ ρ) ρ R} (hS : D₁ * S = 1) :
    framedCoord (D₀.map φ) (D₁.map φ) (φ ∘ a) (φ ∘ b) = φ (framedSq D₀ a b S).det := by
  have hD' : D₁.map φ * D₀.map φ = 0 := by rw [← Matrix.map_mul, hD, Matrix.map_zero _ φ.map_zero]
  have hv : ∀ v : Deg1 σ ρ → R, D₁ *ᵥ v = 0 → D₁.map φ *ᵥ (φ ∘ v) = 0 := by
    intro v hv
    funext i
    rw [Pi.zero_apply, ← RingHom.map_mulVec, hv]
    simp
  have hS' : D₁.map φ * S.map φ = 1 := by rw [← Matrix.map_mul, hS, Matrix.map_one _ φ.map_zero φ.map_one]
  rw [framedCoord_eq _ _ _ _ hD' (hv a ha) (hv b hb) hS', ← framedSq_map, RingHom.map_det]
  rfl

end BaseChange

section PowerSeries

variable {k : Type*} [Field k] {m ρ : Type*} [Fintype m] [DecidableEq m] [Fintype ρ]
  [DecidableEq ρ]

omit [DecidableEq m] in
/-- **A right inverse modulo `t` lifts to `k[[t]]`.** PROVED. -/
theorem exists_rightInverse_powerSeries (B : Matrix ρ m (PowerSeries k)) (S₀ : Matrix m ρ k)
    (h : B.map PowerSeries.constantCoeff * S₀ = 1) :
    ∃ S : Matrix m ρ (PowerSeries k), B * S = 1 := by
  set S₁ : Matrix m ρ (PowerSeries k) := S₀.map (PowerSeries.C) with hS₁
  set P := B * S₁ with hP
  have hP0 : P.map PowerSeries.constantCoeff = 1 := by
    rw [hP, Matrix.map_mul, hS₁, Matrix.map_map]
    have : (PowerSeries.constantCoeff ∘ (PowerSeries.C (R := k))) = id := by
      funext c; simp
    rw [this, Matrix.map_id, h]
  have hdet : IsUnit P.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hP0,
      Matrix.det_one]
    exact isUnit_one
  exact ⟨S₁ * P⁻¹, by rw [← Matrix.mul_assoc, ← hP, Matrix.mul_nonsing_inv _ hdet]⟩

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Specialization at `t = 0`** (tex 7539–7541, 7776–7777). Let `D₀, D₁, a, b` be a framed model
over `k[[t]]` whose reduction modulo `t` has `D₁(0)` right invertible. Then there is a power series
`u` whose image is the framed coordinate over every field `K` receiving `k[[t]]`, and whose
constant coefficient is the framed coordinate of the reduction. PROVED. -/
theorem framedCoord_powerSeries {K : Type*} [Field K] (φ : PowerSeries k →+* K)
    (D₀ : Matrix (Deg1 σ ρ) σ (PowerSeries k)) (D₁ : Matrix ρ (Deg1 σ ρ) (PowerSeries k))
    (a b : Deg1 σ ρ → PowerSeries k) (hD : D₁ * D₀ = 0) (ha : D₁ *ᵥ a = 0) (hb : D₁ *ᵥ b = 0)
    (h0 : ∃ S₀ : Matrix (Deg1 σ ρ) ρ k, D₁.map PowerSeries.constantCoeff * S₀ = 1) :
    ∃ u : PowerSeries k,
      framedCoord (D₀.map φ) (D₁.map φ) (φ ∘ a) (φ ∘ b) = φ u ∧
      PowerSeries.constantCoeff u =
        framedCoord (D₀.map PowerSeries.constantCoeff) (D₁.map PowerSeries.constantCoeff)
          (PowerSeries.constantCoeff ∘ a) (PowerSeries.constantCoeff ∘ b) := by
  obtain ⟨S₀, hS₀⟩ := h0
  obtain ⟨S, hS⟩ := exists_rightInverse_powerSeries D₁ S₀ hS₀
  refine ⟨(framedSq D₀ a b S).det, framedCoord_map φ D₀ D₁ a b hD ha hb hS, ?_⟩
  exact (framedCoord_map PowerSeries.constantCoeff D₀ D₁ a b hD ha hb hS).symm

end PowerSeries


section Smith

variable {K : Type*} [Field K] {σ ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ρ]
  [DecidableEq ρ]

/-- The Smith degree-zero matrix: `e_s` from slot `s` to the coboundary slot `s`. -/
def smithMat₀ {R : Type*} [CommRing R] (e : σ → R) : Matrix (Deg1 σ ρ) σ R :=
  fun i s => Sum.elim (Sum.elim (fun _ => 0) (fun s' => if s' = s then e s else 0)) (fun _ => 0) i

/-- The Smith degree-one matrix: `d_i` from the slot `i` onto degree two. -/
def smithMat₁ {R : Type*} [CommRing R] (d : ρ → R) : Matrix ρ (Deg1 σ ρ) R :=
  fun r j => Sum.elim (fun _ => 0) (fun r' => if r' = r then d r else 0) j

theorem smithMat₁_mul_smithMat₀ {R : Type*} [CommRing R] (e : σ → R) (d : ρ → R) :
    smithMat₁ (σ := σ) d * smithMat₀ (ρ := ρ) e = 0 := by
  ext r s
  simp [Matrix.mul_apply, smithMat₀, smithMat₁, Fintype.sum_sum_type]

omit [DecidableEq σ] in
/-- A cocycle of the Smith model has no component on the slots `ρ`. -/
theorem smith_cocycle {R : Type*} [CommRing R] [IsDomain R] {d : ρ → R} (hd : ∀ i, d i ≠ 0)
    {v : Deg1 σ ρ → R} (hv : smithMat₁ d *ᵥ v = 0) (r : ρ) : v (Sum.inr r) = 0 := by
  have := congrFun hv r
  simp [Matrix.mulVec, dotProduct, smithMat₁, Fintype.sum_sum_type] at this
  exact this.resolve_left (hd r)

/-- **The framed coordinate of the Smith model** (tex 7578–7583): for the frame `a, b`,
`det(a, b)_{free} · ∏ e / ∏ d`. PROVED. -/
theorem framedCoord_smith (e : σ → K) (d : ρ → K) (hd : ∀ i, d i ≠ 0) (a b : Deg1 σ ρ → K)
    (ha : smithMat₁ d *ᵥ a = 0) (hb : smithMat₁ d *ᵥ b = 0) :
    framedCoord (smithMat₀ e) (smithMat₁ d) a b =
      (a (Sum.inl (Sum.inl 0)) * b (Sum.inl (Sum.inl 1)) -
        b (Sum.inl (Sum.inl 0)) * a (Sum.inl (Sum.inl 1))) * (∏ s, e s) * (∏ i, d i)⁻¹ := by
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Matrix (Deg1 σ ρ) ρ K, S₀ = Matrix.of
      fun j r => Sum.elim (fun _ => 0) (fun r' => if r' = r then (d r)⁻¹ else 0) j := ⟨_, rfl⟩
  have hS : smithMat₁ (σ := σ) d * S₀ = 1 := by
    ext r r'
    by_cases h : r = r'
    · subst h; simp [Matrix.mul_apply, smithMat₁, hS₀, Fintype.sum_sum_type, hd r]
    · simp [Matrix.mul_apply, smithMat₁, hS₀, Fintype.sum_sum_type, h]
      intro h'; exact absurd h'.symm h
  rw [framedCoord_eq _ _ _ _ (smithMat₁_mul_smithMat₀ e d) ha hb hS]
  have ha' := smith_cocycle hd ha
  have hb' := smith_cocycle hd hb
  set T : Matrix (Fin 2 ⊕ σ) (Fin 2 ⊕ σ) K :=
    Matrix.fromBlocks (Matrix.of fun i j => ![a, b] j (Sum.inl (Sum.inl i))) 0
      (Matrix.of fun s j => ![a, b] j (Sum.inl (Sum.inr s))) (Matrix.diagonal e) with hT
  have hsq : framedSq (smithMat₀ e) a b S₀ =
      Matrix.fromBlocks T 0 (Matrix.of fun r (j : Fin 2 ⊕ σ) =>
        Sum.elim (fun j' => ![a, b] j' (Sum.inr r)) (fun _ => 0) j)
        (Matrix.diagonal fun r => (d r)⁻¹) := by
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j
      · fin_cases j <;> simp [framedSq, framedA, frameCols, hT]
      · simp [framedSq, framedA, smithMat₀, hT]
      · fin_cases j <;> simp [framedSq, framedA, frameCols, hT]
      · by_cases h : i = j
        · subst h; simp [framedSq, framedA, smithMat₀, hT]
        · simp [framedSq, framedA, smithMat₀, hT, h]
    · rcases i with i | i <;> simp [framedSq, hS₀]
    · rcases j with j | j
      · fin_cases j <;> simp [framedSq, framedA, frameCols]
      · simp [framedSq, framedA, smithMat₀]
    · by_cases h : i = j
      · subst h; simp [framedSq, hS₀]
      · simp [framedSq, hS₀, h]
  rw [hsq, Matrix.det_fromBlocks_zero₁₂, hT, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two,
    Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_inv_distrib]
  simp

end Smith

end ZInQ.Contrib.OneProof.Ms3AppE

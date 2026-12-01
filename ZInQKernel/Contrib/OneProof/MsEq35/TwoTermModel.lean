import ZInQKernel.Contrib.OneProof.MsEq35.MinimalCancel
import ZInQKernel.Contrib.OneProof.MsEq35.FourToTwo
import ZInQKernel.Contrib.OneProof.MsEq35.LimitModel
import ZInQKernel.Contrib.RC53Assist.OuterRealization.RetainedClass

/-!
# The two-term minimal completed model of a ring instance

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4927–4940): "cancel the degree-zero and degree-three disks [...] write their minimal completed
models as `[𝒪_j^n --D_j--> 𝒪_j^n]`"; Definition `ex:arith-data` (tex 2744–2748:
`𝒪 = \widehat{Λ_{(2)}}`); the coordinate of the actual class and functional (tex 3877–3892).

The inner limit of the retained stage models is a four-term model over `Λ` (`LimitModel.lean`).
Its image over the local ring `Λ_{(2)}` is reduced here, in two steps that are algebra over a local
ring and are proved:

1. the degree-zero and degree-three disks cancel when the residual `H⁰` and `H³` vanish
   (`FourToTwo.lean`), and the result is square when the Euler characteristic vanishes;
2. unit entries cancel (`MinimalCancel.lean`), giving a minimal square model, whose entries lie in
   `(2)`; it has positive size when the transported class is nonzero.

The reduced model with its transported class and functional and an admissible complement is a
retained instance model over `Λ_{(2)}`; along `Λ_{(2)} → 𝒪` it is a retained instance model over
`𝒪`, whose coordinate is `ι_𝒪` of the coordinate over `Frac Λ` (`coord_mapO`). Minimality is
preserved (`isMinimalMat_mapO`: the map `Λ_{(2)} → 𝒪` is local).

PROVED here:
* `exists_complement`: a square matrix over a field of corank at most one has an admissible
  complement (`detCols (colsDWY D w y) ≠ 0`);
* `RetainedInstanceModel.coord_eq_of_eq`: the coordinate does not depend on the complement;
* `mapO`, `coord_mapO`, `mapO_M`;
* the square two-term model `SquareData`, the minimal model and their identities.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsEq35

open Matrix Module
open ZInQ.Manuscript.RC.Uniform (detCols colsDWY colsZW colsMat classFunctionalCoordWith Lambda)
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord)
open ZInQ.Manuscript.RC.Rings (LambdaTwo lamTwoToO iotaO iotaO_algebraMap_lambdaTwo
  lamTwoToO_injective isLocalHom_lamTwoToO)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel)

/-! ### Admissible complements -/

section Complement

variable {K : Type*} [Field K]

/-- The determinant of the columns is nonzero for a linearly independent family. Kind: PROVED. -/
theorem detCols_ne_zero_of_linearIndependent {m : ℕ} {v : Fin m → Fin m → K}
    (hv : LinearIndependent K v) : detCols v ≠ 0 := by
  have hu : IsUnit (Matrix.of v) := (Matrix.linearIndependent_row_iff_isUnit).1 hv
  have e : colsMat v = (Matrix.of v).transpose := rfl
  rw [detCols, e, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

/-- **An admissible complement exists at corank at most one** (tex 3882–3892, 4900–4904: "choose
`x` with `v ∧ x` of unit volume"): for a square matrix `D` of size `n + 1` and rank at least `n`
over a field there are `w₁, …, w_n` and `y` with `D w₁, …, D w_n, y` linearly independent.
Kind: PROVED. -/
theorem exists_complement {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hD : n ≤ D.rank) :
    ∃ (w : Fin n → Fin (n + 1) → K) (y : Fin (n + 1) → K), detCols (colsDWY D w y) ≠ 0 := by
  classical
  set V := LinearMap.range D.mulVecLin
  have hV : n ≤ finrank K V := hD
  let b := Module.finBasis K V
  let v : Fin n → Fin (n + 1) → K := fun i => (b (Fin.castLE hV i) : Fin (n + 1) → K)
  have hv : LinearIndependent K v := by
    have h1 : LinearIndependent K (fun i : Fin n => b (Fin.castLE hV i)) :=
      b.linearIndependent.comp _ (Fin.castLE_injective hV)
    exact h1.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ i, ∃ x, D *ᵥ x = v i := fun i => by
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (b (Fin.castLE hV i)).2
    exact ⟨x, hx⟩
  choose w hw using hmem
  have hspan : Submodule.span K (Set.range v) ≠ ⊤ := by
    intro htop
    have h1 : finrank K (Submodule.span K (Set.range v)) ≤ n := by
      have := finrank_range_le_card (R := K) (b := v)
      rw [Fintype.card_fin] at this
      exact this
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Submodule.span K (Set.range v) := by
    by_contra h
    exact hspan (Submodule.eq_top_iff'.2 fun y => not_not.1 fun hy => h ⟨y, hy⟩)
  refine ⟨w, y, detCols_ne_zero_of_linearIndependent ?_⟩
  have e : colsDWY D w y = Fin.snoc v y := by
    unfold colsDWY
    congr 1
    funext i
    exact hw i
  rw [e]
  exact (linearIndependent_finSnoc).2 ⟨hv, hy⟩

end Complement

/-! ### The coordinate does not depend on the complement -/

section CoordIndep

variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K] {n : ℕ}

/-- **The coordinate does not depend on the complement** (tex 3882–3892): two retained models
with the same matrix, class and functional have the same coordinate. Kind: PROVED (from the
central normalization `isClassFunctionalCoord`). -/
theorem RetainedInstanceModel.coord_eq_of_eq (hinj : Function.Injective (algebraMap R K))
    (X Y : RetainedInstanceModel R K n)
    (hM : X.M = Y.M) (hz : X.z = Y.z) (hl : X.lam = Y.lam) : X.coord = Y.coord := by
  have hX := X.isClassFunctionalCoord
  have hY := Y.isClassFunctionalCoord
  unfold IsClassFunctionalCoord at hX hY
  rw [← hM, ← hz, ← hl] at hY
  by_cases hlam : X.lam = 0
  · have h1 : X.coord = 0 := by
      rw [RetainedInstanceModel.coord, classFunctionalCoordWith, hlam]
      simp
    have h2 : Y.coord = 0 := by
      rw [RetainedInstanceModel.coord, classFunctionalCoordWith, ← hl, hlam]
      simp
    rw [h1, h2]
  · have hz0 : (fun i => algebraMap R K (X.z i)) ≠ 0 := by
      intro h
      apply X.hz0
      funext i
      exact hinj (by simpa using congrFun h i)
    have hl0 : (fun i => algebraMap R K (X.lam i)) ≠ 0 := by
      intro h
      apply hlam
      funext i
      exact hinj (by simpa using congrFun h i)
    have hvv : vecMulVec (fun i => algebraMap R K (X.z i)) (fun i => algebraMap R K (X.lam i))
        ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hl0
      intro h
      have := congrFun (congrFun h i) j
      rw [vecMulVec_apply] at this
      exact mul_ne_zero hi hj (by simpa using this)
    have hadj : (X.M.map (algebraMap R K)).adjugate ≠ 0 := by
      intro h
      rw [h, smul_zero] at hX
      exact hvv hX
    have hsub : ((-1) ^ n * X.coord - (-1) ^ n * Y.coord) •
        (X.M.map (algebraMap R K)).adjugate = 0 := by
      rw [sub_smul, ← hX, ← hY, sub_self]
    rcases smul_eq_zero.1 hsub with h | h
    · have h' : (-1 : K) ^ n * (X.coord - Y.coord) = 0 := by rw [mul_sub]; exact h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      · exact sub_eq_zero.1 h''
    · exact absurd h hadj

end CoordIndep

/-! ### Transport along `Λ_{(2)} → 𝒪` -/

section MapO

/-- `Frac Λ`. -/
abbrev FL : Type := FractionRing Lambda

/-- `Frac 𝒪`. -/
abbrev FO : Type := FractionRing OO

/-- The square `Λ_{(2)} → 𝒪 → Frac 𝒪` = `Λ_{(2)} → Frac Λ → Frac 𝒪` (`ι_𝒪`). Kind: PROVED. -/
theorem iotaO_comm (r : LambdaTwo) :
    algebraMap OO FO (lamTwoToO r) = iotaO (algebraMap LambdaTwo FL r) :=
  (iotaO_algebraMap_lambdaTwo r).symm

/-- A field homomorphism commutes with `detCols ∘ colsDWY`. Kind: PROVED. -/
theorem map_detCols_colsDWY {K L : Type*} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (w : Fin n → Fin (n + 1) → K)
    (y : Fin (n + 1) → K) :
    f (detCols (colsDWY D w y)) = detCols (colsDWY (D.map f) (fun i => f ∘ w i) (f ∘ y)) := by
  unfold detCols
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, colsMat, Matrix.of_apply, colsDWY]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp
  · simp only [Fin.snoc_castSucc]
    rw [← RingHom.map_mulVec]

/-- A field homomorphism commutes with `detCols ∘ colsZW`. Kind: PROVED. -/
theorem map_detCols_colsZW {K L : Type*} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (z : Fin (n + 1) → K) (w : Fin n → Fin (n + 1) → K) :
    f (detCols (colsZW z w)) = detCols (colsZW (f ∘ z) (fun i => f ∘ w i)) := by
  unfold detCols
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, colsMat, Matrix.of_apply, colsZW]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp

/-- A field homomorphism commutes with the class-functional coordinate. Kind: PROVED. -/
theorem map_classFunctionalCoordWith {K L : Type*} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (z lam : Fin (n + 1) → K)
    (w : Fin n → Fin (n + 1) → K) (y : Fin (n + 1) → K) :
    f (classFunctionalCoordWith D z lam w y) =
      classFunctionalCoordWith (D.map f) (f ∘ z) (f ∘ lam) (fun i => f ∘ w i) (f ∘ y) := by
  unfold classFunctionalCoordWith
  rw [map_div₀, map_mul, map_detCols_colsZW, map_detCols_colsDWY]
  congr 2
  simp [dotProduct, map_sum]

variable {n : ℕ}

/-- **The retained model over `𝒪` of a retained model over `Λ_{(2)}`** (tex 2744–2748): the matrix,
class and functional along `Λ_{(2)} → 𝒪`, the complement along `ι_𝒪`. Kind: definition. -/
def mapO (X : RetainedInstanceModel LambdaTwo FL n) : RetainedInstanceModel OO FO n where
  M := X.M.map lamTwoToO
  z := lamTwoToO ∘ X.z
  lam := lamTwoToO ∘ X.lam
  hz := by
    funext i
    have := congrFun X.hz i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.zero_apply] at this ⊢
    rw [← map_zero lamTwoToO, ← this, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  hlam := by
    funext j
    have := congrFun X.hlam j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.zero_apply] at this ⊢
    rw [← map_zero lamTwoToO, ← this, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  w := fun i => iotaO ∘ X.w i
  y := iotaO ∘ X.y
  hden := by
    have h := X.hden
    have e : (X.M.map lamTwoToO).map (algebraMap OO FO) =
        (X.M.map (algebraMap LambdaTwo FL)).map iotaO := by
      ext i j
      simp [iotaO_comm]
    rw [e, ← map_detCols_colsDWY]
    exact (map_ne_zero iotaO).2 h
  hz0 := by
    intro h
    apply X.hz0
    funext i
    exact lamTwoToO_injective (by simpa using congrFun h i)

/-- The matrix of the transported model. Kind: PROVED. -/
theorem mapO_M (X : RetainedInstanceModel LambdaTwo FL n) : (mapO X).M = X.M.map lamTwoToO :=
  rfl

/-- **The coordinate of the transported model is `ι_𝒪` of the coordinate** (tex 2747–2748,
4916–4918). Kind: PROVED. -/
theorem coord_mapO (X : RetainedInstanceModel LambdaTwo FL n) :
    (mapO X).coord = iotaO X.coord := by
  rw [RetainedInstanceModel.coord, RetainedInstanceModel.coord, map_classFunctionalCoordWith]
  change classFunctionalCoordWith ((X.M.map lamTwoToO).map (algebraMap OO FO)) _ _ _ _ = _
  congr 1
  · ext i j
    simp [iotaO_comm]
  · funext i
    simp [mapO, iotaO_comm]
  · funext i
    simp [mapO, iotaO_comm]

/-- **Minimality is preserved along `Λ_{(2)} → 𝒪`** (the map is local). Kind: PROVED. -/
theorem isMinimalMat_map_lamTwoToO {m k : Type*} {M : Matrix m k LambdaTwo}
    (h : IsMinimalMat M) : IsMinimalMat (M.map lamTwoToO) := by
  intro i j
  have hm := h i j
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
  intro hu
  have := isLocalHom_lamTwoToO
  exact hm ((isUnit_map_iff lamTwoToO _).1 hu)

end MapO

/-! ### The square two-term model and the minimal model over `Λ_{(2)}` -/

section Reduction

variable {a : Fin 4 → ℕ}

/-- **The reduction data of a four-term model over `Λ_{(2)}`** (tex 4927–4940): the model is
exact (a complex, a cycle, a closed functional), its residual `H⁰` and `H³` vanish (residual left
inverse of `d0`, right inverse of `d2`), its Euler characteristic vanishes, and its class is not a
boundary. Kind: definition. -/
structure ReductionHyp (c : FourModel LambdaTwo a) : Prop where
  holds : c.Holds
  resH0 : ResLeftInv c.d0
  resH3 : ResRightInv c.d2
  euler : a 1 + a 3 = a 0 + a 2
  notBdry : ∀ x, c.z ≠ c.d0 *ᵥ x

namespace ReductionHyp

variable {c : FourModel LambdaTwo a} (h : ReductionHyp c)

/-- The chosen two-term reduction (`FourToTwo`). Kind: definition. -/
def red : FourToTwo c.d0 c.d1 c.d2 :=
  Classical.choice (nonempty_fourToTwo c.d0 c.d1 c.d2 h.holds.h10 h.holds.h21 h.resH0 h.resH3)

/-- The two sizes agree (Euler characteristic zero). Kind: PROVED. -/
theorem b_eq : h.red.b1 = h.red.b2 := h.red.b1_eq_b2 h.euler

/-- The size of the square two-term model. -/
abbrev b : ℕ := h.red.b1

/-- **The square two-term model** `[R^b --D--> R^b]` (tex 4931). Kind: definition. -/
def sqD : Matrix (Fin h.b) (Fin h.b) LambdaTwo :=
  h.red.D.submatrix (finCongr h.b_eq) id

/-- The transported class. Kind: definition. -/
def sqZ : Fin h.b → LambdaTwo := h.red.π1 *ᵥ c.z

/-- The transported functional. Kind: definition. -/
def sqLam : Fin h.b → LambdaTwo := (c.lam ᵥ* h.red.ι2) ∘ finCongr h.b_eq

/-- The transported class is a cycle. Kind: PROVED. -/
theorem sqD_mulVec : h.sqD *ᵥ h.sqZ = 0 := by
  funext i
  have := congrFun (h.red.D_mulVec_π1 h.holds.hz) (finCongr h.b_eq i)
  simpa [sqD, sqZ, Matrix.mulVec, dotProduct] using this

/-- The transported functional is closed. Kind: PROVED. -/
theorem sqLam_vecMul : h.sqLam ᵥ* h.sqD = 0 := by
  funext j
  have := congrFun (h.red.vecMul_ι2_D h.holds.hlam) j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]
  exact Fintype.sum_equiv (finCongr h.b_eq) _ _ fun i => rfl

/-- The transported class is nonzero (the class is not a boundary). Kind: PROVED. -/
theorem sqZ_ne_zero : h.sqZ ≠ 0 := h.red.π1_mulVec_ne_zero h.holds.hz h.notBdry

/-- **The chosen minimal model of the square two-term model** (tex 4637–4647, 4938). Kind:
definition. -/
def minRed : MinimalReduction h.sqD := Classical.choice (nonempty_minimalReduction h.sqD)

/-- The minimal model has positive size. Kind: PROVED. -/
theorem k_pos : 0 < h.minRed.k := h.minRed.k_pos h.sqD_mulVec h.sqZ_ne_zero

/-- The size of the minimal model, minus one. -/
abbrev n : ℕ := h.minRed.k - 1

/-- `Fin k ≃ Fin (n + 1)`. -/
def eK : Fin h.minRed.k ≃ Fin (h.n + 1) := finCongr (Nat.succ_pred_eq_of_pos h.k_pos).symm

/-- **The minimal two-term model** `[Λ_{(2)}^{n+1} --M--> Λ_{(2)}^{n+1}]`. Kind: definition. -/
def minM : Matrix (Fin (h.n + 1)) (Fin (h.n + 1)) LambdaTwo :=
  h.minRed.M'.submatrix h.eK.symm h.eK.symm

/-- Its class. Kind: definition. -/
def minZ : Fin (h.n + 1) → LambdaTwo := h.minRed.zOf h.sqZ ∘ h.eK.symm

/-- Its functional. Kind: definition. -/
def minLam : Fin (h.n + 1) → LambdaTwo := h.minRed.lamOf h.sqLam ∘ h.eK.symm

/-- The minimal model is minimal. Kind: PROVED. -/
theorem minM_minimal : IsMinimalMat h.minM := fun _ _ => h.minRed.hmin _ _

/-- The class is a cycle of the minimal model. Kind: PROVED. -/
theorem minM_mulVec : h.minM *ᵥ h.minZ = 0 := by
  rw [minM, minZ, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, h.minRed.mulVec_zOf h.sqD_mulVec]
  rfl

/-- The functional is closed on the minimal model. Kind: PROVED. -/
theorem minLam_vecMul : h.minLam ᵥ* h.minM = 0 := by
  rw [minM, minLam, Matrix.submatrix_vecMul_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, h.minRed.vecMul_lamOf h.sqLam_vecMul]
  rfl

/-- The class is nonzero. Kind: PROVED. -/
theorem minZ_ne_zero : h.minZ ≠ 0 := by
  intro h0
  apply h.minRed.zOf_ne_zero h.sqD_mulVec h.sqZ_ne_zero
  funext j
  have := congrFun h0 (h.eK j)
  simpa [minZ] using this

/-- **The generic corank-one condition on the minimal model** (tex 4927–4934: "The starting
generic kernel has rank one [...] Semicontinuity bounds that kernel by the central dimension
one"): the generic rank of the minimal model is at least its size minus one. Kind: definition. -/
def GenericCorankOne : Prop := h.n ≤ (h.minM.map (algebraMap LambdaTwo FL)).rank

/-- **The retained instance model over `Λ_{(2)}`** of the four-term model, at corank one: the
minimal model, its class and functional, and an admissible complement (`exists_complement`; the
coordinate does not depend on it, `RetainedInstanceModel.coord_eq_of_eq`). Kind: definition. -/
def retained (hg : h.GenericCorankOne) : RetainedInstanceModel LambdaTwo FL h.n where
  M := h.minM
  z := h.minZ
  lam := h.minLam
  hz := h.minM_mulVec
  hlam := h.minLam_vecMul
  w := (exists_complement _ hg).choose
  y := (exists_complement _ hg).choose_spec.choose
  hden := (exists_complement _ hg).choose_spec.choose_spec
  hz0 := h.minZ_ne_zero

/-- **The retained instance model over `𝒪`** (tex 4938: the minimal completed model). Kind:
definition. -/
def retainedO (hg : h.GenericCorankOne) : RetainedInstanceModel OO FO h.n :=
  mapO (h.retained hg)

/-- Its matrix is minimal over `𝒪`. Kind: PROVED. -/
theorem retainedO_minimal (hg : h.GenericCorankOne) : IsMinimalMat (h.retainedO hg).M :=
  isMinimalMat_map_lamTwoToO h.minM_minimal

/-- **Its coordinate lies in `ι_𝒪 (Frac Λ)`.** Kind: PROVED. -/
theorem retainedO_coord (hg : h.GenericCorankOne) :
    (h.retainedO hg).coord = iotaO (h.retained hg).coord :=
  coord_mapO _

end ReductionHyp

end Reduction

end ZInQ.Manuscript.MsEq35

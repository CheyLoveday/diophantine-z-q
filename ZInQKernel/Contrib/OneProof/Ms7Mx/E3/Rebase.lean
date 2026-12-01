import ZInQKernel.Contrib.OneProof.Ms7E3.Construction

/-!
# Clearing construction, edition 1: constant re-basing of a homotopy family source

Lemma 9.7 / Proposition 9.8 of the manuscript (tex 5208–5645) put the central old complex of
the limit into Smith form by constant `ℤ₂` base changes. This file builds such a re-basing at the
level of a `HomotopyFamilySource`: the complexes, retained stages, models, cycles and functionals
stay the same, and only the finite bases change, by constant matrices mapped into each stage ring.

Main results:
* `rebaseSource S P`: the re-based source;
* `rebase_d0`, `rebase_d1`, `rebase_d2`: its stage differentials are the constant conjugates of
  those of `S`;
* `lim_c0`, `lim_Y`, `lim_P`, `lim_T`, `lim_B`, `lim_U`: the fields of its limit complex are the
  fields of the conjugated limit complex `conjC` of `S`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup)
open ZInQ.Manuscript.RC.Limits (StageA stageMap)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA ulimGA_stageMap)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2 famToStageA)
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Padding (HomotopyRetainedModel)

section MatEquiv

variable {A : Type} [CommRing A] (κ : ℤ_[2] →+* A) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The linear equivalence of a pair of mutually inverse constant matrices, mapped by `κ`. -/
def matEquivC (G H : Matrix ι ι ℤ_[2]) (hGH : G * H = 1) (hHG : H * G = 1) :
    (ι → A) ≃ₗ[A] (ι → A) where
  toLinearMap := Matrix.toLin' (G.map κ)
  invFun := Matrix.toLin' (H.map κ)
  left_inv v := by
    change Matrix.toLin' (H.map κ) (Matrix.toLin' (G.map κ) v) = v
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.map_mul, hHG,
      Matrix.map_one _ (map_zero κ) (map_one κ), Matrix.toLin'_one, LinearMap.id_apply]
  right_inv v := by
    change Matrix.toLin' (G.map κ) (Matrix.toLin' (H.map κ) v) = v
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.map_mul, hGH,
      Matrix.map_one _ (map_zero κ) (map_one κ), Matrix.toLin'_one, LinearMap.id_apply]

/-- Changing both bases by constant matrices conjugates the matrix of a linear map. -/
theorem matIn_trans {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (e : V ≃ₗ[A] (ι → A)) (f : W ≃ₗ[A] (ι' → A)) (φ : V →ₗ[A] W)
    (Ge He : Matrix ι ι ℤ_[2]) (hGe : Ge * He = 1) (hHe : He * Ge = 1)
    (Gf Hf : Matrix ι' ι' ℤ_[2]) (hGf : Gf * Hf = 1) (hHf : Hf * Gf = 1) :
    matIn (e.trans (matEquivC κ Ge He hGe hHe)) (f.trans (matEquivC κ Gf Hf hGf hHf)) φ =
      Gf.map κ * matIn e f φ * He.map κ := by
  unfold matIn
  have key : ((f.trans (matEquivC κ Gf Hf hGf hHf) : W ≃ₗ[A] (ι' → A)) : W →ₗ[A] (ι' → A)) ∘ₗ φ ∘ₗ
      (((e.trans (matEquivC κ Ge He hGe hHe)).symm : (ι → A) ≃ₗ[A] V) : (ι → A) →ₗ[A] V) =
      Matrix.toLin' (Gf.map κ * LinearMap.toMatrix' ((f : W →ₗ[A] (ι' → A)) ∘ₗ φ ∘ₗ
        ((e.symm : (ι → A) ≃ₗ[A] V) : (ι → A) →ₗ[A] V)) * He.map κ) := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    rfl
  rw [key, LinearMap.toMatrix'_toLin']

end MatEquiv

section Constants

/-- Constants into the stage group rings: `ℤ₂ → Λ[G] → A_i[G]`. -/
def κA (i b : ℕ) : ℤ_[2] →+* MonoidAlgebra (StageA i) (SignGroup b) :=
  (MonoidAlgebra.mapRingHom (SignGroup b) (stageMap i)).comp (ιc b)

/-- The same constants in the family ring of the stage. -/
def κF (i b : ℕ) : ℤ_[2] →+* ZInQ.Manuscript.RC.MsFamilySelmer.FamRing i b :=
  (ZInQ.Manuscript.RC.MsFamilySelmer.famRingEquiv i b).symm.toRingHom.comp (κA i b)

/-- The constants in the product of the stage group rings. -/
def κP (b : ℕ) : ℤ_[2] →+* ((i : ℕ) → MonoidAlgebra (StageA i) (SignGroup b)) :=
  RingHom.pi fun i => κA i b

theorem κP_apply (b : ℕ) (a : ℤ_[2]) (i : ℕ) : κP b a i = κA i b a := rfl

theorem famToStageA_κF (i b : ℕ) (a : ℤ_[2]) : famToStageA i b (κF i b a) = κA i b a :=
  (ZInQ.Manuscript.RC.MsFamilySelmer.famRingEquiv i b).apply_symm_apply _

theorem map_famToStageA_κF (i b : ℕ) {m n : Type} (G : Matrix m n ℤ_[2]) :
    (G.map (κF i b)).map (famToStageA i b) = G.map (κA i b) :=
  Matrix.ext fun r c => famToStageA_κF i b (G r c)

/-- The group-ring limit of a constant is the constant. -/
theorem ulimGA_κP (b : ℕ) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (a : ℤ_[2]) :
    ulimGA U hU (κP b a) = ιc b a :=
  ulimGA_stageMap hU (ιc b a)

end Constants

section Blocks

/-- The block-diagonal extension of a matrix on `D` by the identity on `N`. -/
abbrev blk {R : Type} [CommRing R] {D : Type} (N : Type) [DecidableEq N] (G : Matrix D D R) :
    Matrix (D ⊕ N) (D ⊕ N) R :=
  Matrix.fromBlocks G 0 0 1

theorem blk_mul_blk {R : Type} [CommRing R] {D N : Type} [Fintype D] [Fintype N] [DecidableEq N]
    (G H : Matrix D D R) : blk N G * blk N H = blk N (G * H) := by
  simp [blk, Matrix.fromBlocks_multiply]

theorem blk_one {R : Type} [CommRing R] {D N : Type} [DecidableEq D] [DecidableEq N] :
    blk N (1 : Matrix D D R) = 1 := by
  simp [blk, Matrix.fromBlocks_one]

theorem blk_eq_one {D N : Type} [Fintype D] [DecidableEq D] [Fintype N] [DecidableEq N]
    {G H : Matrix D D ℤ_[2]} (h : G * H = 1) : blk N G * blk N H = 1 := by
  rw [blk_mul_blk, h, blk_one]

end Blocks

/-! Block identities over a stage group ring, with the block matrices mapped by `κA`. They are
stated for the concrete ring, so that their instances agree syntactically with those of the stage
matrices of a homotopy family source. -/

section StageBlocks

variable (i b : ℕ)

theorem toRows₁_conjA {D N K : Type} [Fintype D] [Fintype N] [DecidableEq N] [Fintype K]
    (G : Matrix D D ℤ_[2]) (M : Matrix (D ⊕ N) K (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix K K ℤ_[2]) :
    ((blk N G).map (κA i b) * M * H.map (κA i b)).toRows₁ =
      G.map (κA i b) * M.toRows₁ * H.map (κA i b) := by
  refine Matrix.ext fun r c => ?_
  simp [blk, Matrix.toRows₁, Matrix.mul_apply, Fintype.sum_sum_type]

theorem toRows₂_conjA {D N K : Type} [Fintype D] [Fintype N] [DecidableEq N] [Fintype K]
    (G : Matrix D D ℤ_[2]) (M : Matrix (D ⊕ N) K (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix K K ℤ_[2]) :
    ((blk N G).map (κA i b) * M * H.map (κA i b)).toRows₂ = M.toRows₂ * H.map (κA i b) := by
  refine Matrix.ext fun r c => ?_
  simp [blk, Matrix.toRows₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite]

theorem toBlocks₁₁_conjA {D E N : Type} [Fintype D] [Fintype E] [Fintype N] [DecidableEq N]
    (G : Matrix E E ℤ_[2]) (M : Matrix (E ⊕ N) (D ⊕ N) (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix D D ℤ_[2]) :
    ((blk N G).map (κA i b) * M * (blk N H).map (κA i b)).toBlocks₁₁ =
      G.map (κA i b) * M.toBlocks₁₁ * H.map (κA i b) := by
  refine Matrix.ext fun r c => ?_
  simp [blk, Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type]

theorem toBlocks₂₁_conjA {D E N : Type} [Fintype D] [Fintype E] [Fintype N] [DecidableEq N]
    (G : Matrix E E ℤ_[2]) (M : Matrix (E ⊕ N) (D ⊕ N) (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix D D ℤ_[2]) :
    ((blk N G).map (κA i b) * M * (blk N H).map (κA i b)).toBlocks₂₁ =
      M.toBlocks₂₁ * H.map (κA i b) := by
  refine Matrix.ext fun r c => ?_
  simp [blk, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite]

theorem toBlocks₂₂_conjA {D E N : Type} [Fintype D] [Fintype E] [Fintype N] [DecidableEq N]
    (G : Matrix E E ℤ_[2]) (M : Matrix (E ⊕ N) (D ⊕ N) (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix D D ℤ_[2]) :
    ((blk N G).map (κA i b) * M * (blk N H).map (κA i b)).toBlocks₂₂ = M.toBlocks₂₂ := by
  refine Matrix.ext fun r c => ?_
  simp [blk, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite]

theorem toCols₁_conjA {E N K : Type} [Fintype E] [Fintype N] [DecidableEq N] [Fintype K]
    (G : Matrix K K (MonoidAlgebra (StageA i) (SignGroup b)))
    (M : Matrix K (E ⊕ N) (MonoidAlgebra (StageA i) (SignGroup b))) (H : Matrix E E ℤ_[2]) :
    (G * M * (blk N H).map (κA i b)).toCols₁ = G * M.toCols₁ * H.map (κA i b) := by
  refine Matrix.ext fun r c => ?_
  simp [blk, Matrix.toCols₁, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_mul]

end StageBlocks

/-- Constant `ℤ₂` base changes in the four degrees of the full-condition shape, with inverses. -/
structure ConstBases (m0 m1 m2 : ℕ) where
  G0 : Matrix (Fin m0) (Fin m0) ℤ_[2]
  H0 : Matrix (Fin m0) (Fin m0) ℤ_[2]
  G1 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2]
  H1 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2]
  G2 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2]
  H2 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2]
  G3 : Matrix (Fin m2) (Fin m2) ℤ_[2]
  H3 : Matrix (Fin m2) (Fin m2) ℤ_[2]
  e0 : G0 * H0 = 1
  e0' : H0 * G0 = 1
  e1 : G1 * H1 = 1
  e1' : H1 * G1 = 1
  e2 : G2 * H2 = 1
  e2' : H2 * G2 = 1
  e3 : G3 * H3 = 1
  e3' : H3 * G3 = 1

section Rebase

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- The re-based four free bases of a stage model. -/
@[irreducible] def rebaseFour {i : ℕ} {Y : ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx
      (ZInQ.Manuscript.RC.MsFamilySelmer.FamRing i b)} {m0 m1 m2 : ℕ}
    (B : FourFree Y (Fin m0) (Ix1 m0 m1 N) (Ix2 m1 m2 N) (Fin m2)) (P : ConstBases m0 m1 m2) :
    FourFree Y (Fin m0) (Ix1 m0 m1 N) (Ix2 m1 m2 N) (Fin m2) where
  e0 := B.e0.trans (matEquivC (κF i b) P.G0 P.H0 P.e0 P.e0')
  e1 := B.e1.trans (matEquivC (κF i b) (blk N P.G1) (blk N P.H1) (blk_eq_one P.e1) (blk_eq_one P.e1'))
  e2 := B.e2.trans (matEquivC (κF i b) (blk N P.G2) (blk N P.H2) (blk_eq_one P.e2) (blk_eq_one P.e2'))
  e3 := B.e3.trans (matEquivC (κF i b) P.G3 P.H3 P.e3 P.e3')
  lo := B.lo
  hi := B.hi

/-- **The constant re-basing of a homotopy family source**: the same complexes, retained stages,
models, cycles and functionals; only the finite bases change by constant `ℤ₂` matrices. -/
def rebaseSource (S : HomotopyFamilySource b N) (P : ConstBases S.m0 S.m1 S.m2) :
    HomotopyFamilySource b N where
  X := S.X
  G := S.G
  m0 := S.m0
  m1 := S.m1
  m2 := S.m2
  RM i hi := { Y := (S.RM i hi).Y, R := (S.RM i hi).R, b := rebaseFour (S.RM i hi).b P }
  z := S.z
  hz := S.hz
  lam := S.lam
  hlam := S.hlam

variable (S : HomotopyFamilySource b N) (P : ConstBases S.m0 S.m1 S.m2)

theorem rebase_d0 (i : ℕ) :
    (rebaseSource S P).d0 i = (blk N P.G1).map (κA i b) * S.d0 i * P.H0.map (κA i b) := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSource S P).d0 i = (matIn (rebaseFour (S.RM i h).b P).e0
        (rebaseFour (S.RM i h).b P).e1 ((S.RM i h).Y.d 0 1 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.d0 i = (matIn (S.RM i h).b.e0 (S.RM i h).b.e1
        ((S.RM i h).Y.d 0 1 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [e1, e2]
    unfold rebaseFour
    rw [matIn_trans, Matrix.map_mul, Matrix.map_mul, map_famToStageA_κF, map_famToStageA_κF]
  · have e1 : (rebaseSource S P).d0 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.d0 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.mul_zero, Matrix.zero_mul]
    rfl

theorem rebase_d1 (i : ℕ) :
    (rebaseSource S P).d1 i = (blk N P.G2).map (κA i b) * S.d1 i * (blk N P.H1).map (κA i b) := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSource S P).d1 i = (matIn (rebaseFour (S.RM i h).b P).e1
        (rebaseFour (S.RM i h).b P).e2 ((S.RM i h).Y.d 1 2 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.d1 i = (matIn (S.RM i h).b.e1 (S.RM i h).b.e2
        ((S.RM i h).Y.d 1 2 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [e1, e2]
    unfold rebaseFour
    rw [matIn_trans, Matrix.map_mul, Matrix.map_mul, map_famToStageA_κF, map_famToStageA_κF]
  · have e1 : (rebaseSource S P).d1 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.d1 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.mul_zero, Matrix.zero_mul]
    rfl

theorem rebase_d2 (i : ℕ) :
    (rebaseSource S P).d2 i = P.G3.map (κA i b) * S.d2 i * (blk N P.H2).map (κA i b) := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSource S P).d2 i = (matIn (rebaseFour (S.RM i h).b P).e2
        (rebaseFour (S.RM i h).b P).e3 ((S.RM i h).Y.d 2 3 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.d2 i = (matIn (S.RM i h).b.e2 (S.RM i h).b.e3
        ((S.RM i h).Y.d 2 3 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [e1, e2]
    unfold rebaseFour
    rw [matIn_trans, Matrix.map_mul, Matrix.map_mul, map_famToStageA_κF, map_famToStageA_κF]
  · have e1 : (rebaseSource S P).d2 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.d2 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.mul_zero, Matrix.zero_mul]
    rfl

theorem rebase_c0 (i : ℕ) : ((rebaseSource S P).d0 i).toRows₁ =
    P.G1.map (κA i b) * (S.d0 i).toRows₁ * P.H0.map (κA i b) := by
  rw [rebase_d0]
  exact toRows₁_conjA i b P.G1 (S.d0 i) P.H0

theorem rebase_Y (i : ℕ) : ((rebaseSource S P).d0 i).toRows₂ =
    (S.d0 i).toRows₂ * P.H0.map (κA i b) := by
  rw [rebase_d0]
  exact toRows₂_conjA i b P.G1 (S.d0 i) P.H0

theorem rebase_P (i : ℕ) : ((rebaseSource S P).d1 i).toBlocks₁₁ =
    P.G2.map (κA i b) * (S.d1 i).toBlocks₁₁ * P.H1.map (κA i b) := by
  rw [rebase_d1]
  exact toBlocks₁₁_conjA i b P.G2 (S.d1 i) P.H1

theorem rebase_T (i : ℕ) : ((rebaseSource S P).d1 i).toBlocks₂₁ =
    (S.d1 i).toBlocks₂₁ * P.H1.map (κA i b) := by
  rw [rebase_d1]
  exact toBlocks₂₁_conjA i b P.G2 (S.d1 i) P.H1

theorem rebase_B (i : ℕ) : ((rebaseSource S P).d1 i).toBlocks₂₂ = (S.d1 i).toBlocks₂₂ := by
  rw [rebase_d1]
  exact toBlocks₂₂_conjA i b P.G2 (S.d1 i) P.H1

theorem rebase_U (i : ℕ) : ((rebaseSource S P).d2 i).toCols₁ =
    P.G3.map (κA i b) * (S.d2 i).toCols₁ * P.H2.map (κA i b) := by
  rw [rebase_d2]
  exact toCols₁_conjA i b (P.G3.map (κA i b)) (S.d2 i) P.H2

end Rebase

section Limit

variable {b : ℕ}

theorem pack_conj {m m' n' n : Type} [Fintype m'] [Fintype n'] (G : Matrix m m' ℤ_[2])
    (M : (i : ℕ) → Matrix m' n' (MonoidAlgebra (StageA i) (SignGroup b))) (H : Matrix n' n ℤ_[2]) :
    StageModels.pack (fun i => G.map (κA i b) * M i * H.map (κA i b)) =
      G.map (κP b) * StageModels.pack M * H.map (κP b) := by
  refine Matrix.ext fun r c => funext fun i => ?_
  simp [StageModels.pack, Matrix.mul_apply, Finset.sum_apply, κP_apply]

theorem pack_mul_right {m n' n : Type} [Fintype n']
    (M : (i : ℕ) → Matrix m n' (MonoidAlgebra (StageA i) (SignGroup b))) (H : Matrix n' n ℤ_[2]) :
    StageModels.pack (fun i => M i * H.map (κA i b)) = StageModels.pack M * H.map (κP b) := by
  refine Matrix.ext fun r c => funext fun i => ?_
  simp [StageModels.pack, Matrix.mul_apply, Finset.sum_apply, κP_apply]

theorem map_ulimGA_const (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) {m n : Type}
    (G : Matrix m n ℤ_[2]) : (G.map (κP b)).map (ulimGA U hU) = G.map (ιc b) :=
  Matrix.ext fun r c => ulimGA_κP b U hU (G r c)

theorem limit_conj (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) {m m' n' n : Type}
    [Fintype m'] [Fintype n'] (G : Matrix m m' ℤ_[2])
    (M : (i : ℕ) → Matrix m' n' (MonoidAlgebra (StageA i) (SignGroup b))) (H : Matrix n' n ℤ_[2]) :
    (StageModels.pack (fun i => G.map (κA i b) * M i * H.map (κA i b))).map (ulimGA U hU) =
      G.map (ιc b) * (StageModels.pack M).map (ulimGA U hU) * H.map (ιc b) := by
  rw [pack_conj, Matrix.map_mul, Matrix.map_mul, map_ulimGA_const, map_ulimGA_const]

theorem limit_mul_right (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) {m n' n : Type}
    [Fintype n'] (M : (i : ℕ) → Matrix m n' (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix n' n ℤ_[2]) :
    (StageModels.pack (fun i => M i * H.map (κA i b))).map (ulimGA U hU) =
      (StageModels.pack M).map (ulimGA U hU) * H.map (ιc b) := by
  rw [pack_mul_right, Matrix.map_mul, map_ulimGA_const]

end Limit

section LimitFields

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)
  (P : ConstBases S.m0 S.m1 S.m2) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

/-- The conjugated limit complex (`conjC`) of the original source at the re-basing matrices. -/
abbrev conjLim : FullPreComplex (MonoidAlgebra Lam (SignGroup b)) :=
  conjC (familyLimit S.models U hU) P.G1 P.H1 P.G2 P.H2 P.G3 P.H0 P.e1' P.e2'

theorem lim_c0 : (familyLimit (rebaseSource S P).models U hU).c0 = (conjLim S P U hU).c0 := by
  change (StageModels.pack (fun i => ((rebaseSource S P).d0 i).toRows₁)).map (ulimGA U hU) =
    P.G1.map (ιc b) * (StageModels.pack (fun i => (S.d0 i).toRows₁)).map (ulimGA U hU) *
      P.H0.map (ιc b)
  exact (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU))
    (funext (rebase_c0 S P))).trans (limit_conj U hU P.G1 (fun i => (S.d0 i).toRows₁) P.H0)

theorem lim_Y : (familyLimit (rebaseSource S P).models U hU).Y = (conjLim S P U hU).Y := by
  change (StageModels.pack (fun i => ((rebaseSource S P).d0 i).toRows₂)).map (ulimGA U hU) =
    (StageModels.pack (fun i => (S.d0 i).toRows₂)).map (ulimGA U hU) * P.H0.map (ιc b)
  exact (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU))
    (funext (rebase_Y S P))).trans (limit_mul_right U hU (fun i => (S.d0 i).toRows₂) P.H0)

theorem lim_P : (familyLimit (rebaseSource S P).models U hU).P = (conjLim S P U hU).P := by
  change (StageModels.pack (fun i => ((rebaseSource S P).d1 i).toBlocks₁₁)).map (ulimGA U hU) =
    P.G2.map (ιc b) * (StageModels.pack (fun i => (S.d1 i).toBlocks₁₁)).map (ulimGA U hU) *
      P.H1.map (ιc b)
  exact (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU))
    (funext (rebase_P S P))).trans (limit_conj U hU P.G2 (fun i => (S.d1 i).toBlocks₁₁) P.H1)

theorem lim_T : (familyLimit (rebaseSource S P).models U hU).T = (conjLim S P U hU).T := by
  change (StageModels.pack (fun i => ((rebaseSource S P).d1 i).toBlocks₂₁)).map (ulimGA U hU) =
    (StageModels.pack (fun i => (S.d1 i).toBlocks₂₁)).map (ulimGA U hU) * P.H1.map (ιc b)
  exact (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU))
    (funext (rebase_T S P))).trans (limit_mul_right U hU (fun i => (S.d1 i).toBlocks₂₁) P.H1)

theorem lim_B : (familyLimit (rebaseSource S P).models U hU).B = (conjLim S P U hU).B := by
  change (StageModels.pack (fun i => ((rebaseSource S P).d1 i).toBlocks₂₂)).map (ulimGA U hU) =
    (StageModels.pack (fun i => (S.d1 i).toBlocks₂₂)).map (ulimGA U hU)
  exact congrArg (fun F => (StageModels.pack F).map (ulimGA U hU)) (funext (rebase_B S P))

theorem lim_U : (familyLimit (rebaseSource S P).models U hU).U = (conjLim S P U hU).U := by
  change (StageModels.pack (fun i => ((rebaseSource S P).d2 i).toCols₁)).map (ulimGA U hU) =
    P.G3.map (ιc b) * (StageModels.pack (fun i => (S.d2 i).toCols₁)).map (ulimGA U hU) *
      P.H2.map (ιc b)
  exact (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU))
    (funext (rebase_U S P))).trans (limit_conj U hU P.G3 (fun i => (S.d2 i).toCols₁) P.H2)

end LimitFields

end ZInQ.Contrib.OneProof.Ms7Mx.E3

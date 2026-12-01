import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Rebase
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.FullConj

/-!
# Clearing construction: re-basing a homotopy family source over the group ring

Lemma 9.7 of the manuscript (tex 5394–5425) adds unit disks to the retained family model, lifts
the graded isomorphism of its augmentation with the support-change model `D` to the group ring
`R = Λ[G]`, and conjugates the family differential by the lifted matrices; the augmented
differential then is the differential of `D`, with `B₀ = A` and `T₀ = 0`. This file builds the
conjugation for a `HomotopyFamilySource`: the stage bases change by `R`-valued degreewise bases
mapped into each stage group ring, and the limit complex becomes the conjugate (`conjFull`) of
the original limit. The support form of Lemma 9.7 transfers from the conjugated limit to the
re-based source.

Main results:
* `rebaseSourceR S W`: the re-based source;
* `rebaseR_d0`, `rebaseR_d1`, `rebaseR_d2`: its stage differentials are the conjugates of those
  of `S` by the stage images of `W`;
* `limR_Y`, `limR_T`, `limR_B`: its limit complex has these blocks of
  `conjFull (familyLimit S) W`;
* `supportBlocks_rebaseR`: the support form of the conjugated limit gives the support blocks of
  the re-based source;
* `rebaseR_models_one`: identity bases leave the family models unchanged.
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

section MatEquivR

variable {R A : Type} [CommRing R] [CommRing A] (κ : R →+* A) {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The linear equivalence of a pair of mutually inverse matrices, mapped by `κ`. -/
def matEquivR (G H : Matrix ι ι R) (hGH : G * H = 1) (hHG : H * G = 1) :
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

/-- Changing both bases by mapped matrices conjugates the matrix of a linear map. -/
theorem matIn_transR {V V' : Type} [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V']
    {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (e : V ≃ₗ[A] (ι → A)) (f : V' ≃ₗ[A] (ι' → A)) (φ : V →ₗ[A] V')
    (Ge He : Matrix ι ι R) (hGe : Ge * He = 1) (hHe : He * Ge = 1)
    (Gf Hf : Matrix ι' ι' R) (hGf : Gf * Hf = 1) (hHf : Hf * Gf = 1) :
    matIn (e.trans (matEquivR κ Ge He hGe hHe)) (f.trans (matEquivR κ Gf Hf hGf hHf)) φ =
      Gf.map κ * matIn e f φ * He.map κ := by
  unfold matIn
  have key : ((f.trans (matEquivR κ Gf Hf hGf hHf) : V' ≃ₗ[A] (ι' → A)) :
      V' →ₗ[A] (ι' → A)) ∘ₗ φ ∘ₗ
      (((e.trans (matEquivR κ Ge He hGe hHe)).symm : (ι → A) ≃ₗ[A] V) : (ι → A) →ₗ[A] V) =
      Matrix.toLin' (Gf.map κ * LinearMap.toMatrix' ((f : V' →ₗ[A] (ι' → A)) ∘ₗ φ ∘ₗ
        ((e.symm : (ι → A) ≃ₗ[A] V) : (ι → A) →ₗ[A] V)) * He.map κ) := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    rfl
  rw [key, LinearMap.toMatrix'_toLin']

end MatEquivR

section GroupRingMaps

/-- Group-ring elements into the stage group rings: `Λ[G] → A_i[G]`. -/
def ρA (i b : ℕ) : MonoidAlgebra Lam (SignGroup b) →+* MonoidAlgebra (StageA i) (SignGroup b) :=
  MonoidAlgebra.mapRingHom (SignGroup b) (stageMap i)

/-- The same map into the family ring of the stage. -/
def ρF (i b : ℕ) :
    MonoidAlgebra Lam (SignGroup b) →+* ZInQ.Manuscript.RC.MsFamilySelmer.FamRing i b :=
  (ZInQ.Manuscript.RC.MsFamilySelmer.famRingEquiv i b).symm.toRingHom.comp (ρA i b)

/-- The map into the product of the stage group rings. -/
def ρP (b : ℕ) :
    MonoidAlgebra Lam (SignGroup b) →+* ((i : ℕ) → MonoidAlgebra (StageA i) (SignGroup b)) :=
  RingHom.pi fun i => ρA i b

theorem ρP_apply (b : ℕ) (a : MonoidAlgebra Lam (SignGroup b)) (i : ℕ) : ρP b a i = ρA i b a :=
  rfl

theorem map_famToStageA_ρF (i b : ℕ) {m n : Type} (G : Matrix m n (MonoidAlgebra Lam (SignGroup b))) :
    (G.map (ρF i b)).map (famToStageA i b) = G.map (ρA i b) :=
  Matrix.ext fun r c =>
    (ZInQ.Manuscript.RC.MsFamilySelmer.famRingEquiv i b).apply_symm_apply (ρA i b (G r c))

/-- **The group-ring limit of the stage images of an element is the element.** -/
theorem ulimGA_ρP (b : ℕ) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (a : MonoidAlgebra Lam (SignGroup b)) : ulimGA U hU (ρP b a) = a :=
  ulimGA_stageMap hU a

end GroupRingMaps

section RebaseR

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- The four free bases of a stage model, re-based by group-ring bases. -/
@[irreducible] def rebaseFourR {i : ℕ} {Y : ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx
      (ZInQ.Manuscript.RC.MsFamilySelmer.FamRing i b)} {m0 m1 m2 : ℕ}
    (B : FourFree Y (Fin m0) (Ix1 m0 m1 N) (Ix2 m1 m2 N) (Fin m2))
    (W : FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N) :
    FourFree Y (Fin m0) (Ix1 m0 m1 N) (Ix2 m1 m2 N) (Fin m2) where
  e0 := B.e0.trans (matEquivR (ρF i b) W.G0 W.H0 W.e0 W.e0')
  e1 := B.e1.trans (matEquivR (ρF i b) W.G1 W.H1 W.e1 W.e1')
  e2 := B.e2.trans (matEquivR (ρF i b) W.G2 W.H2 W.e2 W.e2')
  e3 := B.e3.trans (matEquivR (ρF i b) W.G3 W.H3 W.e3 W.e3')
  lo := B.lo
  hi := B.hi

/-- **The group-ring re-basing of a homotopy family source**: the same complexes, retained
stages, models, cycles and functionals; only the finite bases change, by group-ring matrices
mapped into each stage ring. -/
def rebaseSourceR (S : HomotopyFamilySource b N)
    (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 N) :
    HomotopyFamilySource b N where
  X := S.X
  G := S.G
  m0 := S.m0
  m1 := S.m1
  m2 := S.m2
  RM i hi := { Y := (S.RM i hi).Y, R := (S.RM i hi).R, b := rebaseFourR (S.RM i hi).b W }
  z := S.z
  hz := S.hz
  lam := S.lam
  hlam := S.hlam

variable (S : HomotopyFamilySource b N)
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 N)

theorem rebaseR_d0 (i : ℕ) :
    (rebaseSourceR S W).d0 i = W.G1.map (ρA i b) * S.d0 i * W.H0.map (ρA i b) := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSourceR S W).d0 i = (matIn (rebaseFourR (S.RM i h).b W).e0
        (rebaseFourR (S.RM i h).b W).e1 ((S.RM i h).Y.d 0 1 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.d0 i = (matIn (S.RM i h).b.e0 (S.RM i h).b.e1
        ((S.RM i h).Y.d 0 1 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [e1, e2]
    unfold rebaseFourR
    rw [matIn_transR, Matrix.map_mul, Matrix.map_mul, map_famToStageA_ρF, map_famToStageA_ρF]
  · have e1 : (rebaseSourceR S W).d0 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.d0 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.mul_zero, Matrix.zero_mul]
    rfl

theorem rebaseR_d1 (i : ℕ) :
    (rebaseSourceR S W).d1 i = W.G2.map (ρA i b) * S.d1 i * W.H1.map (ρA i b) := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSourceR S W).d1 i = (matIn (rebaseFourR (S.RM i h).b W).e1
        (rebaseFourR (S.RM i h).b W).e2 ((S.RM i h).Y.d 1 2 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.d1 i = (matIn (S.RM i h).b.e1 (S.RM i h).b.e2
        ((S.RM i h).Y.d 1 2 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [e1, e2]
    unfold rebaseFourR
    rw [matIn_transR, Matrix.map_mul, Matrix.map_mul, map_famToStageA_ρF, map_famToStageA_ρF]
  · have e1 : (rebaseSourceR S W).d1 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.d1 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.mul_zero, Matrix.zero_mul]
    rfl

theorem rebaseR_d2 (i : ℕ) :
    (rebaseSourceR S W).d2 i = W.G3.map (ρA i b) * S.d2 i * W.H2.map (ρA i b) := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSourceR S W).d2 i = (matIn (rebaseFourR (S.RM i h).b W).e2
        (rebaseFourR (S.RM i h).b W).e3 ((S.RM i h).Y.d 2 3 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.d2 i = (matIn (S.RM i h).b.e2 (S.RM i h).b.e3
        ((S.RM i h).Y.d 2 3 rfl)).map (famToStageA i b) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [e1, e2]
    unfold rebaseFourR
    rw [matIn_transR, Matrix.map_mul, Matrix.map_mul, map_famToStageA_ρF, map_famToStageA_ρF]
  · have e1 : (rebaseSourceR S W).d2 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.d2 i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.mul_zero, Matrix.zero_mul]
    rfl

/-- The genuine-source condition depends only on the complexes, which the re-basing keeps. -/
theorem genuineStageSource_rebaseR {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
    {S : HomotopyFamilySource F.b N}
    (W : FullBases (MonoidAlgebra Lam (SignGroup F.b)) S.m0 S.m1 S.m2 N)
    (h : E3Gap_genuineStageSource (C := C) (D := D) S) :
    E3Gap_genuineStageSource (C := C) (D := D) (rebaseSourceR S W) :=
  h

end RebaseR

section LimitR

variable {b : ℕ} (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

theorem pack_conjR {m m' n' n : Type} [Fintype m'] [Fintype n']
    (G : Matrix m m' (MonoidAlgebra Lam (SignGroup b)))
    (M : (i : ℕ) → Matrix m' n' (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix n' n (MonoidAlgebra Lam (SignGroup b))) :
    StageModels.pack (fun i => G.map (ρA i b) * M i * H.map (ρA i b)) =
      G.map (ρP b) * StageModels.pack M * H.map (ρP b) := by
  refine Matrix.ext fun r c => funext fun i => ?_
  simp [StageModels.pack, Matrix.mul_apply, Finset.sum_apply, ρP_apply]

theorem limit_conjR {m m' n' n : Type} [Fintype m'] [Fintype n']
    (G : Matrix m m' (MonoidAlgebra Lam (SignGroup b)))
    (M : (i : ℕ) → Matrix m' n' (MonoidAlgebra (StageA i) (SignGroup b)))
    (H : Matrix n' n (MonoidAlgebra Lam (SignGroup b))) :
    (StageModels.pack (fun i => G.map (ρA i b) * M i * H.map (ρA i b))).map (ulimGA U hU) =
      G * (StageModels.pack M).map (ulimGA U hU) * H := by
  rw [pack_conjR, Matrix.map_mul, Matrix.map_mul]
  have hG : (G.map (ρP b)).map (ulimGA U hU) = G := Matrix.ext fun r c => ulimGA_ρP b U hU (G r c)
  have hH : (H.map (ρP b)).map (ulimGA U hU) = H := Matrix.ext fun r c => ulimGA_ρP b U hU (H r c)
  rw [hG, hH]

theorem limit_fromRows {m₁ m₂ n : Type}
    (M : (i : ℕ) → Matrix (m₁ ⊕ m₂) n (MonoidAlgebra (StageA i) (SignGroup b))) :
    (StageModels.pack M).map (ulimGA U hU) =
      fromRows ((StageModels.pack fun i => (M i).toRows₁).map (ulimGA U hU))
        ((StageModels.pack fun i => (M i).toRows₂).map (ulimGA U hU)) :=
  Matrix.ext fun r c => by rcases r with r | r <;> rfl

theorem limit_fromBlocks {m₁ m₂ n₁ n₂ : Type}
    (M : (i : ℕ) → Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) (MonoidAlgebra (StageA i) (SignGroup b))) :
    (StageModels.pack M).map (ulimGA U hU) =
      fromBlocks ((StageModels.pack fun i => (M i).toBlocks₁₁).map (ulimGA U hU))
        ((StageModels.pack fun i => (M i).toBlocks₁₂).map (ulimGA U hU))
        ((StageModels.pack fun i => (M i).toBlocks₂₁).map (ulimGA U hU))
        ((StageModels.pack fun i => (M i).toBlocks₂₂).map (ulimGA U hU)) :=
  Matrix.ext fun r c => by rcases r with r | r <;> rcases c with c | c <;> rfl

end LimitR

section LimitFieldsR

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 N) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite)

/-- The conjugate of the limit complex of the original source by the group-ring bases. -/
abbrev conjLimR : FullPreComplex (MonoidAlgebra Lam (SignGroup b)) :=
  conjFull (familyLimit S.models U hU) W

theorem limR_d0 : (StageModels.pack fun i => (rebaseSourceR S W).d0 i).map (ulimGA U hU) =
    W.G1 * fromRows ((StageModels.pack fun i => (S.d0 i).toRows₁).map (ulimGA U hU))
      ((StageModels.pack fun i => (S.d0 i).toRows₂).map (ulimGA U hU)) * W.H0 :=
  (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU)) (funext (rebaseR_d0 S W))).trans
    ((limit_conjR U hU W.G1 (fun i => S.d0 i) W.H0).trans
      (congrArg (fun X => W.G1 * X * W.H0) (limit_fromRows U hU fun i => S.d0 i)))

theorem limR_d1 : (StageModels.pack fun i => (rebaseSourceR S W).d1 i).map (ulimGA U hU) =
    W.G2 * fromBlocks ((StageModels.pack fun i => (S.d1 i).toBlocks₁₁).map (ulimGA U hU))
      ((StageModels.pack fun i => (S.d1 i).toBlocks₁₂).map (ulimGA U hU))
      ((StageModels.pack fun i => (S.d1 i).toBlocks₂₁).map (ulimGA U hU))
      ((StageModels.pack fun i => (S.d1 i).toBlocks₂₂).map (ulimGA U hU)) * W.H1 :=
  (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU)) (funext (rebaseR_d1 S W))).trans
    ((limit_conjR U hU W.G2 (fun i => S.d1 i) W.H1).trans
      (congrArg (fun X => W.G2 * X * W.H1) (limit_fromBlocks U hU fun i => S.d1 i)))

theorem limR_Y : (familyLimit (rebaseSourceR S W).models U hU).Y = (conjLimR S W U hU).Y :=
  congrArg Matrix.toRows₂ (limR_d0 S W U hU)

theorem limR_T : (familyLimit (rebaseSourceR S W).models U hU).T = (conjLimR S W U hU).T :=
  congrArg Matrix.toBlocks₂₁ (limR_d1 S W U hU)

theorem limR_B : (familyLimit (rebaseSourceR S W).models U hU).B = (conjLimR S W U hU).B :=
  congrArg Matrix.toBlocks₂₂ (limR_d1 S W U hU)

end LimitFieldsR

section SupportR

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]

/-- **The exact augmented support form of Lemma 9.7** (tex 5394–5424) for a pre-cancellation
complex over the group ring: the augmented new singular block is the block-diagonal Frobenius
matrix, and the augmented blocks `T` and `Y` vanish. -/
structure SupportShape (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (eN : C.N ≃ Fin 2 × N0) (L : FrobeniusBlocks N0) : Prop where
  hB0 : (C.B.submatrix eN.symm eN.symm).map ZInQ.Manuscript.RC.Determinant.aug =
    Matrix.blockDiagonal L.A
  hT0 : C.T.map (augR b) = 0
  hY0 : C.Y.map (augR b) = 0

variable {S : HomotopyFamilySource b (Fin 2 × N0)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {L : FrobeniusBlocks N0}

/-- **Support transfer** along a group-ring re-basing: the support form of the conjugated limit
gives the support blocks of the re-based source. -/
theorem supportBlocks_rebaseR
    (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 (Fin 2 × N0))
    (h : SupportShape (conjLimR S W U hU) (Equiv.refl _) L) :
    E3Gap_supportBlocks (rebaseSourceR S W).models U hU (Equiv.refl _) L where
  hB0 := by
    rw [limR_B]
    exact h.hB0
  hT0 := by
    rw [limR_T]
    exact h.hT0
  hY0 := by
    rw [limR_Y]
    exact h.hY0

/-- The support blocks of the limit give its support form at the identity bases. -/
theorem shape_one (A : E3Gap_supportBlocks S.models U hU (Equiv.refl _) L) :
    SupportShape (conjLimR S FullBases.one U hU) (Equiv.refl _) L where
  hB0 := by
    have e : (conjLimR S FullBases.one U hU).B = (familyLimit S.models U hU).B :=
      conjFull_one_B _
    rw [e]
    exact A.hB0
  hT0 := by
    have e : (conjLimR S FullBases.one U hU).T = (familyLimit S.models U hU).T :=
      conjFull_one_T _
    rw [e]
    exact A.hT0
  hY0 := by
    have e : (conjLimR S FullBases.one U hU).Y = (familyLimit S.models U hU).Y :=
      conjFull_one_Y _
    rw [e]
    exact A.hY0

end SupportR

section ModelsOneR

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)

theorem rebaseR_d0_one (i : ℕ) : (rebaseSourceR S FullBases.one).d0 i = S.d0 i := by
  rw [rebaseR_d0]
  show (1 : Matrix (Ix1 S.m0 S.m1 N) (Ix1 S.m0 S.m1 N) (MonoidAlgebra Lam (SignGroup b))).map
    (ρA i b) * S.d0 i * (1 : Matrix (Fin S.m0) (Fin S.m0) (MonoidAlgebra Lam (SignGroup b))).map
    (ρA i b) = S.d0 i
  rw [Matrix.map_one _ (map_zero (ρA i b)) (map_one (ρA i b)),
    Matrix.map_one _ (map_zero (ρA i b)) (map_one (ρA i b)), Matrix.one_mul, Matrix.mul_one]

theorem rebaseR_d1_one (i : ℕ) : (rebaseSourceR S FullBases.one).d1 i = S.d1 i := by
  rw [rebaseR_d1]
  show (1 : Matrix (Ix2 S.m1 S.m2 N) (Ix2 S.m1 S.m2 N) (MonoidAlgebra Lam (SignGroup b))).map
    (ρA i b) * S.d1 i *
    (1 : Matrix (Ix1 S.m0 S.m1 N) (Ix1 S.m0 S.m1 N) (MonoidAlgebra Lam (SignGroup b))).map
    (ρA i b) = S.d1 i
  rw [Matrix.map_one _ (map_zero (ρA i b)) (map_one (ρA i b)),
    Matrix.map_one _ (map_zero (ρA i b)) (map_one (ρA i b)), Matrix.one_mul, Matrix.mul_one]

theorem rebaseR_d2_one (i : ℕ) : (rebaseSourceR S FullBases.one).d2 i = S.d2 i := by
  rw [rebaseR_d2]
  show (1 : Matrix (Fin S.m2) (Fin S.m2) (MonoidAlgebra Lam (SignGroup b))).map (ρA i b) *
    S.d2 i *
    (1 : Matrix (Ix2 S.m1 S.m2 N) (Ix2 S.m1 S.m2 N) (MonoidAlgebra Lam (SignGroup b))).map
    (ρA i b) = S.d2 i
  rw [Matrix.map_one _ (map_zero (ρA i b)) (map_one (ρA i b)),
    Matrix.map_one _ (map_zero (ρA i b)) (map_one (ρA i b)), Matrix.one_mul, Matrix.mul_one]

theorem rebaseR_cycle_one (i : ℕ) : (rebaseSourceR S FullBases.one).cycle i = S.cycle i := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSourceR S FullBases.one).cycle i =
        famToStageA i b ∘ homotopyZ ((rebaseSourceR S FullBases.one).RM i h)
          ((rebaseSourceR S FullBases.one).z i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.cycle i = famToStageA i b ∘ homotopyZ (S.RM i h) (S.z i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have key : homotopyZ ((rebaseSourceR S FullBases.one).RM i h)
        ((rebaseSourceR S FullBases.one).z i) = homotopyZ (S.RM i h) (S.z i) := by
      change (rebaseFourR (S.RM i h).b FullBases.one).e1 ((S.RM i h).R.p.f 1 1 rfl (S.z i)) =
        (S.RM i h).b.e1 ((S.RM i h).R.p.f 1 1 rfl (S.z i))
      unfold rebaseFourR
      change Matrix.toLin' ((1 : Matrix (Ix1 S.m0 S.m1 N) (Ix1 S.m0 S.m1 N)
        (MonoidAlgebra Lam (SignGroup b))).map (ρF i b))
        ((S.RM i h).b.e1 ((S.RM i h).R.p.f 1 1 rfl (S.z i))) = _
      rw [Matrix.map_one _ (map_zero (ρF i b)) (map_one (ρF i b)), Matrix.toLin'_one,
        LinearMap.id_apply]
    rw [e1, e2, key]
    rfl
  · have e1 : (rebaseSourceR S FullBases.one).cycle i = 0 :=
      dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.cycle i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2]
    rfl

theorem rebaseR_row_one (i : ℕ) : (rebaseSourceR S FullBases.one).row i = S.row i := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSourceR S FullBases.one).row i =
        famToStageA i b ∘ homotopyRow ((rebaseSourceR S FullBases.one).RM i h)
          ((rebaseSourceR S FullBases.one).lam i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.row i = famToStageA i b ∘ homotopyRow (S.RM i h) (S.lam i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have key : homotopyRow ((rebaseSourceR S FullBases.one).RM i h)
        ((rebaseSourceR S FullBases.one).lam i) = homotopyRow (S.RM i h) (S.lam i) := by
      funext j
      change (S.lam i) ((S.RM i h).R.i.f 2 2 rfl
          ((rebaseFourR (S.RM i h).b FullBases.one).e2.symm (Pi.single j 1))) =
        (S.lam i) ((S.RM i h).R.i.f 2 2 rfl ((S.RM i h).b.e2.symm (Pi.single j 1)))
      unfold rebaseFourR
      change (S.lam i) ((S.RM i h).R.i.f 2 2 rfl ((S.RM i h).b.e2.symm
          (Matrix.toLin' ((1 : Matrix (Ix2 S.m1 S.m2 N) (Ix2 S.m1 S.m2 N)
            (MonoidAlgebra Lam (SignGroup b))).map (ρF i b)) (Pi.single j 1)))) = _
      rw [Matrix.map_one _ (map_zero (ρF i b)) (map_one (ρF i b)), Matrix.toLin'_one,
        LinearMap.id_apply]
    rw [e1, e2, key]
    rfl
  · have e1 : (rebaseSourceR S FullBases.one).row i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.row i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2]
    rfl

/-- **Identity group-ring bases leave the family models unchanged.** -/
theorem rebaseR_models_one : (rebaseSourceR S FullBases.one).models = S.models := by
  have h0 := rebaseR_d0_one S
  have h1 := rebaseR_d1_one S
  have h2 := rebaseR_d2_one S
  have hc := rebaseR_cycle_one S
  have hr := rebaseR_row_one S
  unfold HomotopyFamilySource.models
  simp only [h0, h1, h2, hc, hr]
  rfl

end ModelsOneR

end ZInQ.Contrib.OneProof.Ms7Mx.E3

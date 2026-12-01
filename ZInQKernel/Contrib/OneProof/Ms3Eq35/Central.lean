import ZInQKernel.Contrib.OneProof.MsEq35.Package
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Fibre
import ZInQKernel.Contrib.OneProof.Ms3Eq35.RankCount

/-!
# The class is not a boundary, and generic corank one, from the central fibre

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4927–4934): "The starting generic kernel has rank one. Indeed, at a known simple zero the
ordinary class is nonzero. Equation (4.5), with its bounded nonzero multiplier, makes the retained
central class nonzero. Over `Λ_{(t)}` cancel the degree-zero and degree-three disks. If the
generic kernel of the resulting two-term free complex vanished, the actual lifted cycle would
vanish, contradicting its central value. Semicontinuity bounds that kernel by the central
dimension one."

For a four-term model `c` over `Λ` (the inner limit of the retained stage models) and its image
over `Λ_{(2)}`, the central fibre is `c` at `t = 0`, over `ℚ₂`. The text's three central facts are
recorded as statements on that fibre (`CentralFibreFacts`):

* `h0` (`H⁰ = 0` at the central fibre): `d0(0)` is injective over `ℚ₂`;
* `cls` (the retained central class is nonzero, (4.5) at a known simple zero): `z(0)` is not a
  boundary over `ℚ₂`;
* `dim1` (central dimension one): `rank_{ℚ₂} d1(0) + a₀ + 1 ≥ a₁`, i.e. with `h0`,
  `dim_{ℚ₂} H¹ ≤ 1` at the central fibre.

They are the content of Lemma 8.8 (the central fibre of the inner-limit model is the central
complex `C_K`, tex 3895–3986) together with (4.5) and the simple zero; that lemma is not proved
here.

PROVED here:
* **`notBdry_of_central`**: the class of the model over `Λ_{(2)}` is not a boundary
  (`not_bdry_of_central`: peel off powers of `t`);
* **`genericCorankOne_of_central`**: the minimal completed model has generic corank at most one
  (semicontinuity `rank_central_le_rank_generic`, the two-term reduction
  `rank_le_rank_of_twoTerm` and the minimal reduction `rank_le_of_minimal`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open Matrix
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Limits (Lambda)
open ZInQ.Manuscript.RC.Rings (LambdaTwo)

variable {a : Fin 4 → ℕ}

/-- **The central fibre facts of a four-term model over `Λ`** (tex 4927–4934, through
Lemma 8.8, tex 3895–3986, and (4.5)). Kind: definition (a statement; manuscript inputs). -/
structure CentralFibreFacts (c : FourModel Lambda a) : Prop where
  /-- `H⁰ = 0` at the central fibre over `ℚ₂` -/
  h0 : CentralH0ZeroQ c.d0
  /-- the retained central class is nonzero over `ℚ₂` -/
  cls : CentralClassNonzeroQ c.d0 c.z
  /-- central dimension one -/
  dim1 : a 1 ≤ (c.d1.map ev0Q).rank + a 0 + 1

/-- `(2)`-complement in `Λ` consists of nonzerodivisors. Kind: PROVED. -/
theorem primeCompl_le_nonZeroDivisors :
    (Ideal.span {(2 : Lambda)}).primeCompl ≤ nonZeroDivisors Lambda :=
  le_nonZeroDivisors_of_noZeroDivisors fun h => h (Ideal.zero_mem _)

/-- **The class is not a boundary over `Λ_{(2)}`** (tex 4927–4930). Kind: PROVED. -/
theorem notBdry_of_central (c : FourModel Lambda a) (hc : CentralFibreFacts c) :
    ∀ y, (c.map (algebraMap Lambda LambdaTwo)).z ≠ (c.map (algebraMap Lambda LambdaTwo)).d0 *ᵥ y :=
  fun y => not_bdry_of_central (R := LambdaTwo) (Ideal.span {(2 : Lambda)}).primeCompl
    primeCompl_le_nonZeroDivisors hc.h0.toZ hc.cls.toZ y

/-- A matrix over a field with a left inverse has full column rank. Kind: PROVED. -/
theorem rank_eq_of_leftInv {K : Type*} [Field K] {m n : ℕ} (d : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (hL : L * d = 1) : d.rank = n := by
  have hinj : Function.Injective d.mulVec := by
    intro x y hxy
    have := congrArg (fun v => L *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec, hL] using this
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card (Matrix.mulVec_injective_iff.1 hinj),
    Fintype.card_fin]

/-- `Λ → Λ_{(2)} → Frac Λ` is `Λ → Frac Λ`. Kind: PROVED. -/
theorem algebraMap_lambdaTwo_FL (x : Lambda) :
    algebraMap LambdaTwo FL (algebraMap Lambda LambdaTwo x) = algebraMap Lambda FL x :=
  (IsScalarTower.algebraMap_apply Lambda LambdaTwo FL x).symm

/-- **Generic corank one of the minimal completed model** (tex 4930–4934): from the central
dimension one by semicontinuity, through the two cancellations. Kind: PROVED. -/
theorem genericCorankOne_of_central (c : FourModel Lambda a) (hc : CentralFibreFacts c)
    (hR : ReductionHyp (c.map (algebraMap Lambda LambdaTwo))) : hR.GenericCorankOne := by
  classical
  set φ : LambdaTwo →+* FL := algebraMap LambdaTwo FL
  set c2 := c.map (algebraMap Lambda LambdaTwo)
  -- semicontinuity
  have hsemi := rank_central_le_rank_generic c.d1
  have hd1 : c2.d1.map φ = c.d1.map (algebraMap Lambda FracL) := by
    ext i j
    exact algebraMap_lambdaTwo_FL _
  -- `d0` has full rank generically
  obtain ⟨L, hL⟩ := exists_leftInv_of_resLeftInv hR.resH0
  have hd0 : (c2.d0.map φ).rank = a 0 := by
    apply rank_eq_of_leftInv _ (L.map φ)
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero φ) (map_one φ)]
  -- the two-term reduction
  set X := hR.red
  have h10 : c2.d1.map φ * c2.d0.map φ = 0 := by
    rw [← Matrix.map_mul, hR.holds.h10, Matrix.map_zero _ (map_zero φ)]
  have hπι1 : X.π1.map φ * X.ι1.map φ = 1 := by
    rw [← Matrix.map_mul, X.hπι1, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hcommι : c2.d1.map φ * X.ι1.map φ = X.ι2.map φ * X.D.map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, X.hcommι]
  have hπd0 : X.π1.map φ * c2.d0.map φ = 0 := by
    rw [← Matrix.map_mul, X.hπd0, Matrix.map_zero _ (map_zero φ)]
  have h2 := rank_le_rank_of_twoTerm (c2.d0.map φ) (c2.d1.map φ) (X.D.map φ) (X.ι1.map φ)
    (X.π1.map φ) (X.ι2.map φ) h10 hπι1 hcommι hπd0 X.hb1 hd0
  -- the square model
  have hsq : (hR.sqD.map φ).rank = (X.D.map φ).rank := by
    have e : hR.sqD.map φ = (X.D.map φ).submatrix (finCongr hR.b_eq) (Equiv.refl _) := by
      ext i j
      rfl
    rw [e, Matrix.rank_submatrix]
  -- the minimal reduction
  set Y := hR.minRed
  have hPP : Y.P.map φ * Y.P'.map φ = 1 := by
    rw [← Matrix.map_mul, Y.hPP', Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hQQ : Y.Q.map φ * Y.Q'.map φ = 1 := by
    rw [← Matrix.map_mul, Y.hQQ', Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hD : Y.P.map φ * hR.sqD.map φ * Y.Q.map φ =
      (Matrix.fromBlocks (1 : Matrix (Fin Y.c) (Fin Y.c) FL) 0 0 (Y.M'.map φ)).submatrix
        Y.e.symm Y.e.symm := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, Y.hD]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    rcases Y.e.symm i with i' | i' <;> rcases Y.e.symm j with j' | j' <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, apply_ite φ]
  have h3 := rank_le_of_minimal (hR.sqD.map φ) (Y.P.map φ) (Y.P'.map φ) (Y.Q.map φ)
    (Y.Q'.map φ) (Y.M'.map φ) Y.e hPP hQQ hD
  have hmin : (hR.minM.map φ).rank = (Y.M'.map φ).rank := by
    have e : hR.minM.map φ = (Y.M'.map φ).submatrix hR.eK.symm hR.eK.symm := by
      ext i j
      rfl
    rw [e, Matrix.rank_submatrix]
  -- counting
  have hk := hR.k_pos
  have hck := Y.hck
  have hb1 := X.hb1
  have hdim := hc.dim1
  unfold ReductionHyp.GenericCorankOne
  change Y.k - 1 ≤ (hR.minM.map φ).rank
  rw [hd1] at h2
  have hbb : hR.b = X.b1 := rfl
  omega

end ZInQ.Contrib.OneProof.Ms3Eq35

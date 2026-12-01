import ZInQKernel.Contrib.OneProof.Ms2Switches.QuadStep
import ZInQKernel.Contrib.OneProof.Ms2Switches.StageFibre

/-!
# Sign dimensions of a four-term complex with an involution, and their homotopy invariance

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, the quadratic case
(tex 5010–5043: "The action `c^τ(g) = J c(τ⁻¹ g τ)` on cocycles gives a `k`-linear involution on
cohomology … We write `V = V_+ ⊕ V_-` for the resulting cohomology signs"), and Lemma
`ex:limits-inner-limit` (tex 4448–4450: retained homotopy inverses remain homotopy inverses).

For a four-term complex `C` over a field and a matrix `τ¹` acting on its degree-one term:

* `h1Sign C τ¹ δ` (definition): `dim Z¹(C)^δ − dim B¹(C)^δ`, the `δ`-part of `H¹(C)`;
* **`h1Sign_add`** (PROVED): for an involution compatible with the differentials and `2 ≠ 0`,
  `h1Sign 1 + h1Sign (−1) = dim Z¹ − dim B¹`;
* **`htpy_h1Sign_eq`** (PROVED): a homotopy equivalence whose degree-one maps intertwine
  the involutions preserves the sign dimensions;
* **`h1Sign_cxS`**, **`h1Sign_cxF`** (PROVED): on `C_S`, `C_F` of a split diagram with the
  involution
  `τ¹ ⊕ (∓J)` they are the lane's `h1SSign`, `h1FSign`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Switches

open Matrix Module
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.Ms2Switches

variable {k : Type*} [Field k]
  {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype κ0] [Fintype κ1] [Fintype κ2] [Fintype κ3] [DecidableEq ι0] [DecidableEq ι1]
  [DecidableEq ι2] [DecidableEq ι3] [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2]
  [DecidableEq κ3]

/-- **The `δ`-part of `H¹`** of a four-term complex under `τ¹`: `dim Z¹^δ − dim B¹^δ`.
Kind: definition. -/
def h1Sign (C : FourCx k ι0 ι1 ι2 ι3) (τ1 : Matrix ι1 ι1 k) (δ : k) : ℕ :=
  finrank k (signPart τ1.mulVecLin δ (LinearMap.ker C.d1.mulVecLin)) -
    finrank k (signPart τ1.mulVecLin δ (LinearMap.range C.d0.mulVecLin))

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
theorem range_le_ker (C : FourCx k ι0 ι1 ι2 ι3) :
    LinearMap.range C.d0.mulVecLin ≤ LinearMap.ker C.d1.mulVecLin := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, C.d10, zero_mulVec]

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι2] [DecidableEq ι3] in
/-- **The sign parts of `H¹` add up** under an involution compatible with the differentials,
when `2 ≠ 0`. Kind: PROVED. -/
theorem h1Sign_add (h2 : (2 : k) ≠ 0) (C : FourCx k ι0 ι1 ι2 ι3) (τ0 : Matrix ι0 ι0 k)
    (τ1 : Matrix ι1 ι1 k) (τ2 : Matrix ι2 ι2 k) (h11 : τ1 * τ1 = 1) (h0 : τ1 * C.d0 = C.d0 * τ0)
    (h1 : τ2 * C.d1 = C.d1 * τ1) :
    h1Sign C τ1 1 + h1Sign C τ1 (-1) =
      finrank k (LinearMap.ker C.d1.mulVecLin) - finrank k (LinearMap.range C.d0.mulVecLin) := by
  unfold h1Sign
  have hσσ : ∀ c, τ1.mulVecLin (τ1.mulVecLin c) = c := by
    intro c; simp only [mulVecLin_apply, mulVec_mulVec, h11, one_mulVec]
  have hZs : ∀ c ∈ LinearMap.ker C.d1.mulVecLin, τ1.mulVecLin c ∈ LinearMap.ker C.d1.mulVecLin := by
    intro c hc
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hc ⊢
    rw [mulVec_mulVec, ← h1, ← mulVec_mulVec, hc, mulVec_zero]
  have hBs : ∀ y ∈ LinearMap.range C.d0.mulVecLin,
      τ1.mulVecLin y ∈ LinearMap.range C.d0.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    refine ⟨τ0 *ᵥ w, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, h0]
  have hBZ := range_le_ker C
  have eZ := finrank_eq_signPart_add h2 _ hσσ _ hZs
  have eB := finrank_eq_signPart_add h2 _ hσσ _ hBs
  have l1 : finrank k (signPart τ1.mulVecLin 1 (LinearMap.range C.d0.mulVecLin)) ≤
      finrank k (signPart τ1.mulVecLin 1 (LinearMap.ker C.d1.mulVecLin)) :=
    Submodule.finrank_mono (inf_le_inf_right _ hBZ)
  have l2 : finrank k (signPart τ1.mulVecLin (-1) (LinearMap.range C.d0.mulVecLin)) ≤
      finrank k (signPart τ1.mulVecLin (-1) (LinearMap.ker C.d1.mulVecLin)) :=
    Submodule.finrank_mono (inf_le_inf_right _ hBZ)
  omega

section Htpy

variable {C : FourCx k ι0 ι1 ι2 ι3} {C' : FourCx k κ0 κ1 κ2 κ3}

/-- One inequality of the sign invariance. Kind: PROVED. -/
theorem htpy_h1Sign_le (H : FourCxHtpyEquiv C C') (τ1 : Matrix ι1 ι1 k) (τ1' : Matrix κ1 κ1 k)
    (hf : H.f1 * τ1 = τ1' * H.f1) (δ : k) :
    finrank k (signPart τ1.mulVecLin δ (LinearMap.ker C.d1.mulVecLin)) +
        finrank k (signPart τ1'.mulVecLin δ (LinearMap.range C'.d0.mulVecLin)) ≤
      finrank k (signPart τ1'.mulVecLin δ (LinearMap.ker C'.d1.mulVecLin)) +
        finrank k (signPart τ1.mulVecLin δ (LinearMap.range C.d0.mulVecLin)) := by
  refine finrank_add_le_of_pull H.f1.mulVecLin _ _ _ _
    (inf_le_inf_right _ (range_le_ker C')) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_signPart, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply] at hv
    rw [mem_signPart, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVecLin_apply,
      mulVec_mulVec, H.hf1, ← mulVec_mulVec, hv.1, mulVec_zero, mulVec_mulVec, ← hf,
      ← mulVec_mulVec, hv.2, mulVec_smul]
    exact ⟨rfl, rfl⟩
  · intro v hv hfv
    rw [mem_signPart, LinearMap.mem_ker, mulVecLin_apply] at hv
    rw [mem_signPart] at hfv ⊢
    refine ⟨?_, hv.2⟩
    obtain ⟨w, hw⟩ := hfv.1
    rw [mulVecLin_apply, mulVecLin_apply] at hw
    refine ⟨H.g0 *ᵥ w - H.h1 *ᵥ v, ?_⟩
    rw [mulVecLin_apply]
    have e := congrArg (· *ᵥ v) H.hh1
    simp only [sub_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, hv.1, mulVec_zero,
      add_zero] at e
    rw [← hw, mulVec_mulVec (M := H.g1), ← H.hg0, ← mulVec_mulVec] at e
    rw [mulVec_sub]
    rw [sub_eq_iff_eq_add] at e ⊢
    rw [e]; abel

/-- **Homotopy invariance of the sign dimensions**: if the degree-one maps of a homotopy
equivalence intertwine the involutions, the `δ`-parts of `H¹` have equal dimension.
Kind: PROVED. -/
theorem htpy_h1Sign_eq (H : FourCxHtpyEquiv C C') (τ1 : Matrix ι1 ι1 k) (τ1' : Matrix κ1 κ1 k)
    (hf : H.f1 * τ1 = τ1' * H.f1) (hg : H.g1 * τ1' = τ1 * H.g1) (δ : k) :
    h1Sign C τ1 δ = h1Sign C' τ1' δ := by
  have a := htpy_h1Sign_le H τ1 τ1' hf δ
  have b := htpy_h1Sign_le H.symm τ1' τ1 hg δ
  have c1 : finrank k (signPart τ1.mulVecLin δ (LinearMap.range C.d0.mulVecLin)) ≤
      finrank k (signPart τ1.mulVecLin δ (LinearMap.ker C.d1.mulVecLin)) :=
    Submodule.finrank_mono (inf_le_inf_right _ (range_le_ker C))
  have c2 : finrank k (signPart τ1'.mulVecLin δ (LinearMap.range C'.d0.mulVecLin)) ≤
      finrank k (signPart τ1'.mulVecLin δ (LinearMap.ker C'.d1.mulVecLin)) :=
    Submodule.finrank_mono (inf_le_inf_right _ (range_le_ker C'))
  unfold h1Sign
  omega

end Htpy

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι3] in
/-- **On `C_S` the sign dimensions are the lane's `h1SSign`.** Kind: PROVED. -/
theorem h1Sign_cxS (D : SwData k ι0 ι1 ι2 ι3) (h : D.Holds) (T : InvData k ι0 ι1 ι2 ι3) (δ : k) :
    h1Sign (D.cxS h) (fromBlocks T.τ1 0 0 (-T.J)) δ = D.h1SSign T δ := rfl

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι3] in
/-- **On `C_F` the sign dimensions are the lane's `h1FSign`.** Kind: PROVED. -/
theorem h1Sign_cxF (D : SwData k ι0 ι1 ι2 ι3) (h : D.Holds) (T : InvData k ι0 ι1 ι2 ι3) (δ : k) :
    h1Sign (D.cxF h) (fromBlocks T.τ1 0 0 T.J) δ = D.h1FSign T δ := rfl

end ZInQ.Contrib.OneProof.Ms3Switches

import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV210
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarColmezLeaf

/-! # The headline form of the de Rham input from Colmez's pairing

The headline binder `hC : ∀ h (hh : Odd h), V2DeRhamLeaf (ellE ℓ h)` follows from
`∀ h (hh : Odd h), ColmezPairingLeaf (ellE ℓ h)` (at the instance `ellHE ℓ h hh`) (`hC_of_colmez`), one for one.
-/

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.Even.AssembledV2

/-- **`hC` from Colmez's pairing**, for every odd twist. -/
theorem hC_of_colmez {ℓ : ℕ} [NeZero ℓ]
    (hCol : ∀ (h : ℤ) (hh : Odd h), @ColmezPairingLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (h : ℤ) (hh : Odd h) : @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh) :=
  @v2DeRhamLeaf_of_colmez (ellE ℓ h) (ellHE ℓ h hh) (hCol h hh)

end ZInQ.Manuscript.RC.Even.ExpStar

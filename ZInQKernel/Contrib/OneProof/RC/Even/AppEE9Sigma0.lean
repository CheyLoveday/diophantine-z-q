import ZInQKernel.Contrib.OneProof.GaloisSixTermAtK16S
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Hb

/-! # The σ₀ adapter: the six-term witness on `S'` in positive-complex form (skeleton)

For a six-term witness `X : SixTermAt ℓ h S'` (the six-term lane's data on the place set `S'`, e.g.
`S' = k16S`), the central data's `P` and `H2p` are identified with the inverse limits of
`H¹(C⁺(A_n))` and `H²(C⁺(A_n))` of the positive complexes of the tower `A_n` of `gsTowerS S'`:
`sigmaEP X`, `sigmaEH X` (the six-term lane's `eP`, `eH` followed by `sysQPosEquiv`). Under them,
`sigmaEP_coneA` (the square `ha`): the class `(coneAHom 0).lim t` is, at level `n`, the boundary of the real
class of `t_n`. (The square `π` is read through checkpoint 4's `levQ_coneB`, sign-free with lane (c)'s
`fiberToSource`; it is not restated here.)

The comparison with lane (c)'s posC at the tower coefficient `towM` (via `posComplexIsoOfIso`) and with the
model's `CentralAt` data is the instantiation step that follows.
-/

noncomputable section

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataS_compact gsDataS_t2 gsDataS_td

variable {ℓ : ℕ} {h : ℤ} [(ellE ℓ h).IsElliptic] {S' : Finset ℕ} (X : SixTermAt ℓ h S')

/-- **`e_P` at `S'`**: `C.P ≃ (lim_n H¹(C⁺(A_n)))`. -/
def sigmaEP :
    X.C.P ≃ₗ[ℤ_[2]] (posSys (gsTowerS S' (ellE ℓ h) X.invv X.invR)
      (extContNatA (gsDataS S' X.invv X.invR).G) 0 X.h1 (finiteCohReal_S S' X.invv X.invR)).L :=
  X.eP.trans (sysQPosEquiv _ _ 0 _ _)

/-- **`e_H` at `S'`**: `C.H2p ≃ (lim_n H²(C⁺(A_n)))`. -/
def sigmaEH :
    X.C.H2p ≃ₗ[ℤ_[2]] (posSys (gsTowerS S' (ellE ℓ h) X.invv X.invR)
      (extContNatA (gsDataS S' X.invv X.invR).G) 1 X.h1 (finiteCohReal_S S' X.invv X.invR)).L :=
  X.eH.trans (sysQPosEquiv _ _ 1 _ _)

/-- **The square `ha`** at `S'`, for a class of the form `eP⁻¹((coneAHom 0).lim t)`. -/
theorem sigmaEP_coneA (t : ((gsTowerS S' (ellE ℓ h) X.invv X.invR).sysHR 0
      (finiteCohReal_S S' X.invv X.invR)).L) (n : ℕ) :
    (sigmaEP X (X.eP.symm (((gsTowerS S' (ellE ℓ h) X.invv X.invR).coneAHom 0 X.h1
        (finiteCohReal_S S' X.invv X.invR)).lim t))).1 n =
      realBoundary ((gsTowerS S' (ellE ℓ h) X.invv X.invR).A n)
        (realCls ((gsTowerS S' (ellE ℓ h) X.invv X.invR).A n) (t.1 n)) := by
  rw [sigmaEP, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact sysQPosEquiv_coneA _ _ (extContNatA_degZero _) _ _ t n

end ZInQ.Manuscript.RC.Even.AppE

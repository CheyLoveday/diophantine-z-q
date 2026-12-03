import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoPeriodUniform
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEEllKatoConstituent

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoPeriodUniform` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even.KatoLS ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.CloudB3RC53
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- **The universal `L_S` reading at the level of `K`**: for every level `D` and character `χ` mod `D`,
Kato's reading of `L_{prime(2DN)}(f, χ, 1)` for the uniform period datum. -/
def EllKatoUniformNC.KatoLSReadingAll (K : EllKatoUniformNC ℓ N hℓ hNp L cE) : Prop :=
  ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D),
    KatoLSReadingPd K.Pd (2 * D * K.W.N).primeFactors D χ

/-- **Each node's reading is an instance of the universal one** (PROVED). -/
theorem EllKatoUniformNC.katoLSReading_of_all (K : EllKatoUniformNC ℓ N hℓ hNp L cE)
    (h : K.KatoLSReadingAll) {M : ℕ} [NeZero M] (Zl : KatoZetaDataLoc K.W M K.Pd) (zl : Zl.ZlocCoord)
    (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D) :
    KatoLSReading (Zl.toZetaDataWith zl) (2 * D * K.W.N).primeFactors D χ :=
  katoLSReading_of_pd Zl zl (h D χ)

end ZInQ.Manuscript.RC.Even.ExpStar

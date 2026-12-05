import ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffSixTerm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenSource

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffSixTerm` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT
namespace ZInQ.Manuscript.RC.Even.ZeroIff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53
attribute [local instance] gsDataSDecEq
/-- **`zero_iff` at one corank-zero constituent, on the six-term objects** (PROVED: corank-zero
duality). For the twist `E = qtwist E₀ h`, six-term data `(S, invv, invR, hloc, h1, h2)` (the same
data the constituent's length input is built from), a dual exponential `dexp` on the local limit at
two and the central class `z`, the four inputs give `u₀ = 0 ↔ L_*(h) = 0`. -/
theorem zero_iff_at_sixTermNC {E₀ : WeierstrassCurve ℚ} {Lc : CentralNormalizationNC E₀} {h : ℤ}
    {u₀ : ℚ_[2]} (S : Finset ℕ) [(qtwist E₀ h).IsElliptic]
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hloc : (gsDataS S invv invR).FiniteCohLocal) (h1 : (gsDataS S invv invR).FiniteCohGS)
    (h2 : 2 ∈ S)
    (dexp : (sysLoc S (qtwist E₀ h) invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] ℚ_[2])
    (z : ((gsTowerS S (qtwist E₀ h) invv invR).sysH 1 h1).L)
    (hcen : u₀ = 0 ↔
      z ∈ Submodule.torsion ℤ_[2] ((gsTowerS S (qtwist E₀ h) invv invR).sysH 1 h1).L)
    (hsel : CompactSelmerTorsion (resv S (qtwist E₀ h) invv invR hloc h1 (placeTwo S h2)).lim
      (K₂ S (qtwist E₀ h) invv invR hloc h2))
    (hinj : DexpKerLeKummer dexp (K₂ S (qtwist E₀ h) invv invR hloc h2))
    (hK3 : dexp ((resv S (qtwist E₀ h) invv invR hloc h1 (placeTwo S h2)).lim z) = 0 ↔
      Lc.Lstar h = 0) :
    u₀ = 0 ↔ Lc.Lstar h = 0 := by
  rw [hcen, mem_torsion_iff_dexp_eq_zero _ _ dexp hsel hinj, hK3]

end ZInQ.Manuscript.RC.Even.ZeroIff

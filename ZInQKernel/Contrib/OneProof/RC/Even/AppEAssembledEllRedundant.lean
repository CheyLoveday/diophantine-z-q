import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllNative

/-!
# Theorem 5.3, App E for `E_ℓ`: two redundant Kato-side fields (version 2.5 pieces)

The rational basis vector `e_B^±` of the sign part and the coordinate `b_ε` of `δ(f, 1, ξ)` along it are nonzero as
soon as `δ(f, 1, ξ)` has a nonzero sign part: if either vanished, the identity `hδ` would make the sign part of
`δ(f, 1, ξ)` zero. The nonvanishing of that sign part is the choice of `ξ` (`xi`), which the receivers' printed bundle
carries at the same node. So the core's `heB` and the uniform data's `hbε` (read only at the signs of the constituents)
follow from the other inputs.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.GaloisPT
open scoped TensorProduct

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : (v : placesS (famS N fam x)) →
    CategoryTheory.Abelian.Ext (ZInQ.Contrib.HochschildSerre.trivialZDisc (GvS (famS N fam x) v))
      ((pullbackDisc (φvS (famS N fam x) v)).obj (μS (famS N fam x))) 2 →+ Λ₂}
  {invR : CategoryTheory.Abelian.Ext (ZInQ.Contrib.HochschildSerre.trivialZDisc ↥(HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS (famS N fam x)))).obj (μS (famS N fam x))) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- The sign of `h_x` squares to one. -/
theorem sign_sq_eq_one (h : ℤ) : ((if 0 < h then 1 else -1 : ℂ)) ^ 2 = 1 := by
  split_ifs <;> norm_num

/-- **`e_B^± ≠ 0` from `hδ` and the choice of `ξ`** (PROVED). -/
theorem eB_ne_zero_of_xi (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hxi : ∀ ε : ℂ, ε ^ 2 = 1 →
      ZD.pmPart (P.Zl.toZetaDataWith P.zl) ε ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (P.Zl.toZetaDataWith P.zl)) ≠ 0) :
    (P.Zl.toZetaDataWith P.zl).eB (decide (0 < fam.h x)) ≠ 0 := by
  intro h0
  have hd := P.hδ
  rw [h0, TensorProduct.tmul_zero, smul_zero] at hd
  exact hxi _ (sign_sq_eq_one (fam.h x)) hd

/-- **`b_ε ≠ 0` at the constituent's sign, from `hδ` and the choice of `ξ`** (PROVED). -/
theorem bε_ne_zero_of_xi (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hxi : ∀ ε : ℂ, ε ^ 2 = 1 →
      ZD.pmPart (P.Zl.toZetaDataWith P.zl) ε ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (P.Zl.toZetaDataWith P.zl)) ≠ 0) :
    K.bε (decide (0 < fam.h x)) ≠ 0 := by
  intro h0
  have hd := P.hδ
  rw [h0] at hd
  simp only [Rat.cast_zero, zero_smul] at hd
  exact hxi _ (sign_sq_eq_one (fam.h x)) hd

end ZInQ.Manuscript.RC.Even.AssembledV2

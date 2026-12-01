import ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffSixTerm
import ZInQKernel.Contrib.OneProof.ShaPairingNaturalProof

/-!
# Theorem 5.3, Lane RC11-even: `zero_iff` for `E_ℓ^{(h)}`, edition-C six-term inputs

This file restates `zero_iff_ell_at` (AppEZeroIffEll) with the compact Selmer torsion taken from
the six-term lane's edition-C `compactSelmerTorsion_ell_of_corankZero'`. That lemma has no
`WeilTowerCompat` binder, so this statement has no `hLvl`.

* `zero_iff_ell_at'` (PROVED: corank-zero duality). At a corank-zero constituent `x`, the curve is
  `ellE ℓ h = qtwist (Ecurve ℓ) h` and the places are `ellS N h U`. Its inputs:
  * the six-term witness `invv`, `invR`, `h1`, `hloc`, with `KummerSelfAnnihilatingPR` (a
    conjunct of the joint hypotheses returned with the witness);
  * Milne's Prop. 8.1(c) `hM`, the Weil family `ep`, Milne ADT I Lemma 3.3 printed (`hpr`), and
    the real-place form
    (`hLR : MilneADT_I_3_7_real`, proved natively by `milneADT_I_3_7_real_proved`);
  * `CorankZero`;
  * a dual exponential `dexp` on the local limit at two and a global class `z`;
  * the three remaining inputs of corank-zero duality: the central criterion `hcen`,
    `DexpKerLeKummer` and the (K3) criterion `hK3`.
-/

noncomputable section

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.ZeroIff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53

attribute [local instance] gsDataSDecEq

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  [(ellE ℓ h).IsElliptic]

include hℓ hh in
/-- **`zero_iff` at one corank-zero constituent `E_ℓ^{(h)}`, edition-C form** (PROVED:
`zero_iff_at_sixTerm` with compact Selmer torsion from `compactSelmerTorsion_ell_of_corankZero'`). -/
theorem zero_iff_ell_at' {Lc : CentralNormalization (Ecurve ℓ)} {u₀ : ℚ_[2]}
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
    (hloc : (gsDataS (ellS N h U) invv invR).FiniteCohLocal)
    (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n)
    (hPR : KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : CorankZero (Ecurve ℓ) h)
    (dexp : (sysLoc (ellS N h U) (ellE ℓ h) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).L →ₗ[ℤ_[2]] ℚ_[2])
    (z : ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysH 1 h1).L)
    (hcen : u₀ = 0 ↔
      z ∈ Submodule.torsion ℤ_[2] ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysH 1 h1).L)
    (hinj : DexpKerLeKummer dexp
      (K₂ (ellS N h U) (ellE ℓ h) invv invR hloc (two_mem_ellS hNp.ne_zero h U)))
    (hK3 : dexp ((resv (ellS N h U) (ellE ℓ h) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).lim z) = 0 ↔ Lc.Lstar h = 0) :
    u₀ = 0 ↔ Lc.Lstar h = 0 :=
  zero_iff_at_sixTerm (E₀ := Ecurve ℓ) (ellS N h U) invv invR hloc h1
    (two_mem_ellS hNp.ne_zero h U) dexp z hcen
    (compactSelmerTorsion_ell_of_corankZero' hℓ hNp hh U hM invv invR h1 hloc ep
      (kummerSelfAnnihilating_of_PR _ _ (two_mem_ellS hNp.ne_zero h U) ep invv invR hPR) hpr hLR hcz)
    hinj hK3

end ZInQ.Manuscript.RC.Even.ZeroIff

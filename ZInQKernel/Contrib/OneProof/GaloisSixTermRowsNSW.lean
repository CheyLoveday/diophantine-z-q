import ZInQKernel.Contrib.OneProof.GaloisSixTermRowsBuild
import ZInQKernel.Contrib.OneProof.GaloisH3RealInjective

/-! # The six-term hypotheses from the rows, with `H³` injectivity derived

`ellSixTermHypW_of_rowsNSW` is `ellSixTermHypW_of_rows` with its `H³`-injectivity argument
supplied by `ExplicitH3.hH3_of_hNSWZ` from the headline's NSW (8.6.10)(ii) binder `hNSWZ`, so the
constructor has no hypothesis beyond the rows and the existing headline binders.
-/

universe w

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.MilneII29Printed

attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic
  ZInQ.Manuscript.RC.Even.Assembled.ellE_isElliptic_fam

/-- **The six-term hypotheses of every constituent, from the rows and NSW (8.6.10)(ii).** -/
noncomputable def ellSixTermHypW_of_rowsNSW {ℓ : ℕ} [NeZero ℓ] {N : ℕ} (hN : EllPinnedN ℓ N)
    (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hM81 : MilneEC2Prop81All) (hW : WeilAVRow ℓ N) (hR2 : GlobalFinite415)
    (hT : LocalTate718W.{w}) (hR3 : ADTI33Row) (hR5 : NSWDualityRowAll) (hR5f : PRKummerRow ℓ hN)
    (hNSWZ : ∀ fam : BinaryFamily N, AppE.NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)) :
    EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)) :=
  ellSixTermHypW_of_rows hN hN6 hM81 hW hR2 hT hR3 hR5 hR5f
    (ExplicitH3.hH3_of_hNSWZ hN hN6 (NeZero.ne ℓ) hNSWZ) fam x hcz

end ZInQ.Contrib.GaloisPT

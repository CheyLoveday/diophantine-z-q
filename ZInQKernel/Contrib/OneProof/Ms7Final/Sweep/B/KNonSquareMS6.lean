import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Core
import ZInQKernel.Contrib.OneProof.Ms7Final.Sweep.B.KNonSquare

/-!
# The companion is negative at the MS6 index binder, and a fundamental discriminant is not `1`

Manuscript `diophantine_zq.tex`, the companion as a negative odd fundamental discriminant
(tex 2404–2408, 2720–2722).

* `kfin_neg_companionFact`, `kfin_ne_one_companionFact`, `kfin_not_isSquare_companionFact`,
  `kfin_not_isSquare_rat_companionFact` (PROVED): the binder `CompanionFact` of the MS6 address
  data (first conjunct `kfin < 0`);
* `ne_one_of_isFundamentalDiscriminant` (PROVED): the definition of a fundamental discriminant
  excludes `1` explicitly; `k_ne_one_ringInstance'` (PROVED): so the ring-instance path excludes
  `k = 1` by two separate conjuncts of `IsRoughCompanion`.

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepB

open ZInQ.Manuscript.RC
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)

section MS6

variable {ℓ : ℕ} {D : RCData ℓ}

/-- **At the MS6 index binder the companion is negative.** PROVED. -/
theorem kfin_neg_companionFact (hc : CompanionFact D) : D.kfin < 0 :=
  hc.1

/-- At the MS6 index binder, `k ≠ 1`. PROVED. -/
theorem kfin_ne_one_companionFact (hc : CompanionFact D) : D.kfin ≠ 1 :=
  ne_one_of_neg hc.1

/-- At the MS6 index binder, `k` is not a square in `ℤ`. PROVED. -/
theorem kfin_not_isSquare_companionFact (hc : CompanionFact D) : ¬ IsSquare D.kfin :=
  not_isSquare_int_of_neg hc.1

/-- At the MS6 index binder, `k` is not a square in `ℚ`. PROVED. -/
theorem kfin_not_isSquare_rat_companionFact (hc : CompanionFact D) :
    ¬ IsSquare (D.kfin : ℚ) :=
  not_isSquare_rat_of_neg hc.1

end MS6

/-- **A fundamental discriminant is not `1`** (by definition). PROVED. -/
theorem ne_one_of_isFundamentalDiscriminant {k : ℤ}
    (hk : ZInQ.Manuscript.RC.Nonvanishing.IsFundamentalDiscriminant k) : k ≠ 1 :=
  hk.1

/-- **At a ring instance, `k ≠ 1` from the discriminant conjunct alone.** PROVED. -/
theorem k_ne_one_ringInstance' {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) : r.k ≠ 1 :=
  ne_one_of_isFundamentalDiscriminant r.rough.2.2.1

end ZInQ.Contrib.OneProof.Ms7Final.SweepB

import ZInQKernel.Contrib.OneProof.GenuineSelmerW.LeavesSeven
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.CanonLevelPrimes

/-!
# Theorem 5.3 over the canonical data, without the companion fact and without `hS2N`

Manuscript `diophantine_zq.tex`, the fixed support and the final companion (tex 2584–2603) and
the post leaves of Theorem 5.3 (tex 2595–5645).

For leaves whose data are the canonical data `canonDataK D₀ kSel` (any choice `kSel`), the
hypothesis `hS2N` of `restrictedConverseGenuine_of_leavesGS` holds: the support
`supportOfK kSel ℓ h` contains `avoidSet ℓ h ⊇ {2} ∪ primes(N)`, and `N ≠ 0` by
`newformLevel_pos` (BCDT from `Prints`, `0 < ℓ` from `Adm ℓ`). The companion input is already
taken from the companion leaf (`PostLeavesGS`). So:

* `hS2N_of_avoidSet_data` (PROVED): `hS2N` for leaves whose supports contain `avoidSet`;
* `restrictedConverseGenuine_of_leavesGS_avoid` (PROVED): Theorem 5.3 for such leaves;
* **`restrictedConverseGenuine_of_leavesGC_canon`** (PROVED): Theorem 5.3 from `Prints` and the
  leaves `L : RCLeavesBr PostGS` with `L.data = canonDataK D₀ kSel`; neither `hcomp` nor `hS2N`
  is an input.

Kind: PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.Wiring.KernelFields

/-- **`hS2N` for leaves whose supports contain the avoidance set** (BCDT from `Prints`, `0 < ℓ`
from `Adm ℓ`). PROVED. -/
theorem hS2N_of_avoidSet_data (P : Prints) {Post : (ℓ : ℕ) → WData ℓ → Prop}
    (L : RCLeavesBr Post) (hsub : ∀ ℓ : ℕ, ∀ h : ℤ, avoidSet ℓ h ⊆ (L.data ℓ h).S) :
    ∀ ℓ : ℕ, Adm ℓ → ∀ h δ : ℤ, ∀ p : ℕ, p.Prime →
      p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ ((L.data ℓ h).withChoices h δ).toRCData.S :=
  fun ℓ hadm h _ => hS2N_of_avoidSet_subset P.bcdt hadm.1 (hsub ℓ h)

/-- **Theorem 5.3 from `Prints` and the leaves without the companion fact, for data whose
supports contain the avoidance set** (PROVED). -/
theorem restrictedConverseGenuine_of_leavesGS_avoid (P : Prints) (L : RCLeavesBr PostGS)
    (hsub : ∀ ℓ : ℕ, ∀ h : ℤ, avoidSet ℓ h ⊆ (L.data ℓ h).S) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGS P L (hS2N_of_avoidSet_data P L hsub)

/-- **Theorem 5.3 over the canonical data, without `hcomp` and `hS2N`** (PROVED): from `Prints`
and the leaves `L : RCLeavesBr PostGS` whose data are `canonDataK D₀ kSel`, for any choice
`kSel` of the final companion. Remaining inputs: `P : Prints`; `D₀`, `kSel`, `hdata`; the global
fields of `L` (`hlPrint`, `shimuraEmbeddings`, `carayolEulerFactors`, `faltingsRigidity`, `pre`);
per final datum `W` in Branch 2 the fields of `PostLeavesGS W hℓ hodd hS2N`: `companion`,
`address`, `serre`, `cmj`, `frobTrace`, `milne`, `iwasawa`, `S`, `full`, `addr`, `cE`,
`clearing`, `base_zero`, `prim_regular`, `calibration`. -/
theorem restrictedConverseGenuine_of_leavesGC_canon (P : Prints) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (kSel : ℕ → ℤ → ℤ) (L : RCLeavesBr PostGS) (hdata : L.data = canonDataK D₀ kSel) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGS_avoid P L fun ℓ h => by
    rw [hdata]
    exact avoidSet_subset_supportOfK kSel ℓ h

end ZInQ.Contrib.OneProof.GenuineSelmerW

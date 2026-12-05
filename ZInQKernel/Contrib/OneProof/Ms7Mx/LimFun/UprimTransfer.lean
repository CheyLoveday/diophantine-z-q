import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Uprim
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Start

/-!
# Transfer: the shared coordinate under the old assumptions

When the start functional is one `Λ`-valued closed cochain (the assumption of the current core's
no-chain datum `CommonCoordinateLimitSTE`, its limit functional `limLL`), the shared coordinate
`uprimAt` over `R = Λ`, `FR = Frac Λ` is the old coordinate `uPrimL` (tex 4153, 4185–4193).
So the re-edition preserves the old coordinate wherever the old assumption holds.

* **`uPrimL_eq_uprimAt`** (PROVED).

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.LimFun

open Matrix Filter
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz fcMap_hlam kmCoord_congr')
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (uPrimL uPrimL_eq_kmCoord limCxL limZL limLL
  σ0L limZL_cycle limLL_closed)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- The old limit functional is closed on the integral model, read as `fcMap` along `Λ → Λ`.
Kind: PROVED. -/
theorem limLL_closed_fcMap (L : CommonCoordinateLimitSTE C D F x U hU) :
    limLL L ᵥ* (fcMap (limCxL L) (algebraMap Lambda Lambda)).d1 = 0 := by
  have h := limLL_closed L
  have e : (fcMap (limCxL L) (algebraMap Lambda Lambda)).d1 = (limCxL L).d1 := by
    ext i j
    rfl
  rw [e]
  exact h

/-- **Transfer under the old assumptions**: the old primitive coordinate is the shared coordinate
of the old (one `Λ`-valued) functional. Kind: PROVED. -/
theorem uPrimL_eq_uprimAt (L : CommonCoordinateLimitSTE C D F x U hU) :
    uPrimL L = uprimAt (limCxL L) (σ0L L) (limZL L) (limZL_cycle L) Lambda (FractionRing Lambda)
      (limLL L) (limLL_closed_fcMap L) := by
  rw [uPrimL_eq_kmCoord]
  unfold uprimAt
  exact kmCoord_congr' rfl rfl rfl _ _ _ _ _

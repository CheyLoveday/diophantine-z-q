import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.StageH3

/-!
# Adapters: the stage statements at `U`-many stages, in the form `RetainedClaimsT` asks

Manuscript `diophantine_zq.tex`: tex 4774–4777 (moving-prime inertia), tex 2761–2777
(conjugate duality), tex 4927–4934 (the claims of the ring instances).

`RetainedClaimsT.h0`, `.h3` (lane `Ms3Eq35`) ask, at a ring instance with data `D`,
`∀ᶠ s in D.U, letI := D.dec s; StageH0SplitT (riCx D.P s)` and the same for
`StageH3KilledT`. Here:

* **`retainedH0_of_scalar`**, **`retainedH0_of_prints`**: the `h0` field from the moving scalar
  at `U`-many stages, or from the two printed facts alone (`NOSInertiaTwoPower`,
  `SqrtInertiaFixed`; the avoidance of `h` by the moving primes is PROVED at `U`-many stages);
* **`retainedH3_of_duality`**, **`retainedH3_of_prints`**: the `h3` field from conjugate duality
  at `U`-many stages and the moving scalar (or the printed facts);
* **`retainedClaimsT_of_prints`**: a `RetainedClaimsT` from the printed facts, duality at
  `U`-many stages and the central fibre facts.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open Filter
open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms3Eq35 (StageH0SplitT StageH3KilledT RetainedClaimsT
  CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms2Retained (RetainedInstanceData RIPrints)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {r : RingInstance W}
  (D : RetainedInstanceData W r)

/-- **The `h0` field from the moving scalar at `U`-many stages** (tex 4774–4777).
Kind: PROVED. -/
theorem retainedH0_of_scalar (hM : ∀ᶠ s in (D.U : Filter ℕ), MovingScalarAt D.P s) :
    ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH0SplitT (riCx D.P s) :=
  hM.mono fun s hs => stageH0SplitT_riCx D.P s hs

/-- **The moving scalar at `U`-many stages from the printed facts** (tex 2724–2737, 4260–4262,
4774–4777). Kind: PROVED. -/
theorem movingScalar_eventually (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed) :
    ∀ᶠ s in (D.U : Filter ℕ), MovingScalarAt D.P s :=
  (movingPrimeOffH_eventually D.P D.U D.hU).mono fun s hs =>
    movingScalarAt_of_prints D.P hN hQ s hs

/-- **The `h0` field from the printed facts alone** (tex 4774–4777). Kind: PROVED. -/
theorem retainedH0_of_prints (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed) :
    ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH0SplitT (riCx D.P s) :=
  retainedH0_of_scalar D (movingScalar_eventually D hN hQ)

/-- **The `h3` field from conjugate duality and the moving scalar at `U`-many stages**
(tex 2761–2777, 4774–4777). Kind: PROVED. -/
theorem retainedH3_of_duality (hD : ∀ᶠ s in (D.U : Filter ℕ), ConjDualityAt D.P s)
    (hM : ∀ᶠ s in (D.U : Filter ℕ), MovingScalarAt D.P s) :
    ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH3KilledT (riCx D.P s) :=
  (hD.and hM).mono fun s hs => stageH3KilledT_riCx D.P s hs.1 hs.2

/-- **The `h3` field from conjugate duality at `U`-many stages and the printed facts**
(tex 2761–2777, 4774–4777). Kind: PROVED. -/
theorem retainedH3_of_prints (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (hD : ∀ᶠ s in (D.U : Filter ℕ), ConjDualityAt D.P s) :
    ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH3KilledT (riCx D.P s) :=
  retainedH3_of_duality D hD (movingScalar_eventually D hN hQ)

/-- **`RetainedClaimsT` from the printed facts, duality at `U`-many stages and the central fibre
facts** (tex 2761–2777, 4774–4777, 4927–4934). Kind: PROVED. -/
theorem retainedClaimsT_of_prints (pr : RIPrints) (hN : NOSInertiaTwoPower ℓ)
    (hQ : SqrtInertiaFixed) (hD : ∀ᶠ s in (D.U : Filter ℕ), ConjDualityAt D.P s)
    (hc : CentralFibreFacts (limitModel (D.stageModel pr) D.U)) : RetainedClaimsT pr D where
  h0 := retainedH0_of_prints D hN hQ
  h3 := retainedH3_of_prints D hN hQ hD
  central := hc

end ZInQ.Contrib.OneProof.Ms7E6

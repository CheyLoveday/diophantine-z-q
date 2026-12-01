import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Solve

/-!
# Route B, assembly: `t` kills `H³` of the stage complex without the conjugate duality row

From the cited rows `MilneGlobalDimensionTwo` (Milne, ADT I.4.10(c)) and `PoitouTateH2Tail`
(Milne, ADT I.4.10(b), `r = 2`), and the moving-prime inertia rows `NOSInertiaTwoPower`,
`SqrtInertiaFixed` (with `MovingPrimeOffH`, proved at `U`-many stages):

* **`stageH3KilledT_riCx_routeB`** (PROVED): `StageH3KilledT (riCx P s)` in the setting of the
  stage complex (no real place, `S₀ s` finite and containing the places over `2`);
* **`retainedH3_of_routeB`**, **`retainedClaimsT_of_routeB`** (PROVED): the `h3` field and the
  claims of a ring instance, as `retainedH3_of_printsH3` / `retainedClaimsT_of_printsH3` but
  without the conjugate duality input `H3DualAt`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open NumberField IsDedekindDomain
open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms3Eq35 (StageH3KilledT RetainedClaimsT CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms2Retained (RetainedInstanceData RIPrints)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h k : ℤ} (P : RIPresentation ℓ h k)

/-- **`t` kills `H³` of the stage complex** (tex 2765–2777, 4774–4777), from the global
dimension row, the Poitou–Tate tail and the moving-prime inertia rows. Kind: PROVED. -/
theorem stageH3KilledT_riCx_routeB
    (hcd : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed) (s : ℕ)
    (hr : MovingPrimeOffH P s) (hK : ∀ w : InfinitePlace P.K, w.IsComplex)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ s)
    (hfin : (P.S₀ s).Finite) : StageH3KilledT (riCx P s) := by
  cases s with
  | zero => exact stageH3KilledT_riCx_zero P
  | succ s' =>
    exact stageH3KilledT_riCx_of_solve P s' (globalH3At_of_milne P hcd s' hK h2 hfin)
      (globalSolveAt_of_pt P hPT hN hQ s' hr hK h2 hfin)

section Retained

variable {W : WData ℓ} {r : RingInstance W} (D : RetainedInstanceData W r)

/-- **The `h3` field by Route B** at `U`-many stages (tex 2761–2777, 4774–4777).
Kind: PROVED. -/
theorem retainedH3_of_routeB
    (hcd : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite) :
    ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH3KilledT (riCx D.P s) :=
  (movingPrimeOffH_eventually D.P D.U D.hU).mono fun s hs =>
    letI := D.dec s
    stageH3KilledT_riCx_routeB D.P hcd hPT hN hQ s hs hK (h2 s) (hfin s)

/-- **`RetainedClaimsT` by Route B** (tex 2761–2777, 4774–4777, 4927–4934): the printed facts,
the global dimension row, the Poitou–Tate tail and the central fibre facts. Kind: PROVED. -/
theorem retainedClaimsT_of_routeB (pr : RIPrints)
    (hcd : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite)
    (hc : CentralFibreFacts (limitModel (D.stageModel pr) D.U)) : RetainedClaimsT pr D where
  h0 := retainedH0_of_prints D hN hQ
  h3 := retainedH3_of_routeB D hcd hPT hN hQ hK h2 hfin
  central := hc

end Retained

end ZInQ.Contrib.OneProof.Ms7Mx.E6

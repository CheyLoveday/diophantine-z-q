import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.Claims
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Assembly

/-!
# The claims of a ring instance by Route B on `RIPrintsM`

Manuscript `diophantine_zq.tex`: Lemma `ex:arith-conjugate-duality` (tex 2761–2777), the
moving-prime step (tex 4774–4777) and the central fibre facts (tex 4927–4934).

`Ms7Mx.E6.retainedClaimsT_of_routeB` reads `pr : RIPrints` only through the central fibre facts
of the inner limit of the retained models (its `h0`, `h3` parts are `pr`-free). Here:

* **`retainedClaimsT_of_routeBM`** (PROVED): `RetainedClaimsTM pr D` for `pr : RIPrintsM`, by the
  same three fields (`Ms7E6.retainedH0_of_prints`, `Ms7Mx.E6.retainedH3_of_routeB`, the central
  fibre facts);
* `retainedClaimsT_of_routeBM_eq` (PROVED): at `riPrintsM_of_riPrints pr` it is the old claims
  (`retainedClaimsTM_of`), by proof irrelevance.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RSV

open NumberField IsDedekindDomain
open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7E6 (NOSInertiaTwoPower SqrtInertiaFixed)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (PoitouTateH2Tail)
open ZInQ.Contrib.OneProof.Ms3Eq35 (CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms2Retained (RetainedInstanceData RIPrints)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {r : RingInstance W}
  (D : RetainedInstanceData W r)

/-- **`RetainedClaimsTM` by Route B** (tex 2761–2777, 4774–4777, 4927–4934): the printed facts,
the global dimension row, the Poitou–Tate tail and the central fibre facts, as
`Ms7Mx.E6.retainedClaimsT_of_routeB`, at `pr : RIPrintsM`. Kind: PROVED. -/
theorem retainedClaimsT_of_routeBM (pr : RIPrintsM)
    (hcd : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite)
    (hc : CentralFibreFacts (limitModel (RetainedInstanceData.stageModelM pr D) D.U)) :
    RetainedClaimsTM pr D where
  h0 := Ms7E6.retainedH0_of_prints D hN hQ
  h3 := Ms7Mx.E6.retainedH3_of_routeB D hcd hPT hN hQ hK h2 hfin
  central := hc

/-- **At `riPrintsM_of_riPrints pr` the claims by Route B are the old ones** (proof
irrelevance). Kind: PROVED. -/
theorem retainedClaimsT_of_routeBM_eq (pr : RIPrints)
    (hcd : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite)
    (hc : CentralFibreFacts (limitModel (D.stageModel pr) D.U)) :
    retainedClaimsT_of_routeBM D (riPrintsM_of_riPrints pr) hcd hPT hN hQ hK h2 hfin hc =
      retainedClaimsTM_of
        (Ms7Mx.E6.retainedClaimsT_of_routeB D pr hcd hPT hN hQ hK h2 hfin hc) :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.RSV

import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Assembly

/-!
# The narrowed base of the reduced (3.5) inputs on Route B

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), Lemma `ex:arith-conjugate-duality`
(tex 2761–2777), the vanishing of `H³` of the stage complexes (tex 4774–4777), Lemma 8.8
(tex 3895–3986), the proof of Proposition `ex:limits-uniform-lower-bound` (tex 4927–4934).

`E6BaseN W pr hN` carries the conjugate duality `dual : H3DualAt` at `U`-many stages and the
inertia row `nos : NOSInertiaTwoPower ℓ`. The derived package reads `dual` only to kill `H³` of
the stage complexes. Route B (`retainedClaimsT_of_routeB`) kills `H³` from the global dimension
row, the Poitou–Tate tail and the inertia rows, without the duality. Here:

* `E6BaseN77 W pr hN` (data): `D`, `sqrt`, `comp`, `facts` as in `E6BaseN`; neither `dual` nor
  `nos` is a field;
* **`E6BaseN77.Q`** (definition): the derived package over the global dimension row `hcd`, the
  Poitou–Tate tail `hPT` and the inertia row `hNOS`, its claims PROVED by Route B;
* **`E6BaseN77.central3`** (PROVED): the comparison `CentralComparisonRep3` over that package;
* **`E6BaseN.to77`** (definition), **`E6BaseN.to77_Q`** (PROVED): every narrowed base of edition
  MS7.5 gives a base here, and the two derived packages agree, whatever the rows.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.OneProof.Ms3Eq35 (RetainedPackageT RetainedInstanceDataT CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms3Interface (CentralComparisonRep3)
open ZInQ.Contrib.OneProof.Ms7E6 (NOSInertiaTwoPower SqrtInertiaFixed CompCore coreR
  centralComparisonRep3_of_core)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The base of the reduced (3.5) inputs on Route B** (tex 2403–2446, 3895–3986, 4385–4451,
4767–4777, 4927–4934). Fields and kinds: `D`, `sqrt`, `comp`, `facts` as in `E6BaseN`. The
conjugate duality and the inertia row of `E6BaseN` are not fields: Route B does not read the
duality, and the inertia row is a parameter of the derived package. Kind: definition (data). -/
structure E6BaseN77 : Type 1 where
  D : ∀ r : RingInstance W, RetainedInstanceDataT W r
  sqrt : SqrtInertiaFixed
  comp : ∀ r : RingInstance W, CompCore (coreR pr ((D r).toData hN))
  facts : ∀ r : RingInstance W, CentralFibreFacts (coreR pr ((D r).toData hN)).limit

namespace E6BaseN77

/-- **The central fibre facts at each instance, in the form the claims ask** (tex 4927–4934).
Kind: PROVED. -/
theorem facts' (B : E6BaseN77 W pr hN) (r : RingInstance W) :
    CentralFibreFacts (limitModel (((B.D r).toData hN).stageModel pr) ((B.D r).toData hN).U) := by
  convert B.facts r using 0

/-- **The derived package on Route B**: the claims at every instance PROVED from the base, the
global dimension row `hcd`, the Poitou–Tate tail `hPT` and the inertia row `hNOS`
(`retainedClaimsT_of_routeB`), with the setting discharged by `ringInstance_k_neg`,
`two_mem_S₀_of_supportText` and `S₀_finite_of_supportText`. Kind: definition. -/
def Q (B : E6BaseN77 W pr hN) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : RetainedPackageT W pr hN where
  D := B.D
  claims r := retainedClaimsT_of_routeB ((B.D r).toData hN) pr hcd hPT hNOS B.sqrt
    (isComplex_of_neg _ (ringInstance_k_neg r))
    (two_mem_S₀_of_supportText _ (B.D r).hS)
    (S₀_finite_of_supportText _ hN (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r)
      (B.D r).hS)
    (B.facts' r)

/-- **The pinned central comparison over the package of Route B** (tex 3895–3986, 5315–5335),
from the comparison on the core. Kind: PROVED. -/
theorem central3 (B : E6BaseN77 W pr hN) (hcd : MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hNOS : NOSInertiaTwoPower ℓ) (r : RingInstance W) :
    CentralComparisonRep3 (B.Q hcd hPT hNOS).toRetained.toPackage r := by
  apply centralComparisonRep3_of_core
  convert B.comp r using 0
  exact Iff.rfl

end E6BaseN77

/-- **Every narrowed base of edition MS7.5 gives a base on Route B** (the fields `dual` and
`nos` dropped). Kind: definition. -/
def E6BaseN.to77 (B : E6BaseN W pr hN) : E6BaseN77 W pr hN where
  D := B.D
  sqrt := B.sqrt
  comp := B.comp
  facts := B.facts

/-- **The derived packages agree**: the package of Route B over the base of an `E6BaseN` is the
package of that `E6BaseN`, for every choice of the rows (the claims are propositions), so every
consumer of `E6BaseN.Q` reads the same data. Kind: PROVED. -/
theorem E6BaseN.to77_Q (B : E6BaseN W pr hN) (hcd : MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hNOS : NOSInertiaTwoPower ℓ) :
    (E6BaseN.to77 B).Q hcd hPT hNOS = B.Q :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.E6

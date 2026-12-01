import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base77
import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.RouteB
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Sqrt

/-!
# The narrowed base of the reduced (3.5) inputs on Route B, over `RIPrintsM`

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), Lemma `ex:arith-conjugate-duality`
(tex 2761–2777), the vanishing of `H³` of the stage complexes (tex 4774–4777), Lemma 8.8
(tex 3895–3986), the proof of Proposition `ex:limits-uniform-lower-bound` (tex 4927–4934).

`E6BaseN77 W pr hN` (Route B: no conjugate duality, the inertia row a parameter of the package)
is stated over the printed inputs `pr : RIPrints`, whose retained models are chosen through
Silverman VII.6.3. The same base over `pr : RSV.RIPrintsM` (no Silverman VII.6.3; the retained
models through Mattuck's count) is the following; the claims are PROVED by Route B on
`RIPrintsM` (`RSV.retainedClaimsT_of_routeBM`), and the square-root inertia row is PROVED
(`G3.sqrtInertiaFixed_proved`), so it is not a field.

* `E6BaseN77M W pr hN` (data), at `pr : RIPrintsM`: `D`, `comp`, `facts` as in `E6BaseN77`,
  over the claim-free core `RSV.coreRM`;
* **`E6BaseN77M.Q`** (definition): the derived package `RSV.RetainedPackageTM` over the global
  dimension row `hcd`, the Poitou–Tate tail `hPT` and the inertia row `hNOS`, its claims PROVED
  by Route B;
* **`E6BaseN77M.central3`** (PROVED): the comparison `CentralComparisonRep3` over that package;
* **`E6BaseN77.toM`** (definition), **`E6BaseN77.toM_Q`** (PROVED): every base over
  `pr : RIPrints` gives a base here at `RSV.riPrintsM_of_riPrints pr` (the cores agree,
  `RSV.coreRM_eq`), and its package is the old package read on `RIPrintsM`
  (`RSV.retainedPackageTM_of`), whatever the rows.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.OneProof.Ms3Eq35 (RetainedInstanceDataT CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms3Interface (CentralComparisonRep3)
open ZInQ.Contrib.OneProof.Ms7E6 (NOSInertiaTwoPower CompCore centralComparisonRep3_of_core)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM riPrintsM_of_riPrints coreRM RetainedPackageTM
  retainedClaimsT_of_routeBM retainedPackageTM_of)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)
open scoped PowerSeries.WithPiTopology

section Base

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The base of the reduced (3.5) inputs on Route B over `RIPrintsM`** (tex 2403–2446,
3895–3986, 4385–4451, 4767–4777, 4927–4934). Fields and kinds: `D`, `comp`, `facts` as in
`E6BaseN77`, over the claim-free core `RSV.coreRM`. The square-root inertia row of `E6BaseN77`
is not a field: it is PROVED (`G3.sqrtInertiaFixed_proved`). Kind: definition (data). -/
structure E6BaseN77M : Type 1 where
  D : ∀ r : RingInstance W, RetainedInstanceDataT W r
  comp : ∀ r : RingInstance W, CompCore (coreRM pr ((D r).toData hN))
  facts : ∀ r : RingInstance W, CentralFibreFacts (coreRM pr ((D r).toData hN)).limit

namespace E6BaseN77M

/-- **The central fibre facts at each instance, in the form the claims ask** (tex 4927–4934).
Kind: PROVED. -/
theorem facts' (B : E6BaseN77M W pr hN) (r : RingInstance W) :
    CentralFibreFacts (limitModel
      (RSV.RetainedInstanceData.stageModelM pr ((B.D r).toData hN)) ((B.D r).toData hN).U) := by
  convert B.facts r using 0

/-- **The derived package on Route B over `RIPrintsM`**: the claims at every instance PROVED from
the base, the global dimension row `hcd`, the Poitou–Tate tail `hPT` and the inertia row `hNOS`
(`RSV.retainedClaimsT_of_routeBM`), with the square-root inertia row PROVED
(`G3.sqrtInertiaFixed_proved`) and the setting discharged by `ringInstance_k_neg`,
`two_mem_S₀_of_supportText` and `S₀_finite_of_supportText`. Kind: definition. -/
def Q (B : E6BaseN77M W pr hN) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : RetainedPackageTM W pr hN where
  D := B.D
  claims r := retainedClaimsT_of_routeBM ((B.D r).toData hN) pr hcd hPT hNOS
    G3.sqrtInertiaFixed_proved
    (isComplex_of_neg _ (ringInstance_k_neg r))
    (two_mem_S₀_of_supportText _ (B.D r).hS)
    (S₀_finite_of_supportText _ hN (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r)
      (B.D r).hS)
    (B.facts' r)

/-- **The pinned central comparison over the package of Route B** (tex 3895–3986, 5315–5335),
from the comparison on the core. Kind: PROVED. -/
theorem central3 (B : E6BaseN77M W pr hN) (hcd : MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hNOS : NOSInertiaTwoPower ℓ) (r : RingInstance W) :
    CentralComparisonRep3 (B.Q hcd hPT hNOS).toRetainedM.toPackage r := by
  apply centralComparisonRep3_of_core
  convert B.comp r using 0
  exact Iff.rfl

end E6BaseN77M

end Base

section Old

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0}

/-- **Every base on Route B over `RIPrints` gives one over `RIPrintsM`**, at
`RSV.riPrintsM_of_riPrints pr` (the cores agree by `RSV.coreRM_eq`; the field `sqrt` is dropped,
the row being PROVED). Kind: definition. -/
def E6BaseN77.toM (B : E6BaseN77 W pr hN) : E6BaseN77M W (riPrintsM_of_riPrints pr) hN where
  D := B.D
  comp := B.comp
  facts := B.facts

/-- **The derived packages agree**: the package over the base read on `RIPrintsM` is the old
package read on `RIPrintsM` (`RSV.retainedPackageTM_of`), for every choice of the rows (the
claims are propositions). Kind: PROVED. -/
theorem E6BaseN77.toM_Q (B : E6BaseN77 W pr hN) (hcd : MilneGlobalDimensionTwo)
    (hPT : PoitouTateH2Tail) (hNOS : NOSInertiaTwoPower ℓ) :
    B.toM.Q hcd hPT hNOS = retainedPackageTM_of (B.Q hcd hPT hNOS) :=
  rfl

end Old

end ZInQ.Contrib.OneProof.Ms7Mx.E6

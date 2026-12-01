import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.Adapters
import ZInQKernel.Contrib.OneProof.Ms7E6.Central.Rep3

/-!
# The (3.5) inputs with the stage statements and the central fibre facts reduced

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4927–4972), Lemma `ex:limits-kernel-detection`
(tex 4767–4777), Lemma `ex:arith-conjugate-duality` (tex 2761–2777), Lemma 8.8 (tex 3895–3986).

`Ms3Interface.Eq35InputsAll` asks a derived retained package `Q : RetainedPackageT W pr hN`, whose
claims at every ring instance are the stage statements `StageH0SplitT`, `StageH3KilledT` at
`U`-many stages and the central fibre facts `CentralFibreFacts`, and, separately, the pinned
central comparison `CentralComparisonRep3` typed over the finished package `Q.toRetained.toPackage`.
Here every claim is derived:

* `E6Base W pr hN` (data): the retained instance data with the text's support at every ring
  instance; the two printed facts behind moving-prime inertia (`NOSInertiaTwoPower`,
  `SqrtInertiaFixed`); conjugate duality at `U`-many stages (`ConjDualityAt`); and Lemma 8.8 with
  the facts about `C_K ⊗ ℚ₂` on the claim-free core of each instance (`CentralComparisonPre`), which
  does not mention the package;
* **`E6Base.Q`** (definition): the derived package, its claims PROVED (`retainedClaimsT_of_prints`,
  `centralFibreFacts_of_pre`);
* **`E6Base.central3`** (PROVED): the comparison `CentralComparisonRep3` over the finished package,
  from the same comparison on the core (`centralComparisonRep3_of_core`);
* `Eq35InputsE6 W pr hN` (data): the base and the remaining fields of `Eq35InputsAll` over the derived
  package; **`Eq35InputsE6.toInputsAll`** (definition): `Eq35InputsAll W pr hN`;
  **`Eq35InputsE6.toLeaf`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.OneProof.Ms3Eq35 (RetainedPackageT RetainedInstanceDataT CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms3Interface (CentralComparisonRep3 Eq35InputsAll OuterPinnedLarge
  Eq35LeafS3)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The base of the reduced (3.5) inputs** (tex 2403–2446, 2720–2777, 3895–3986, 4385–4451,
4767–4777, 4927–4934). Fields and kinds:

* `D` (data; tex 2720–2760, 4385–4451): at every ring instance the retained instance data with the
  text's support;
* `nos` (printed, UNREAD: Néron–Ogg–Shafarevich, Silverman AEC VII.7.1; Carayol 1986 for the
  level): inertia at a prime not dividing `2N` acts trivially on `E[2^n]`;
* `sqrt` (printed, UNREAD: Neukirch ANT I.8, II.10): `√h` is fixed by inertia at a prime not
  dividing `2h`;
* `dual` (manuscript, Lemma `ex:arith-conjugate-duality`, tex 2761–2772; printed form Nekovář,
  Selmer complexes 6.3, UNREAD): conjugate duality of the stage complex at `U`-many stages;
* `central` (manuscript, Lemma 8.8 with (4.5), tex 3895–3986, 4927–4934): the pinned central
  comparison on the claim-free core of the retained data, with `H⁰ = 0`, `dim H¹ ≤ 1`, the
  Kummer class of the point nonzero and the multiplier nonzero.

Kind: definition (data). -/
structure E6Base : Type 1 where
  D : ∀ r : RingInstance W, RetainedInstanceDataT W r
  nos : NOSInertiaTwoPower ℓ
  sqrt : SqrtInertiaFixed
  dual : ∀ r : RingInstance W,
    ∀ᶠ s in (((D r).toData hN).U : Filter ℕ), ConjDualityAt ((D r).toData hN).P s
  central : ∀ r : RingInstance W, CentralComparisonPre (coreR pr ((D r).toData hN))

namespace E6Base

/-- **The central fibre facts at each instance** (tex 4927–4934). Kind: PROVED. -/
theorem facts (B : E6Base W pr hN) (r : RingInstance W) :
    CentralFibreFacts (limitModel (((B.D r).toData hN).stageModel pr) ((B.D r).toData hN).U) := by
  convert centralFibreFacts_of_pre (B.central r) using 0

/-- **The derived package**: the claims at every instance PROVED from the base
(`retainedClaimsT_of_prints`, `facts`). Kind: definition. -/
def Q (B : E6Base W pr hN) : RetainedPackageT W pr hN where
  D := B.D
  claims r := retainedClaimsT_of_prints ((B.D r).toData hN) pr B.nos B.sqrt (B.dual r) (B.facts r)

/-- **The pinned central comparison over the finished package** (tex 3895–3986, 5315–5335), from
the comparison on the core. Kind: PROVED. -/
theorem central3 (B : E6Base W pr hN) (r : RingInstance W) :
    CentralComparisonRep3 B.Q.toRetained.toPackage r := by
  apply centralComparisonRep3_of_core
  convert (B.central r).comp using 0
  exact Iff.rfl

end E6Base

variable (W pr hN) in
/-- **The reduced (3.5) inputs**: the base and the fields of `Eq35InputsAll` other than the package
and the central comparison, over the derived package (`cE`, `vL`, `G₀`, `hvL`, `hmov`, `hin`:
the calibration inputs; `IR`: the regularity inputs; `houtL`: the outer input).
Kind: definition (data). -/
structure Eq35InputsE6 : Type 1 where
  base : E6Base W pr hN
  cE : ℕ
  vL : ℤ
  G₀ : ℤ
  hvL : 0 ≤ vL
  hmov : ZInQ.Contrib.OneProof.Ms3Eq35.RIMovingInputsT base.Q cE
  hin : ∀ r : RingInstance W,
    Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL G₀ r.h r.k
      (base.Q.toRetained.toPackage.uprim r))
  IR : ∀ (r : RingInstance W) (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime],
    P.height = 1 → P ≠ Ideal.span {2} →
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.RegPrimeInputs base.Q.toRetained r P)
  houtL : ∀ A, OuterPinnedLarge base.Q.toRetained.toPackage A

/-- **`Eq35InputsAll` from the reduced inputs.** Kind: definition. -/
def Eq35InputsE6.toInputsAll (I : Eq35InputsE6 W pr hN) : Eq35InputsAll W pr hN where
  Q := I.base.Q
  central3 := I.base.central3
  cE := I.cE
  vL := I.vL
  G₀ := I.G₀
  hvL := I.hvL
  hmov := I.hmov
  hin := I.hin
  IR := I.IR
  houtL := I.houtL

/-- **The stagewise (3.5) leaf from the reduced inputs** (tex 2441–2446). Kind: PROVED. -/
theorem Eq35InputsE6.toLeaf (I : Eq35InputsE6 W pr hN) : Eq35LeafS3 ℓ W :=
  I.toInputsAll.toLeaf

end ZInQ.Contrib.OneProof.Ms7E6

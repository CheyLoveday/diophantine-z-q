import ZInQKernel.Contrib.OneProof.Ms7E6.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.H3Dual
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.CentralClass
import ZInQKernel.Contrib.OneProof.Ms7Final.Sweep.A.NoZeroInstance

/-!
# The base of the reduced (3.5) inputs on the narrowed duality and central inputs

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), Lemma `ex:arith-conjugate-duality`
(tex 2761–2777), Lemma 8.8 (tex 3895–3986), the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4927–4934).

`Ms7E6.E6Base W pr hN` carries `dual : ConjDualityAt` and `central : CentralComparisonPre`.
Here the same base with the two inputs narrowed to what the derived package reads:

* `E6BaseN W pr hN` (data): `D`, `nos`, `sqrt` as in `E6Base`; `dual : H3DualAt` at `U`-many
  stages (`H3Dual.lean`); `comp : CompCore` (the comparison of Lemma 8.8 on the claim-free core)
  and `facts : CentralFibreFacts` of the inner-limit model of the core (`CentralClass.lean`);
* **`E6Base.toN`** (definition): every old base gives a narrowed one;
* **`ringInstance_k_neg`**, **`two_mem_S₀_of_supportText`**, **`S₀_finite_of_supportText`**
  (PROVED): the setting of `H3DualAt` at every consumed instance: `k < 0` (so the field has no
  real place, `isComplex_of_neg`), and the support `S₀ s` of the text (`RISupportText`) contains
  the places over `2` and is finite (`h ≠ 0` at every ring instance, the moving primes are prime);
* **`E6BaseN.Q`** (definition): the derived package, its claims PROVED
  (`retainedClaimsT_of_printsH3`, with the setting discharged by the three lemmas above);
* **`E6BaseN.central3`** (PROVED): the comparison `CentralComparisonRep3` over the finished
  package;
* **`E6BaseN.central`** (PROVED): the old `central` field, `CentralComparisonPre`, at every
  instance (`centralComparisonPre_of_comp`);
* **`E6BaseN.toBase`** (definition): a narrowed base together with the old duality input gives
  an old base; **`E6Base.toN_toBase`**, **`E6Base.toN_Q`** (PROVED): the round trip is the
  identity and the derived packages agree, so the consumers of `E6Base.Q` read the same package.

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
open ZInQ.Contrib.OneProof.Ms7E6 (E6Base NOSInertiaTwoPower SqrtInertiaFixed ConjDualityAt
  CompCore coreR centralComparisonRep3_of_core)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open scoped PowerSeries.WithPiTopology

/-- **Every ring instance has `k < 0`** (the rough companion is negative). Kind: PROVED. -/
theorem ringInstance_k_neg {ℓ : ℕ} {W : WData ℓ} (r : RingInstance W) : r.k < 0 :=
  r.rough.1

/-- **The support of the text contains the places over `2`.** Kind: PROVED. -/
theorem two_mem_S₀_of_supportText {ℓ : ℕ} {h k : ℤ} (P : RIPresentation ℓ h k)
    (hS : ZInQ.Contrib.OneProof.Ms3Eq35.RISupportText P) (s : ℕ)
    (v : HeightOneSpectrum (𝓞 P.K)) (hv : (2 : 𝓞 P.K) ∈ v.asIdeal) : v ∈ P.S₀ s := by
  rw [hS s]
  refine Or.inl (Or.inl ?_)
  show ((2 * newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) : ℕ) : 𝓞 P.K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact Ideal.mul_mem_right _ _ hv

/-- **The support of the text is finite** when the level and `h` are nonzero (the moving primes
are prime). Kind: PROVED. -/
theorem S₀_finite_of_supportText {ℓ : ℕ} {h k : ℤ} (P : RIPresentation ℓ h k)
    (hN : newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0) (hh : h ≠ 0)
    (hS : ZInQ.Contrib.OneProof.Ms3Eq35.RISupportText P) (s : ℕ) : (P.S₀ s).Finite := by
  rw [hS s]
  exact ((ZInQ.Contrib.OneProof.Ms3Eq35.placesTwoN_finite P.K hN).union
    (ZInQ.Contrib.OneProof.Ms3Eq35.placesOf_finite P.K hh)).union
    (ZInQ.Contrib.OneProof.Ms3Eq35.placesOf_finite P.K
      (Int.natCast_ne_zero.2 (P.Ψ.r_prime s).ne_zero))

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The base of the reduced (3.5) inputs, narrowed** (tex 2403–2446, 2720–2777, 3895–3986,
4385–4451, 4767–4777, 4927–4934). Fields and kinds:

* `D`, `nos`, `sqrt`: as in `Ms7E6.E6Base`;
* `dual` (manuscript, Lemma `ex:arith-conjugate-duality`, tex 2761–2772, cohomological form in
  degrees `3` and `0`; printed form: duality of Selmer complexes, Nekovář, Selmer complexes, §6.3):
  `H3DualAt` at `U`-many stages;
* `comp` (manuscript, Lemma 8.8, tex 3895–3986): the pinned central comparison on the claim-free
  core of the retained data;
* `facts` (manuscript, tex 4927–4934 with 3952–3974): the three central fibre facts of the
  inner-limit model of that core: `d0(0)` injective, central dimension one, and the central class
  nonzero (`cls_ne_zero_iff`).

Kind: definition (data). -/
structure E6BaseN : Type 1 where
  D : ∀ r : RingInstance W, RetainedInstanceDataT W r
  nos : NOSInertiaTwoPower ℓ
  sqrt : SqrtInertiaFixed
  dual : ∀ r : RingInstance W,
    ∀ᶠ s in (((D r).toData hN).U : Filter ℕ), H3DualAt ((D r).toData hN).P s
  comp : ∀ r : RingInstance W, CompCore (coreR pr ((D r).toData hN))
  facts : ∀ r : RingInstance W, CentralFibreFacts (coreR pr ((D r).toData hN)).limit

/-- **Every old base gives a narrowed one** (`h3DualAt_of_conjDualityAt`,
`centralComparisonPre_iff`). Kind: definition. -/
def E6Base.toN (B : E6Base W pr hN) : E6BaseN W pr hN where
  D := B.D
  nos := B.nos
  sqrt := B.sqrt
  dual r := (B.dual r).mono fun s hs => h3DualAt_of_conjDualityAt _ s hs
  comp r := ((centralComparisonPre_iff _).1 (B.central r)).1
  facts r := ((centralComparisonPre_iff _).1 (B.central r)).2

namespace E6BaseN

/-- **The central fibre facts at each instance, in the form the claims ask** (tex 4927–4934).
Kind: PROVED. -/
theorem facts' (B : E6BaseN W pr hN) (r : RingInstance W) :
    CentralFibreFacts (limitModel (((B.D r).toData hN).stageModel pr) ((B.D r).toData hN).U) := by
  convert B.facts r using 0

/-- **The derived package**: the claims at every instance PROVED from the narrowed base
(`retainedClaimsT_of_printsH3`). Kind: definition. -/
def Q (B : E6BaseN W pr hN) : RetainedPackageT W pr hN where
  D := B.D
  claims r := retainedClaimsT_of_printsH3 ((B.D r).toData hN) pr B.nos B.sqrt
    (isComplex_of_neg _ (ringInstance_k_neg r))
    (two_mem_S₀_of_supportText _ (B.D r).hS)
    (S₀_finite_of_supportText _ hN (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r)
      (B.D r).hS)
    (B.dual r) (B.facts' r)

/-- **The pinned central comparison over the finished package** (tex 3895–3986, 5315–5335),
from the comparison on the core. Kind: PROVED. -/
theorem central3 (B : E6BaseN W pr hN) (r : RingInstance W) :
    CentralComparisonRep3 B.Q.toRetained.toPackage r := by
  apply centralComparisonRep3_of_core
  convert B.comp r using 0
  exact Iff.rfl

/-- **The old `central` field at every instance** (`centralComparisonPre_of_comp`).
Kind: PROVED. -/
theorem central (B : E6BaseN W pr hN) (r : RingInstance W) :
    Ms7E6.CentralComparisonPre (coreR pr ((B.D r).toData hN)) :=
  centralComparisonPre_of_comp (B.comp r) (B.facts r)

/-- **A narrowed base with the old duality input gives an old base.** Kind: definition. -/
def toBase (B : E6BaseN W pr hN)
    (hD : ∀ r : RingInstance W,
      ∀ᶠ s in (((B.D r).toData hN).U : Filter ℕ), ConjDualityAt ((B.D r).toData hN).P s) :
    E6Base W pr hN where
  D := B.D
  nos := B.nos
  sqrt := B.sqrt
  dual := hD
  central := B.central

end E6BaseN

/-- **The round trip through the narrowed base is the identity.** Kind: PROVED. -/
theorem E6Base.toN_toBase (B : E6Base W pr hN) :
    (E6Base.toN B).toBase B.dual = B :=
  rfl

/-- **The derived packages agree**: the narrowed base of an old base derives the same package,
so every consumer of `E6Base.Q` reads the same data. Kind: PROVED. -/
theorem E6Base.toN_Q (B : E6Base W pr hN) :
    (E6Base.toN B).Q = B.Q :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.E6

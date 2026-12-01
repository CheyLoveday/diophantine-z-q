import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Milne
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.Coordinate

/-!
# The ring-instance calibration inputs on the genuine invariants, with the fields they are read
through

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 3987–4141), with Milne, *Arithmetic Duality Theorems*, proof of I.7.3, (7.3.1).

`Ms7E5.RingInstance.CalRIInputsGM` asks Milne's identity at EVERY pair of free generators, and
its consumer `CalRIInputsGM.toG` reads it at the structure's own pair `(gA, gB)` only; the fields
`hgA`, `hgB` (that `gA`, `gB` are free generators) are read only to instantiate it. Its central
pieces carry the Kummer side `KummerSideRI`, read through `B`, `KP`, `hadj` only. Here:

* `CalRIInputsGMN` (definition, data): the fields of `CalRIInputsGM` without `hgA`, `hgB`, with
  Milne's identity (7.3.1) at some pair of points `(gA, gB)`, e.g. free generators (`milne`), and
  the central pieces `CoordinateModelsKN`;
* **`CalRIInputsGMN.toG`** (PROVED): the tree-shaped `CalRIInputsG`, by the construction of
  `CalRIInputsGM.toG`;
* `CalRIInputsGM.toN` (definition) and **`CalRIInputsGM.toN_toG`** (PROVED): the old inputs give
  the new ones (Milne's identity instantiated at the old free generators `(gA, gB)`), and the
  tree-shaped inputs built from them are those of `CalRIInputsGM.toG`.

The field `milne` is (7.3.1) at some pair of points, e.g. free generators: it is implied by
`CalRIInputsGM.milne` at the old structure's free generators. At points that are not free
generators the identity is not the printed (7.3.1) (the regulators change by index squares); it is
satisfiable because an inhabitant chooses the pair, and `hRegA` excludes torsion choices.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalN

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Contrib.OneProof.Ms7E5.RingInstance
open ZInQ.Manuscript.RC.Height (heightB)
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The ring-instance calibration inputs on the genuine invariants, with the fields they are
read through** (tex 3987–4141): as `CalRIInputsGM`, with Milne's identity (7.3.1) at some pair of
points `(gA, gB)`, e.g. free generators, and the central pieces with the Kummer side
`KummerSideRIN`. Kind: definition (data). -/
structure CalRIInputsGMN (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (hℓ : 0 < ℓ) (vL : ℤ) (h k : ℤ)
    (hh : h ≠ 0) (u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda) : Type 1 where
  /-- `|Ш(𝒜)[2^∞]|` -/
  shaA : ℕ
  /-- the Selmer sequence of the genuine Kummer complex with `|Ш| = shaA` (tex 4011–4014) -/
  hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer (riKummerData hℓ h k hh) shaA
  /-- finiteness of `Ш(𝒜)[2^∞]` (tex 4003–4006) -/
  shaA_ne : shaA ≠ 0
  /-- a point of `𝒜(ℚ) = E^{(h)}(K)` (e.g. a free generator) -/
  gA : APtsQ ℓ h k
  /-- a point of `ℬ(ℚ)` (e.g. a free generator) -/
  gB : BPtsQ ℓ h k
  /-- the isogeny indices `I`, `J` (tex 4082–4087) -/
  alpha : ℤ
  beta : ℤ
  hIJ : alpha * beta = 2
  /-- the height adjunction on the regulators `Reg_𝒜 = ĥ(gA)`, `Reg_ℬ = ĥ_ℬ(gB)`:
  `I Reg_ℬ = J Reg_𝒜` (tex 4022–4025, 4088–4090) -/
  hadj : (alpha : ℝ) * heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB =
    (beta : ℝ) * gA.canonicalHeight
  /-- the regulator of `𝒜` is nonzero -/
  hRegA : gA.canonicalHeight ≠ 0
  /-- the component number of the ramified twist at `p ∣ k` is `|E[2]| = 4` (tex 4000–4001,
  4131–4140) -/
  hcB : ∀ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p = 2 ^ 2
  /-- the pullback coefficients and the real kernel/cokernel orders (tex 4093–4104) -/
  aPull : ℤ
  bPull : ℤ
  gam : ℕ
  kap : ℕ
  hab : aPull * bPull = 4
  hgam : 1 ≤ gam ∧ gam ≤ 4
  hkap : 1 ≤ kap ∧ kap ≤ 4
  /-- **Milne's identity** (proof of I.7.3, (7.3.1)) at the pair of points `(gA, gB)` (e.g. free
  generators; at points that are not free generators this is not the printed identity), with the
  genuine orders, the canonical component numbers at the primes of `k` and the periods normalized
  to `(1, |a| γ / κ)` -/
  milne : ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA (shaBOf ℓ h k) (tAOf hℓ h k hh)
    (tAOf hℓ h k hh) (tB ℓ h k) (tB ℓ h k) (∏ p ∈ k.natAbs.primeFactors, (fun _ => 1) p)
    (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) gA.canonicalHeight
    (heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB) 1
    ((ZInQ.Manuscript.MsEq35.rhoOf aPull gam kap : ℚ) : ℝ)
  /-- the three central pieces of (4.6), the Kummer side with the fields it is read through -/
  models : CoordinateModelsKN W vL h k u
    (numbersOf hℓ h k hh shaA (genuineValues ℓ h k gA gB alpha beta aPull bPull gam kap))

/-- **The tree-shaped inputs from the new ones**, by the construction of `CalRIInputsGM.toG`:
`ComponentCount` PROVED from the canonical component numbers, Milne's identity the field
`milne`. Kind: PROVED (definition). -/
def CalRIInputsGMN.toG {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ}
    {hh : h ≠ 0} {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (I : CalRIInputsGMN W hℓ vL h k hh u) : CalRIInputsG W hℓ vL h k hh u where
  shaA := I.shaA
  hSel := I.hSel
  shaA_ne := I.shaA_ne
  V := genuineValues ℓ h k I.gA I.gB I.alpha I.beta I.aPull I.bPull I.gam I.kap
  comp :=
    { hTS := subset_rfl
      hcpos := fun _ _ => Nat.one_pos
      hcancel := fun _ hp hp' => absurd hp hp'
      hA1 := fun _ _ => rfl
      hB := I.hcB }
  idx := ⟨I.hIJ, I.hadj, I.hRegA⟩
  per := ⟨I.hab, I.hgam, I.hkap⟩
  milne := I.milne
  coord := coordinateNet_of_models I.models.toModels

/-- **The old inputs give the new ones**: every field copied, Milne's identity instantiated at
the pair `(gA, gB)` of free generators, the central pieces through `CoordinateModelsK.toN`.
Kind: definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7E5.RingInstance.CalRIInputsGM.toN
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} (I : CalRIInputsGM W hℓ vL h k hh u) :
    CalRIInputsGMN W hℓ vL h k hh u where
  shaA := I.shaA
  hSel := I.hSel
  shaA_ne := I.shaA_ne
  gA := I.gA
  gB := I.gB
  alpha := I.alpha
  beta := I.beta
  hIJ := I.hIJ
  hadj := I.hadj
  hRegA := I.hRegA
  hcB := I.hcB
  aPull := I.aPull
  bPull := I.bPull
  gam := I.gam
  kap := I.kap
  hab := I.hab
  hgam := I.hgam
  hkap := I.hkap
  milne := I.milne I.gA I.gB I.hgA I.hgB
  models := I.models.toN

/-- **Fit**: the tree-shaped inputs built from the old inputs through the new ones are those of
`CalRIInputsGM.toG`. Kind: PROVED. -/
theorem _root_.ZInQ.Contrib.OneProof.Ms7E5.RingInstance.CalRIInputsGM.toN_toG
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} (I : CalRIInputsGM W hℓ vL h k hh u) :
    I.toN.toG = I.toG :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.CalN

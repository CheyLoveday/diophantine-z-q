import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Coordinate

/-!
# Lane E5: Milne's isogeny identity at a ring instance, on the genuine invariants

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 4022–4040, 4082–4141), with Milne, *Arithmetic Duality Theorems*, proof of I.7.3, (7.3.1).

`Central.MilneIsogenyInvariance` is a scalar equation (eight naturals, four reals); stated for all
scalars it is false. On the MS6 path it is never stated universally: it is a field of the
per-address inputs `Ms6AddressInputs.hmilne`, at the genuine scalars (`|Ш(𝒜)|` tied to the Selmer
sequence, the genuine `|Ш(ℬ)|`, `|𝒜(ℚ)_tors|`, `|ℬ(ℚ)_tors|`, the canonical component numbers at
the primes of `k`, the canonical heights of free generators of `E^{(h)}(K)` and of `ℬ(ℚ)`) with
only the pullback coefficient and the real kernel/cokernel orders (`a`, `γ`, `κ`, bounded) as
values. In the ring-instance inputs `Ms3Eq35.CalRIInputs` (and E5's `CalRIInputsG`), however, the
regulators, component numbers and the set of primes carrying them are FREE values, which makes
the identity a weak pin there (never universal, never vacuous, but nearly content-free).

Here the ring-instance identity is restated as on the MS6 path:

* `CalRIInputsGM` (data): `|Ш(𝒜)[2^∞]|` with its Selmer sequence; free generators `g_𝒜` of
  `E^{(h)}(K)` and `g_ℬ` of `ℬ(ℚ)`; the regulators DEFINED as their canonical heights
  (`Reg_𝒜 = ĥ(g_𝒜)`, `Reg_ℬ = ĥ_ℬ(g_ℬ)`); the indices `I`, `J` with `IJ = 2` and the height
  adjunction `I · Reg_ℬ = J · Reg_𝒜` on these genuine regulators (tex 4082–4090); the component
  numbers DEFINED as `1` (Weil restriction, connected fibre) and `cBcanonical` (`|Ẽ₀(𝔽_p)[2]|`,
  the Edixhoven component group of the ramified twist, tex 4114–4137) at the primes of `k`, with
  `cBcanonical = 4` there (full rational two-torsion, tex 4000–4001, 4140); `a`, `b`, `γ`, `κ` with
  their bounds (values: the tree has no Néron differentials or real period lattices); and Milne's
  identity at EVERY pair of free generators (as `Ms6AddressInputs.hmilne`);
* `CalRIInputsGM.toG` (PROVED): the tree-shaped `CalRIInputsG` with those values, its
  `ComponentCount` PROVED;
* `hin_of_genuineGM` (PROVED): the field `hin` of the (3.5) inputs (`G₀ = 8`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.RingInstance

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Manuscript.RC.Height (IsFreeGenerator heightB)
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- `E^{(h)}(K)` in the model `qtwist E_ℓ h` base-changed to `K = ℚ(√k)` (the model of
`Ms6AddressInputs.hmilne`). Kind: definition. -/
abbrev APtsQ (ℓ : ℕ) (h k : ℤ) : Type :=
  ((ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ)).baseChange
    (QuadraticField k)).toAffine.Point

/-- `ℬ(ℚ) = E^{(h)}(ℚ) × E^{(hk)}(ℚ)` in the model of `Height.heightB` (base change to `ℚ`). Kind:
definition. -/
abbrev BPtsQ (ℓ : ℕ) (h k : ℤ) : Type :=
  ((ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ)).baseChange
      ℚ).toAffine.Point ×
    ((ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)
      ((h : ℚ) * (k : ℚ))).baseChange ℚ).toAffine.Point

/-- The isogeny values with the regulators the canonical heights of the generators and the
canonical component numbers at the primes of `k`. Kind: definition. -/
def genuineValues (ℓ : ℕ) (h k : ℤ) (gA : APtsQ ℓ h k) (gB : BPtsQ ℓ h k) (alpha beta : ℤ)
    (aPull bPull : ℤ) (gam kap : ℕ) : IsogenyValues where
  Scomp := k.natAbs.primeFactors
  cA := fun _ => 1
  cB := fun p => cBcanonical ℓ (h : ℚ) p
  alpha := alpha
  beta := beta
  RegA := gA.canonicalHeight
  RegB := heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB
  aPull := aPull
  bPull := bPull
  gam := gam
  kap := kap

/-- **The ring-instance calibration inputs on the genuine invariants** (tex 3987–4141). Kind:
definition (data). -/
structure CalRIInputsGM (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (hℓ : 0 < ℓ) (vL : ℤ) (h k : ℤ)
    (hh : h ≠ 0) (u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda) : Type 1 where
  /-- `|Ш(𝒜)[2^∞]|` -/
  shaA : ℕ
  /-- the Selmer sequence of the genuine Kummer complex with `|Ш| = shaA` (tex 4011–4014) -/
  hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer (riKummerData hℓ h k hh) shaA
  /-- finiteness of `Ш(𝒜)[2^∞]` (tex 4003–4006) -/
  shaA_ne : shaA ≠ 0
  /-- a free generator of `𝒜(ℚ) = E^{(h)}(K)` (rank one, tex 4020–4021) -/
  gA : APtsQ ℓ h k
  hgA : IsFreeGenerator gA
  /-- a free generator of `ℬ(ℚ)` -/
  gB : BPtsQ ℓ h k
  hgB : IsFreeGenerator gB
  /-- the isogeny indices `I`, `J` (tex 4082–4087) -/
  alpha : ℤ
  beta : ℤ
  hIJ : alpha * beta = 2
  /-- the height adjunction on the genuine regulators: `I Reg_ℬ = J Reg_𝒜` (tex 4022–4025,
  4088–4090) -/
  hadj : (alpha : ℝ) * heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB =
    (beta : ℝ) * gA.canonicalHeight
  /-- the regulator of `𝒜` is nonzero (Néron–Tate nondegeneracy on a free generator) -/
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
  /-- **Milne's identity** (proof of I.7.3, (7.3.1)) at every pair of free generators, with the
  genuine orders, the canonical component numbers at the primes of `k` (the others cancel,
  `CalibrationLeaf.milneIsogenyInvariance_canonical_iff`) and the periods normalized to
  `(1, |a| γ / κ)` (`MsEq35.milne_scale`) -/
  milne : ∀ (gA' : APtsQ ℓ h k) (gB' : BPtsQ ℓ h k), IsFreeGenerator gA' → IsFreeGenerator gB' →
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA (shaBOf ℓ h k) (tAOf hℓ h k hh)
      (tAOf hℓ h k hh) (tB ℓ h k) (tB ℓ h k) (∏ p ∈ k.natAbs.primeFactors, (fun _ => 1) p)
      (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) gA'.canonicalHeight
      (heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB') 1
      ((ZInQ.Manuscript.MsEq35.rhoOf aPull gam kap : ℚ) : ℝ)
  /-- the three central pieces of (4.6), the Kummer side from the genuine Kummer complex -/
  models : CoordinateModelsK W hℓ vL h k hh u
    (numbersOf hℓ h k hh shaA (genuineValues ℓ h k gA gB alpha beta aPull bPull gam kap))

/-- **The tree-shaped inputs from the genuine ones**: `ComponentCount` PROVED from the canonical
component numbers. Kind: PROVED (definition). -/
def CalRIInputsGM.toG {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ}
    {hh : h ≠ 0} {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (I : CalRIInputsGM W hℓ vL h k hh u) : CalRIInputsG W hℓ vL h k hh u where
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
  milne := I.milne I.gA I.gB I.hgA I.hgB
  coord := coordinateNet_of_models I.models.toModels

/-- **The field `hin` of the (3.5) inputs from the inputs on the genuine invariants**
(`G₀ = 8`); at `h = 0` the tree's inputs. Kind: PROVED. -/
theorem hin_of_genuineGM {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} (hℓ : 0 < ℓ) {vL : ℤ}
    (hM : Torsion.MazurTorsionPrint)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (uOf : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W →
      FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (hin : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, ∀ hne : r.h ≠ 0,
      Nonempty (CalRIInputsGM W hℓ vL r.h r.k hne (uOf r)))
    (hin0 : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, r.h = 0 →
      Nonempty (CalRIInputs W vL 8 r.h r.k (uOf r))) :
    ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W,
      Nonempty (CalRIInputs W vL 8 r.h r.k (uOf r)) :=
  hin_of_inputsG hℓ hM hMW uOf (fun r hne => ⟨(hin r hne).some.toG⟩) hin0

end ZInQ.Contrib.OneProof.Ms7E5.RingInstance

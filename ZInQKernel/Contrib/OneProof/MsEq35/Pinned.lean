import ZInQKernel.Contrib.OneProof.MsEq35.Package
import ZInQKernel.Contrib.OneProof.Eq35Leaf.CalibrationRI
import ZInQKernel.Contrib.OneProof.Eq35Leaf.ILPBridge

/-!
# The pinned (3.5) leaf from the ring-instance package

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446, p. 34) at the ring instances of
Proposition `ex:sec7-genus-lower` (tex 2418–2446), through Proposition
`ex:limits-uniform-lower-bound` (tex 4909–5202) and the calibration (4.6) (tex 3987–4141).

The pinned form `Eq35InputsPinned W` asks for a ring-instance datum `D : RingInstanceDatum W` and,
at the datum's coordinates, the regularity, (4.6), and for every `A` an outer family of retained
switched models whose starting models are the datum's. Here the datum is **the package's**
(`RingInstancePackage.toDatum`): its models are the minimal completed models built from the
genuine stage complexes, and its `u_prim` is the package's coordinate (`toDatum_uprim`).

`PackageInputs pkg` lists what the package does not supply, each at the package's own objects:

* `hgen` (the genuineness clause of the pinned form; see `Gap.lean`): the minimal completed models
  are homotopy equivalent to Selmer complexes of genuine Galois data over `𝒪`;
* `C₀`, `hreg`, `h46` (manuscript: Prop. `ex:limits-uniform-lower-bound`, regularity paragraph,
  tex 4976–5200; (4.6), tex 3987–4141): regularity and (4.6) at `u_prim = pkg.uprim r`;
* `hout` (manuscript: tex 4936–4964, the outer switching argument with (5.1)): for every `A` a
  retained outer family with sizes at most the cap of (5.1), genuine two-term models, whose
  starting model at each companion pair **is the package's model**, and the switch input.

PROVED:
* `eq35InputsPinned_of_package`: `PackageInputs pkg ⟹ Eq35InputsPinned W`;
* `eq35Target_of_package`: hence (3.5) (`Eq35Target W`);
* `PackageInputsCal`, `eq35InputsPinned_of_packageCal`: the same with (4.6) supplied by
  ring-instance calibration models at the package's coordinates (`CalibrationModelRI`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsEq35

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance RingInstanceDatum Eq35InputsPinned
  Eq35InputsPinnedWith CalibrationModelRI eq46_of_calibrationModelRI eq35Target_of_inputsPinned)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData IsGenuineTwoTermModel)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The (4.6) conjunct at a coordinate** (tex 3987–4047), as in `Eq35InputsPinnedWith`.
Kind: definition. -/
def Eq46At (W : WData ℓ) (C₀ : ℤ) (r : RingInstance W) (u : FractionRing Lambda) : Prop :=
  ∀ uh : LambdaHalf, lambdaHalfToFrac uh = u →
    ∃ (t : ℕ → ℕ) (err : ℤ), (∀ p, t p ≤ 2) ∧ |err| ≤ C₀ ∧
      ZInQ.Manuscript.RC.v2 (centralSpecialization uh) =
        ((2 * W.jrc r.h r.k - 4 * (ZInQ.Manuscript.RC.omega r.h : ℤ) - sFun ℓ r.h - sFun ℓ (r.h * r.k) -
          ∑ p ∈ r.k.natAbs.primeFactors, (t p : ℤ) + err : ℤ) : WithTop ℤ)

/-- **The outer conjunct at `A` with the starting models pinned to the package** (tex 4936–4964).
Kind: definition. -/
def OuterPinned (pkg : RingInstancePackage W) (A : ℕ) : Prop :=
  ∃ (Pl : Type) (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
    (∀ l, T.nOf l ≤ eq51Cap ℓ A l.length) ∧
    (∀ i l, IsGenuineTwoTermModel (T.model i l).M) ∧
    (∀ i : CompanionPair W A,
      (⟨T.nOf [], T.model i []⟩ : Σ n, RetainedInstanceModel OO (FractionRing OO) n) =
        ⟨pkg.n i.toRingInstance, pkg.X i.toRingInstance⟩) ∧
    ∀ inst : ℕ → CompanionPair W A,
      RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst

/-- **The inputs of the pinned (3.5) leaf not supplied by the package**, at the package's objects
(fields, tex and kinds as in the module docstring). Kind: definition. -/
structure PackageInputs (pkg : RingInstancePackage W) : Prop where
  hgen : ∀ r, IsGenuineTwoTermModel (pkg.X r).M
  C₀ : ∃ C₀ : ℤ, ∀ r, Eq46At W C₀ r (pkg.uprim r)
  hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterPinned pkg A

/-- **The pinned (3.5) leaf from the package** (tex 4909–5202 at the ring instances of
tex 2418–2446): the datum is the package's. Kind: PROVED (from the inputs). -/
theorem eq35InputsPinned_of_package (pkg : RingInstancePackage W) (hin : PackageInputs pkg) :
    Eq35InputsPinned W := by
  obtain ⟨hgen, ⟨C₀, h46⟩, hreg, hout⟩ := hin
  refine ⟨pkg.toDatum hgen, C₀, fun r => ?_, fun r => ?_, fun A => hout A⟩
  · rw [pkg.toDatum_uprim hgen r]
    exact hreg r
  · rw [pkg.toDatum_uprim hgen r]
    exact h46 r

/-- **(3.5) from the package** (through `eq35Target_of_inputsPinned`). Kind: PROVED (from the
inputs). -/
theorem eq35Target_of_package (pkg : RingInstancePackage W) (hin : PackageInputs pkg) :
    Eq35Target W :=
  eq35Target_of_inputsPinned (eq35InputsPinned_of_package pkg hin)

/-- **The inputs with (4.6) supplied by ring-instance calibration models** at the package's
coordinates (tex 3987–4141). Kind: definition. -/
structure PackageInputsCal (pkg : RingInstancePackage W) : Prop where
  hgen : ∀ r, IsGenuineTwoTermModel (pkg.X r).M
  cal : ∃ vL G₀ : ℤ, 0 ≤ vL ∧
    ∀ r : RingInstance W, Nonempty (CalibrationModelRI W vL G₀ r.h r.k (pkg.uprim r))
  hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterPinned pkg A

/-- **Calibration models give (4.6) at the package's coordinates** (`eq46_of_calibrationModelRI`,
`C₀ = 2 v₂L + 2 G₀ + 5`). Kind: PROVED. -/
theorem PackageInputsCal.toInputs {pkg : RingInstancePackage W} (hin : PackageInputsCal pkg) :
    PackageInputs pkg where
  hgen := hin.hgen
  C₀ := by
    obtain ⟨vL, G₀, hvL, hcal⟩ := hin.cal
    exact ⟨2 * vL + 2 * G₀ + 5, fun r => eq46_of_calibrationModelRI hvL (hcal r).some⟩
  hreg := hin.hreg
  hout := hin.hout

/-- **The pinned (3.5) leaf from the package and calibration models.** Kind: PROVED (from the
inputs). -/
theorem eq35InputsPinned_of_packageCal (pkg : RingInstancePackage W)
    (hin : PackageInputsCal pkg) : Eq35InputsPinned W :=
  eq35InputsPinned_of_package pkg hin.toInputs

end ZInQ.Manuscript.MsEq35

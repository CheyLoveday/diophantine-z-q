import ZInQKernel.Contrib.OneProof.Ms2Final.W8AppE

/-!
# The Lemma 9.1 inputs of the clearing from the package: `k < 0`, the support pin, `U`

Manuscript `diophantine_zq.tex`: the imaginary final field `K = ℚ(√k)` (tex 2720), the pinned
supports of the stages (tex 2729–2741, 4470–4472), Lemma 9.1 at the family level
(tex 4391–4451, 4444–4448) and the budget of Lemma 9.7 (tex 5394–5430).

The structure `W2RSourceInputs pkg hF N` (the field `inp` of the clearing data) asks for a staged
presentation `P`, finiteness and injectivity of its chain, `k < 0`, a pinned support `S₁`, the
nonprincipal ultrafilter, the budget `hbud`, and a genuine cycle and closed functional. Here:

* **`ms3_hk0`** (PROVED): `k < 0` from the companion leaf off the odd-empty-unit branch
  (`CompanionLeaf W`, tex 2720: "Let `K = ℚ(√k)` be imaginary").
* **`ms3_hpin`** (PROVED): the presentation of the package's address package is pinned to the
  package's finite set `S₁` (`AddressPackage.pinned` with the family's exact moving supports).
* **`ms3_hU`**, **`ms3_hpl`**, **`ms3_finite`** (PROVED): read off the package.
* `Ms3Gap_budgetAt` (definition, a statement, NOT proved): the budget `hbud` at the
  package's presentation. The manuscript does not assert it: it adds unit disks to the family
  model (tex 5394–5410) instead of carving the new summands out of a minimal model.
* `Ms3SourceData pkg hF` (definition, data): the remaining data of `W2RSourceInputs` at the
  package's presentation (the address `x`, the square roots `√q*`, a cycle and a closed
  functional of the family stage complexes).
* **`Ms3SourceData.toInputs`** (definition): `W2RSourceInputs pkg hF N` with `P`, `S₁`, `hpl`,
  `fin`, `dec`, `hU` from the package, `hpin` PROVED, `hk0` an argument (`ms3_hk0` in the final
  context) and `hbud` the isolated budget.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces Places)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)
open ZInQ.Contrib.OneProof.Ms2Final

/-- **`k < 0`** (tex 2720): off the odd-empty-unit branch the companion leaf makes the final
companion negative. Kind: PROVED. -/
theorem ms3_hk0 {ℓ : ℕ} {W : WData ℓ} (c : CompanionLeaf W) (hodd : ¬ W.OddEmptyUnit) :
    W.toRCData.kfin < 0 :=
  (c hodd).1

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

section Package

variable (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
  (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)

/-- **The support pin** (tex 2729–2741, 4470–4472): the package's presentation at `x` has its
stage supports in the package's finite set `S₁` together with the places above the moving prime.
Kind: PROVED (`AddressPackage.pinned`, the family's exact moving supports `hex`). -/
theorem ms3_hpin :
    StagedSupportPinned (pkg.toGenuineSelmerPackage.at_ hF x).P
      (pkg.toGenuineSelmerPackage.at_ hF x).S₁ :=
  (pkg.toGenuineSelmerPackage.at_ hF x).pinned (pkg.fam Co Ce F hF).hex

/-- **The family's ultrafilter is nonprincipal** (tex 4401–4406). Kind: PROVED (package). -/
theorem ms3_hU : ((pkg.fam Co Ce F hF).U : Filter ℕ) ≤ cofinite :=
  (pkg.fam Co Ce F hF).hU

/-- **The chain places are distinct** (tex 4142–4146). Kind: PROVED (package). -/
theorem ms3_hpl : Function.Injective (pkg.toGenuineSelmerPackage.at_ hF x).P.pl :=
  (pkg.toGenuineSelmerPackage.at_ hF x).hpl

/-- **The chain indices are finite** (tex 4142–4146). Kind: PROVED (package). -/
theorem ms3_finite : Finite (pkg.toGenuineSelmerPackage.at_ hF x).P.ι :=
  (pkg.toGenuineSelmerPackage.at_ hF x).finite_ι

/-- **The budget of the full-condition shape at the package's presentation, NOT proved**
(the field `hbud` of `W2RSourceInputs`): `h⁰ + 1 + |N| ≤ h¹` for the residual ranks of the
address complexes at the support `∅`, on a `U`-large set of stages. With `N` the new places of
the clearing (two above each graph prime) the left side grows with the number of graph primes,
while the residual ranks of the old-support complexes are bounded independently of the active
primes (Lemma 9.2, tex 4453–4470). The manuscript does not assert this inequality: its family
model is enlarged by unit disks (tex 5394–5410). Kind: definition (a statement). -/
def Ms3Gap_budgetAt (N : Type) [Fintype N] : Prop :=
  ∀ᶠ s in ((pkg.fam Co Ce F hF).U : Filter ℕ),
    resRk (fun s => stagedCx (pkg.toGenuineSelmerPackage.at_ hF x).P s ∅) s 0 + 1 +
        Fintype.card N ≤
      resRk (fun s => stagedCx (pkg.toGenuineSelmerPackage.at_ hF x).P s ∅) s 1

end Package

/-- **The remaining data of the Lemma 9.1 inputs at the package's presentation**
(tex 3430–3440, 4391–4451): an address `x`, square roots `√q*` in `K_{S₀(i)}` with the common
local squareclasses above `2N`, a cycle of the family stage complexes in degree one and a
closed functional in degree two. Kind: definition (data). -/
structure Ms3SourceData (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  x : Addr F.b
  sq : ∀ i, F.Q → CoefModules.KS pkg.C.K ((pkg.toGenuineSelmerPackage.at_ hF x).P.S₀ i)
  hsq : ∀ i (q : F.Q), sq i q ^ 2 =
    algebraMap pkg.C.K (CoefModules.KS pkg.C.K ((pkg.toGenuineSelmerPackage.at_ hF x).P.S₀ i))
      ((qstar (q : ℕ) : ℤ) : pkg.C.K)
  hsq0 : ∀ i (q : F.Q), sq i q ≠ 0
  hfix : ∀ i, SquaresFixedAbove2N (pkg.toGenuineSelmerPackage.at_ hF x).P i (sq i)
  z : ∀ i, ((famCxU (pkg.toGenuineSelmerPackage.at_ hF x).P i (sq i) (hsq i) (hsq0 i) (hfix i)
    ∅).X 1 : Type)
  hz : ∀ i, (famCxU (pkg.toGenuineSelmerPackage.at_ hF x).P i (sq i) (hsq i) (hsq0 i) (hfix i)
    ∅).d 1 2 (by norm_num) (z i) = 0
  lam : ∀ i, (famCxU (pkg.toGenuineSelmerPackage.at_ hF x).P i (sq i) (hsq i) (hsq0 i) (hfix i)
    ∅).X 2 →ₗ[FamRing i F.b] FamRing i F.b
  hlam : ∀ i, lam i ∘ₗ (famCxU (pkg.toGenuineSelmerPackage.at_ hF x).P i (sq i) (hsq i)
    (hsq0 i) (hfix i) ∅).d 1 2 rfl = 0

namespace Ms3SourceData

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F}

/-- **The Lemma 9.1 inputs from the package** (tex 2720–2741, 4391–4451): the presentation, the
pinned set, the chain facts and the ultrafilter of the package, the support pin PROVED
(`ms3_hpin`), `k < 0` and the budget as arguments. Kind: definition. -/
def toInputs (A : Ms3SourceData pkg hF) (N : Type) [Fintype N] [DecidableEq N]
    (hk0 : W.toRCData.kfin < 0) (hbud : Ms3Gap_budgetAt pkg hF A.x N) :
    W2RSourceInputs pkg hF N :=
  haveI := ms3_finite pkg hF A.x
  { x := A.x
    P := (pkg.toGenuineSelmerPackage.at_ hF A.x).P
    sq := A.sq
    hsq := A.hsq
    hsq0 := A.hsq0
    hfix := A.hfix
    hpl := ms3_hpl pkg hF A.x
    hk0 := hk0
    S₁ := (pkg.toGenuineSelmerPackage.at_ hF A.x).S₁
    hpin := ms3_hpin pkg hF A.x
    hU := ms3_hU pkg hF
    hbud := hbud
    z := A.z
    hz := A.hz
    lam := A.lam
    hlam := A.hlam }

/-- The adapter's presentation is the package's. Kind: PROVED. -/
theorem toInputs_P (A : Ms3SourceData pkg hF) (N : Type) [Fintype N] [DecidableEq N]
    (hk0 : W.toRCData.kfin < 0) (hbud : Ms3Gap_budgetAt pkg hF A.x N) :
    (A.toInputs N hk0 hbud).P = (pkg.toGenuineSelmerPackage.at_ hF A.x).P :=
  rfl

end Ms3SourceData

end ZInQ.Contrib.OneProof.Ms3Clearing

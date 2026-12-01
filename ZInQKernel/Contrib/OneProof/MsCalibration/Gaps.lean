import ZInQKernel.Contrib.OneProof.MsCalibration.MovingPrime
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin

/-!
# The isolated gaps of the moving-prime field, as Lean statements

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-moving-character` (tex 3500–3702) as used by
Proposition `ex:arith-central-calibration` (tex 4066–4075).

The manuscript's moving character is built together with its primes: every `r_i` satisfies
`r_i ≡ 1 (mod 2^{B'})` and `v₂(2 ± a_{r_i}) ≤ c_E` with one constant `c_E` (tex 3507–3512,
3670–3693). The package's moving character `GenuineFamilyMovingCharacter` records the character
and its local properties, but not these two properties of its primes. The calibration model pins
its moving prime to `Ψ.r i`, so they are needed as properties of the package:

* `PackageMovingTraceBound pkg cE`: at every final family and every index, `v₂(2 ± a_{r_i}) ≤ c_E`
  (tex 3509, 3689). Not derivable from the package's fields (no field of the moving character
  mentions `a_{r_i}`). GAP, to be supplied by the construction of the moving character
  (tex 3597–3693: Serre's open image, (4.4c), the trace-escape lemma (4.4d), finite Chebotarev).
* `PackagePresentations pkg`: at every final family and index, the ring-class presentation of the
  moving inputs at `r_i` has a datum (`Nonempty ((Ψ.I i).Pl (Ψ.r i))`), which gives
  `2^{2i} ∣ r_i − 1` (`two_pow_dvd_r_sub_one`). The package's `frob_kummer` produces such a datum
  only under `2^{2i} ∣ r_i − 1` itself, so this is not derivable from the package's fields
  either (alternatively: the tame-inertia argument that a `2`-primary character onto `ℤ/2^n` on
  inertia at a place of norm `r` forces `2^n ∣ r − 1`, which the tree does not have). GAP.
* **`exists_moving_index`** (PROVED): from the two statements, at every address of every final
  family the index `i = c_E + 1` carries all the moving-prime fields of the calibration model.

Kind: definitions (the gap statements) and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsCalibration

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.RC53Assist.Calibration (MovingPrimeData)
open ZInQ.Manuscript.RC.Wiring (WData)
open ZInQ.Contrib.OneProof.GenuineSelmerW

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **GAP — the trace bound of the package's moving primes** (tex 3507–3512, 3686–3693): one
constant `c_E` with `v₂(2 ± a_{r_i}) ≤ c_E` at every moving prime of every final family.
Kind: definition (the statement). -/
def PackageMovingTraceBound (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∀ (Co Ce : ℤ) (F : Family) (hF : W.toRCData.FinalFamilyAt Co Ce F) (i : ℕ),
    MovingTraceBound ℓ ((pkg.fam Co Ce F hF).Ψ.r i) cE

/-- **GAP — a ring-class presentation datum at every moving prime** (tex 3566–3586).
Kind: definition (the statement). -/
def PackagePresentations (pkg : GenuineSelmerPackageK W) : Prop :=
  ∀ (Co Ce : ℤ) (F : Family) (hF : W.toRCData.FinalFamilyAt Co Ce F) (i : ℕ),
    Nonempty (((pkg.fam Co Ce F hF).Ψ.I i).Pl ((pkg.fam Co Ce F hF).Ψ.r i))

/-- **`2^{2i} ∣ r_i − 1` at every moving prime from the presentation data** (tex 3585–3586).
PROVED. -/
theorem two_pow_dvd_of_presentations {pkg : GenuineSelmerPackageK W}
    (hP : PackagePresentations pkg) {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (i : ℕ) : 2 ^ (2 * i) ∣ (pkg.fam Co Ce F hF).Ψ.r i - 1 :=
  two_pow_dvd_r_sub_one _ i (hP Co Ce F hF i).some

/-- **The moving index exists at every address** (tex 4066–4075): from the two package
statements, the index `i = c_E + 1` carries the moving-prime fields at `r = Ψ.r i`. PROVED. -/
theorem exists_moving_index {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (hT : PackageMovingTraceBound pkg cE) (hP : PackagePresentations pkg)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    ∃ i : ℕ, cE + 1 ≤ 2 * i ∧
      Nonempty (((pkg.fam Co Ce F hF).Ψ.I i).Pl ((pkg.fam Co Ce F hF).Ψ.r i)) ∧
      MovingTraceBound ℓ ((pkg.fam Co Ce F hF).Ψ.r i) cE ∧
      MovingPrimeData ℓ (F.h x) ((pkg.fam Co Ce F hF).Ψ.r i)
        (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r i))
        (chiSign ((pkg.fam Co Ce F hF).Ψ.r i) ((pkg.fam Co Ce F hF).Ψ.r_prime i) (F.h x)) ∧
      ¬ (2 : ℤ) ^ (cE + 1) ∣ aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r i) -
        2 * chiSign ((pkg.fam Co Ce F hF).Ψ.r i) ((pkg.fam Co Ce F hF).Ψ.r_prime i) (F.h x) ∧
      cE + 1 ≤ padicValNat 2 ((pkg.fam Co Ce F hF).Ψ.r i - 1) := by
  refine ⟨cE + 1, by omega, hP Co Ce F hF _, hT Co Ce F hF _, ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1)
    (by omega) (hP Co Ce F hF _).some (hT Co Ce F hF _)
  exact ⟨h1, h3, h4⟩

end ZInQ.Contrib.OneProof.MsCalibration

import ZInQKernel.Contrib.OneProof.OddDensity.Printed
import ZInQKernel.Contrib.OneProof.AddressLeaf.Reduction

/-!
# `post.address` with the odd density models from the stage models

For the coordinated label data `(CoordInputs.ofStaged hℓ hS hcomp hU J hJB).labelData` of an odd
staged instance `J` (whose stage primes are the moving theta primes of the labels), the odd
density models are discharged by `oddDensityModels_of_stageModels` at the theta side `J.T` of the
same instance: the stage of the models is `J.T.S θ` and the coefficients are the data's `a_θ`.
The advancing precision is PROVED from `StageSupport` and the instance's stage fields
(`preDataSpec_of_stagesFrom`).

* `oddDensityModels_coord` (PROVED): `OddDensityModels` for the coordinated label data from the
  App F lower bound, the attained minimum on the intrinsic odd filter and stage models at `J.T`.
* `postAddress_of_stageModels` (PROVED): `post.address`, `¬ W.OddEmptyUnit → AddressDensityLeaf
  W`, from the inputs of `postAddress_of_models` with `hodd` replaced by these inputs.

For a theta side built from the actual stages (the stage `T.S θ` the visibility of the actual
family by definition, and `a_θ` set after staging), the instance `J` is that theta side's odd
staged instance and `W` its data; nothing here depends on how `J.T` was built.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.OddDensity

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AppE ZInQ.Manuscript.RC.Even PrintsAnalytic
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.AddressLeaf Filter

/-- The odd inputs at the coordinated label data `D` and the theta side `T`: the App F lower
bound and the attained minimum on the intrinsic odd filter, and stage models eventually on the
ultrafilter for every cutoff. -/
def OddInputs {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) {O : Type} [CommRing O]
    (T : Visibility.ThetaSide W.toRCData O) : Prop :=
  ∃ C : ℚ,
    (∀ j (n : ℤ), D.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min (W.Mθ j : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ (W.aθ j n))) ∧
    IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet W.stages W.Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ (W.aθ j n)) D.oddAdmissible) W.δo ∧
    ∀ Wc : ℕ, ∀ᶠ θ in (W.stages : Filter ℕ), Nonempty (StageModel W D T Wc θ)

/-- **The odd density models at the coordinated label data** (PROVED). -/
theorem oddDensityModels_coord {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ) (hS : StageSupport W)
    (hcomp : CompanionLeaf W) (hU : ¬ W.OddEmptyUnit) (J : OddStagedInstance W)
    (hJB : W.S ⊆ J.B)
    (h : OddInputs W (CoordInputs.ofStaged hℓ hS hcomp hU J hJB).labelData J.T) :
    OddDensityModels W (CoordInputs.ofStaged hℓ hS hcomp hU J hJB).labelData := by
  obtain ⟨C, hF5, hmin, hdata⟩ := h
  exact oddDensityModels_of_stageModels _ J.T (preDataSpec_of_stagesFrom hS J.hstages).2 C hF5
    hmin hdata

/-- **`post.address` with the odd density models from the stage models** (PROVED). -/
theorem postAddress_of_stageModels (hWN : WaldspurgerNonvanishing)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ}
    (hℓ : 0 < ℓ) (hS : StageSupport W) (hcomp : CompanionLeaf W) (J : OddStagedInstance W)
    (hJB : W.S ⊆ J.B) (hN : LstarNormalized W.toRCData)
    (hodd : ∀ hU : ¬ W.OddEmptyUnit,
      OddInputs W (CoordInputs.ofStaged hℓ hS hcomp hU J hJB).labelData J.T)
    (heven : ∀ hU : ¬ W.OddEmptyUnit, EvenInputs (CoordInputs.ofStaged hℓ hS hcomp hU J hJB)) :
    ¬ W.OddEmptyUnit → AddressDensityLeaf W :=
  postAddress_of_models hWN hW hR hB hH hLS hℓ hS hcomp J hJB hN
    (fun hU => oddDensityModels_coord hℓ hS hcomp hU J hJB (hodd hU)) heven

end ZInQ.Manuscript.RC.OddDensity

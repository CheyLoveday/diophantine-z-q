import ZInQKernel.Contrib.OneProof.AddressLeaf.Filters
import ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaLevel

/-!
# The address leaf: reduction of `post.address` to the models and the seed

`addressDensityLeaf_of_genuineEven` asks for `AddressDensityLeafGenuineEven W`. With the
coordinated label data (`CoordInputs.labelData`), the genuine source on exactly `T`
(`exists_exactSource`) and the two filters (`CoordInputs.oddFilter`, `CoordInputs.preparedFilter`),
every field except the two density models and the seed is PROVED. So:

* `addressDensityLeafGenuineEven_of_coord`: `AddressDensityLeafGenuineEven W` from the prints,
  `LevelSupport`, `LstarNormalized`, `CompanionLeaf` (Branch 2), the inputs `I`, the odd density
  models for `I.labelData`, and, for every genuine transported source on `T` normalized like `W`,
  the even density models and the `K`-split seed of its reading `RevGen T G.r`.
* `addressDensityLeaf_of_coord`: the same conclusion as `AddressDensityLeaf W`.
* `postAddress_of_models`: the form of `post.address`, `¬ W.OddEmptyUnit → AddressDensityLeaf W`,
  from `StageSupport W`, `CompanionLeaf W`, an odd staged instance `J` with `W.S ⊆ J.B`, the
  prints, `LevelSupport`, `LstarNormalized` and the three model/seed inputs (all explicit).
* `postAddress_of_models_newform`: the same with `LevelSupport` from `ModularNewform`
  (`levelSupport_of_modularNewform`) and `LstarNormalized` from the staged instance.

The even models and the seed are required for every genuine source on `T` (the reading of the
transported source of the text), not for a chosen surrogate reading; the source itself exists by
`exists_exactSource`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AddressLeaf

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AppE ZInQ.Manuscript.RC.Even PrintsAnalytic
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenReading

/-- The even inputs at the inputs `I`: for every genuine transported source on `T` normalized
like `W`, the even density models and the `K`-split seed of its reading. -/
def EvenInputs {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W) : Prop :=
  ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0) (G : GenuineEvenSource C hk I.T),
    C.Lstar = W.Lstar →
      EvenDensityModels W I.labelData (RevGen I.T G.r) ∧ KSplitSeed W I.labelData (RevGen I.T G.r)

/-- **`AddressDensityLeafGenuineEven` from the models and the seed** (PROVED). -/
theorem addressDensityLeafGenuineEven_of_coord (hWN : WaldspurgerNonvanishing)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ}
    (I : CoordInputs W) (hN : LstarNormalized W.toRCData) (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (hodd : OddDensityModels W I.labelData)
    (heven : EvenInputs I) : AddressDensityLeafGenuineEven W := by
  obtain ⟨C, hk, hC, ⟨G⟩⟩ := exists_exactSource hWN hW hR hB hH hLS I hN hcomp hbranch
  obtain ⟨he, hs⟩ := heven C hk G hC
  exact ⟨I.labelData, I.Sunit, I.T, C, hk, G, I.m₁_primes, I.Sunit_avoid, I.Sunit_sub_T,
    I.k_sub_T, I.m₂_primeFactors.le, hC, hodd, I.oddFilter, I.preparedFilter, he, hs⟩

/-- **`AddressDensityLeaf` from the models and the seed** (PROVED). -/
theorem addressDensityLeaf_of_coord (hWN : WaldspurgerNonvanishing)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ}
    (I : CoordInputs W) (hN : LstarNormalized W.toRCData) (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (hodd : OddDensityModels W I.labelData)
    (heven : EvenInputs I) : AddressDensityLeaf W :=
  addressDensityLeaf_of_genuineEven hcomp hbranch
    (addressDensityLeafGenuineEven_of_coord hWN hW hR hB hH hLS I hN hcomp hbranch hodd heven)

/-- **`post.address` from the prints, `LevelSupport`, `LstarNormalized`, the odd and even density
models and the `K`-split seed** (PROVED), with the label data built from `StageSupport`,
`CompanionLeaf` and an odd staged instance `J` whose prime exclusion contains `W.S`. -/
theorem postAddress_of_models (hWN : WaldspurgerNonvanishing)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ}
    (hℓ : 0 < ℓ) (hS : StageSupport W) (hcomp : CompanionLeaf W) (J : OddStagedInstance W)
    (hJB : W.S ⊆ J.B) (hN : LstarNormalized W.toRCData)
    (hodd : ∀ hU : ¬ W.OddEmptyUnit,
      OddDensityModels W (CoordInputs.ofStaged hℓ hS hcomp hU J hJB).labelData)
    (heven : ∀ hU : ¬ W.OddEmptyUnit, EvenInputs (CoordInputs.ofStaged hℓ hS hcomp hU J hJB)) :
    ¬ W.OddEmptyUnit → AddressDensityLeaf W := fun hU =>
  addressDensityLeaf_of_coord hWN hW hR hB hH hLS _ hN hcomp hU (hodd hU) (heven hU)

/-- **`post.address`, with `LevelSupport` from `ModularNewform` and `LstarNormalized` from the
odd staged instance** (PROVED). -/
theorem postAddress_of_models_newform (hWN : WaldspurgerNonvanishing)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) (hM : ModularNewform) {ℓ : ℕ} {W : WData ℓ}
    (hℓ : 0 < ℓ) (hS : StageSupport W) (hcomp : CompanionLeaf W) (J : OddStagedInstance W)
    (hJB : W.S ⊆ J.B)
    (hodd : ∀ hU : ¬ W.OddEmptyUnit,
      OddDensityModels W (CoordInputs.ofStaged hℓ hS hcomp hU J hJB).labelData)
    (heven : ∀ hU : ¬ W.OddEmptyUnit, EvenInputs (CoordInputs.ofStaged hℓ hS hcomp hU J hJB)) :
    ¬ W.OddEmptyUnit → AddressDensityLeaf W :=
  postAddress_of_models hWN hW hR hB hH (GlueSweep.Ana.levelSupport_of_modularNewform hM) hℓ hS
    hcomp J hJB (lstarNormalized_of_instance J.toOddInstance.toGenusOddInstance) hodd heven

end ZInQ.Manuscript.RC.AddressLeaf

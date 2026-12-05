import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Uprim
import ZInQKernel.Contrib.OneProof.MsProp96.Main

/-!
# Regularity of the shared coordinate at a height-one prime

Manuscript (`diophantine_zq.tex`), Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity" (tex 4976–4993), and tex 4928–4934 (at `(t)`: over `Λ_{(t)}` cancel the
degree-zero and degree-three disks; the central dimension count bounds the kernel), for the
coordinate `uprimAt` of an integral model with a closed functional over `Λ_𝔭`.

The construction of `Ms6Final.EmptyChain.startStageL`, on `uprimAt`'s data: the model localized
at `𝔭`, the cycle mapped to `Λ_𝔭`, and the representative `λ_𝔭` over `Λ_𝔭` itself (tex 3715–3718,
the representatives are separate per localization).

* `instAlgebraAtPrimeFrac`, `instIsScalarTowerAtPrimeFrac` (scoped): `Λ → Λ_𝔭 → Frac Λ`;
* **`uprimAt_eq_start`** (PROVED): at `R = Λ_𝔭`, `uprimAt` is the coordinate of the generic fibre
  of the localized model;
* `uprimAt_contraction`, `uprimAt_cancel` (PROVED), **`startStageAt`** (definition),
  **`startStageAt_u`** (PROVED): the start stage at `𝔭` and its coordinate;
* **`uprimAt_regularAt`** (PROVED): if the start stage has fibre dimension one at `𝔭` (the input
  read at `(t)` from the central dimension count, tex 4928–4934), `uprimAt` is regular at `𝔭`.

Kinds: definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.LimFun

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord Contraction)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt toFracAt_injective)
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz fcMap_hlam CancelData nonempty_cancelData
  kmCoord_congr' nonempty_contraction_of_kmCoord_ne_zero injective_d0_of_map
  injective_d0_of_contraction injective_d2T_of_map injective_d2T_of_contraction stageOf
  stageOf_u regularAt_of_stage RegularAt)
open ZInQ.Manuscript.RC.Wiring (resAt fourCx_eq_of)

variable (P : Ideal Lambda) [P.IsPrime]

/-- `Λ_𝔭 → Frac Λ` as an algebra structure (scoped). -/
scoped instance instAlgebraAtPrimeFrac :
    Algebra (Localization.AtPrime P) (FractionRing Lambda) :=
  (toFracAt P).toAlgebra

/-- The tower `Λ → Λ_𝔭 → Frac Λ` (scoped). -/
scoped instance instIsScalarTowerAtPrimeFrac :
    IsScalarTower Lambda (Localization.AtPrime P) (FractionRing Lambda) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (AlgHom.commutes (Localization.mapToFractionRing (FractionRing Lambda) P.primeCompl
      (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P)) x).symm

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  (X : FourCx Lambda ι0 ι1 ι2 ι3) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)
  (z : ι1 → Lambda) (hz : X.d1 *ᵥ z = 0) (lamP : ι2 → Localization.AtPrime P)
  (hlamP : lamP ᵥ* (fcMap X (algebraMap Lambda (Localization.AtPrime P))).d1 = 0)

/-- **At `R = Λ_𝔭` the coordinate is that of the generic fibre of the localized model**
(tex 4979). Kind: PROVED. -/
theorem uprimAt_eq_start :
    uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP =
      kmCoord (fcMap (fcMap X (algebraMap Lambda (Localization.AtPrime P))) (toFracAt P))
        (toFracAt P ∘ (algebraMap Lambda (Localization.AtPrime P) ∘ z)) (toFracAt P ∘ lamP)
        (fcMap_hz _ _ (fcMap_hz _ _ hz)) (fcMap_hlam _ _ hlamP) σ := by
  unfold uprimAt
  apply kmCoord_congr'
  · apply fourCx_eq_of <;>
      · ext i j
        exact IsScalarTower.algebraMap_apply Lambda (Localization.AtPrime P)
          (FractionRing Lambda) _
  · ext i
    exact IsScalarTower.algebraMap_apply Lambda (Localization.AtPrime P) (FractionRing Lambda) _
  · rfl

/-- **A nonzero coordinate makes the generic augmented fibre contractible**. Kind: PROVED. -/
theorem uprimAt_contraction
    (hne : uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP ≠ 0) :
    Nonempty (Contraction ((fcMap (fcMap X (algebraMap Lambda (Localization.AtPrime P)))
      (toFracAt P)).aug (toFracAt P ∘ (algebraMap Lambda (Localization.AtPrime P) ∘ z))
      (toFracAt P ∘ lamP) (fcMap_hz _ _ (fcMap_hz _ _ hz)) (fcMap_hlam _ _ hlamP)).toBased) := by
  apply nonempty_contraction_of_kmCoord_ne_zero _ _ _ _ _ σ
  rw [← uprimAt_eq_start]
  exact hne

/-- **The degree-zero and degree-three disks cancel over `Λ_𝔭`** (tex 4983–4986). Kind: PROVED. -/
theorem uprimAt_cancel (hP : P.height = 1) (m : ℕ)
    (h1 : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2 : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hne : uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP ≠ 0) :
    Nonempty (CancelData (fcMap X (algebraMap Lambda (Localization.AtPrime P))) (m + 1)) := by
  have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
  obtain ⟨h⟩ := uprimAt_contraction P X σ z hz lamP hlamP hne
  exact nonempty_cancelData _
    (injective_d0_of_map _ _ (toFracAt_injective P) (injective_d0_of_contraction _ _ _ _ _ h))
    (injective_d2T_of_map _ _ (toFracAt_injective P) (injective_d2T_of_contraction _ _ _ _ _ h))
    _ h1 h2

/-- **The start stage of the coordinate at a height-one prime** (tex 4976–4993): over `Λ_𝔭`, the
square two-term model obtained from the localized model by cancelling the degree-zero and
degree-three disks, with the cycle and the representative `λ_𝔭`. Kind: definition. -/
def startStageAt (hP : P.height = 1) (m : ℕ)
    (h1 : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2 : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hne : uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP ≠ 0) :
    TwoTermStage (toFracAt P) :=
  stageOf (toFracAt P) (toFracAt_injective P)
    (uprimAt_cancel P X σ z hz lamP hlamP hP m h1 h2 hne).some
    (algebraMap Lambda (Localization.AtPrime P) ∘ z) lamP (fcMap_hz _ _ hz) hlamP σ
    (uprimAt_contraction P X σ z hz lamP hlamP hne)

/-- **The coordinate of the start stage is `uprimAt`**. Kind: PROVED. -/
theorem startStageAt_u (hP : P.height = 1) (m : ℕ)
    (h1 : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2 : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hne : uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP ≠ 0) :
    (startStageAt P X σ z hz lamP hlamP hP m h1 h2 hne).u =
      uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP :=
  (stageOf_u _ _ _ _ _ _ _ σ _).trans (uprimAt_eq_start P X σ z hz lamP hlamP).symm

/-- **Regularity at `𝔭`** (tex 4976–4993; at `(t)`, tex 4928–4934): if the start stage has fibre
dimension one at `𝔭` whenever the coordinate is nonzero, the coordinate is regular at `𝔭`.
Kind: PROVED. -/
theorem uprimAt_regularAt (hP : P.height = 1) (m : ℕ)
    (h1 : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2 : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hfib : ∀ hne : uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP ≠ 0,
      TwoTermStage.fiberDim (resAt P) (startStageAt P X σ z hz lamP hlamP hP m h1 h2 hne) = 1) :
    RegularAt P (uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP) := by
  by_cases hne : uprimAt X σ z hz (Localization.AtPrime P) (FractionRing Lambda) lamP hlamP = 0
  · exact ⟨0, by rw [hne, map_zero]⟩
  · exact regularAt_of_stage P hP _ (hfib hne) (startStageAt_u P X σ z hz lamP hlamP hP m h1 h2 hne)

end ZInQ.Contrib.OneProof.Ms7Mx.LimFun

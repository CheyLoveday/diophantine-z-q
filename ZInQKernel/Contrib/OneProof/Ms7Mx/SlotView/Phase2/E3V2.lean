import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.SlotV2
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V

/-!
# The coordinate source at a chain view

Manuscript `diophantine_zq.tex`, Lemma 8.10 (tex 4142–4224), Lemma 9.7 and Proposition 9.8
(tex 5208–5645; the comparison tex 4183–4194, 5509–5516, 5605–5617).

As `Ms7E3.HomotopySourceBasisIdentification` and its readers, with the actual end of the chain
read from the chain view: the model of the full support `U_x` of the class-level chain over
`Frac Λ`, augmented by its end class and its derived end functional (`endBasedC`). No Λ-valued
functional is read.

* `ChainView.unitE`, `unitE_spec`, `normalizedEnd` (definitions, PROVED): the unit of the pin
  `htildeE` and the unit-normalized end value;
* `endBasedC`, `endOrientationC` (definitions), **`endBasedC_torsion`** (PROVED): the augmented
  end computes the end value;
* **`HomotopySourceBasisIdentificationC`** (definition), **`specCoord_of_homotopySourceBasisC`**,
  `represented_eq_eta_normalizedEndC` (PROVED): the comparison with the class-level end (kept for
  the fold; not read by the leaf below);
* **`ChainOldEndAt`** (data; integrator ruling (a)): main's inner-limit datum and main's
  source-basis comparison, verbatim; `normalizedEnd_eq_chainView` (PROVED: the coherence is a
  theorem), `specCoord_of_chainOldEnd`, `chainOldEndAt_nonempty` (PROVED);
* **`E3Gap_coordinateSourceV2`** (definition) and **`gapCoordinate_of_homotopySourceV2`**
  (PROVED): the guarded source-comparison leaf over the package with views, phase 2 (chain branch:
  `ChainOldEndAt`), and the coordinate gap from it. The clearing field retains main's Λ-valued end
  assertion until the clearing input's edition over `𝒪[G]`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap)
open ZInQ.Manuscript.RC.Determinant (Lam OO evK sgnChar uK)
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun

attribute [local instance] ms3Fintype ms3DecEq

section SourceBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {N : Type} [Fintype N] [DecidableEq N]

/-- **The unit of the corrected expansion of a chain view** (tex 4151–4152, 4187–4194).
Definition. -/
def ChainView.unitE (V : ChainView C D F x U hU) : Lambdaˣ := Classical.choose V.htildeE

/-- The corrected expansion holds with it. PROVED. -/
theorem ChainView.unitE_spec (V : ChainView C D F x U hU) :
    IsTExpansion (lamToF (V.unitE : Lambda) * (etaF ℓ F x * V.vals V.ps.length))
      (D.uTilde F x) :=
  Classical.choose_spec V.htildeE

/-- **The unit-normalized end value of a chain view.** Definition. -/
def ChainView.normalizedEnd (V : ChainView C D F x U hU) : FractionRing Lambda :=
  lamToF (V.unitE : Lambda) * V.vals V.ps.length

/-- **The actual end of a chain view**: the model of the full support of the class-level chain,
augmented by its end class and its derived end functional, carried into `Frac 𝒪`. Definition. -/
def endBasedC (V : ChainView C D F x U hU) :
    BasedCx (FractionRing OO) ((Fin V.m0 ⊕ Unit) ⊕ cD2 V.m1 V.m2 V.ps.length)
      (cD1 V.m0 V.m1 V.ps.length ⊕ (Fin V.m2 ⊕ Unit)) :=
  basedMap ((V.chain.blockAt V.holds V.ps.length le_rfl).toFour.aug
    (V.chain.zP V.ps.length) (V.chain.lP V.ps.length)
    (V.chain.blockAt_cycle V.holds V.ps.length le_rfl)
    (V.chain.blockAt_closed V.holds V.ps.length le_rfl)).toBased iotaO

/-- The block orientation of the end. -/
abbrev endOrientationC (V : ChainView C D F x U hU) :=
  σBlock V.m0 (V.m1 + 4 * V.ps.length) V.m2

/-- **The augmented end computes the end value** (the link signs are one). PROVED. -/
theorem endBasedC_torsion (V : ChainView C D F x U hU) :
    iotaO (V.vals V.ps.length) = -torsion (endBasedC V) (endOrientationC V) := by
  have h := V.chain.vPrim_eq_chainV V.holds V.ps.length le_rfl
  rw [chainSign_eq_one, Units.val_one, Int.cast_one, one_mul] at h
  rw [V.vals_eq, ← h]
  unfold ChainMat.vPrim kmCoord
  rw [map_neg]
  exact congrArg Neg.neg (torsion_basedMap_field
    ((V.chain.blockAt V.holds V.ps.length le_rfl).toFour.aug
      (V.chain.zP V.ps.length) (V.chain.lP V.ps.length)
      (V.chain.blockAt_cycle V.holds V.ps.length le_rfl)
      (V.chain.blockAt_closed V.holds V.ps.length le_rfl)).toBased iotaO
    (endOrientationC V)).symm

/-- **The source-basis comparison at a chain view**: an augmented basis comparison of the source
with the actual end, with the unit of the corrected expansion. Definition (data). -/
def HomotopySourceBasisIdentificationC (src : HomotopyFamilySource F.b N)
    (V : ChainView C D F x U hU) : Type :=
  AugmentedBasisComparison (modelBased src.models U hU x) (endBasedC V)
    (modelOrientation src.models) (endOrientationC V) V.unitE
    (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
    (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

/-- **The comparison gives the unit-normalized end value.** PROVED. -/
theorem specCoord_of_homotopySourceBasisC (src : HomotopyFamilySource F.b N)
    (V : ChainView C D F x U hU) (B : HomotopySourceBasisIdentificationC src V) :
    specCoord src.models U hU x = iotaO V.normalizedEnd := by
  have hi : ∀ a : Lambda, iotaO (lamToF a) = algebraMap Lambda (FractionRing OO) a := by
    intro a
    rw [iotaO_algebraMap]
    exact (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) a).symm
  calc
    _ = -torsion (modelBased src.models U hU x) (modelOrientation src.models) := rfl
    _ = algebraMap Lambda (FractionRing OO) (V.unitE : Lambda) *
        (-torsion (endBasedC V) (endOrientationC V)) := by
      rw [B.toStableBasisComparison.torsion_eq]
      ring
    _ = iotaO V.normalizedEnd := by
      rw [← endBasedC_torsion V]
      unfold ChainView.normalizedEnd
      rw [map_mul, hi]

/-- **Every representation is the correction times the unit-normalized end value.** PROVED. -/
theorem represented_eq_eta_normalizedEndC (V : ChainView C D F x U hU)
    {e : Addr F.b → ℕ} {g : Addr F.b → Lam} (hrep : UTildeRep D F e g) :
    uK (O := OO) (e x) (g x) =
      evK (sgnChar x) (etaOf F (vqG ℓ F)) * iotaO V.normalizedEnd := by
  have hodd : ∀ q ∈ F.Q, Odd q := fun q hq =>
    (V.hprime q hq).1.odd_of_ne_two (V.hprime q hq).2
  have heq := (representedFraction_isTExpansion hrep x).unique_left V.unitE_spec
  rw [← iotaO_representedFraction, heq, evK_etaOf_vqG ℓ F hodd x]
  unfold ChainView.normalizedEnd
  simp only [map_mul]
  ring

/-- **Main's old end at a chain view** (integrator ruling (a): the clearing field keeps main's
Λ-valued end, no faithful re-type): main's inner-limit datum at the address and main's
source-basis comparison for it, verbatim. Definition (data). -/
structure ChainOldEndAt (src : HomotopyFamilySource F.b N) (V : ChainView C D F x U hU) :
    Type 1 where
  /-- main's inner-limit datum at the address -/
  Lold : CommonCoordinateLimitSTE C D F x U hU
  /-- main's source-basis comparison for it -/
  B : HomotopySourceBasisIdentification src Lold

/-- **Coherence (a theorem, not a field)**: main's unit-normalized end and the chain view's agree,
both being, after `η_x`, `t`-expansions of `ũ_x` up to their recorded units. PROVED. -/
theorem normalizedEnd_eq_chainView (Lold : CommonCoordinateLimitSTE C D F x U hU)
    (V : ChainView C D F x U hU) : normalizedEnd Lold = V.normalizedEnd := by
  have heq := (retainedUnit_spec Lold).2.unique_left V.unitE_spec
  have hmul : etaF ℓ F x * normalizedEnd Lold = etaF ℓ F x * V.normalizedEnd := by
    unfold normalizedEnd ChainView.normalizedEnd
    linear_combination heq
  exact mul_left_cancel₀ (etaF_ne_zero Lold) hmul

/-- **Main's comparison gives the chain view's unit-normalized end value.** PROVED. -/
theorem specCoord_of_chainOldEnd (src : HomotopyFamilySource F.b N)
    (V : ChainView C D F x U hU) (E : ChainOldEndAt src V) :
    specCoord src.models U hU x = iotaO V.normalizedEnd := by
  rw [specCoord_of_homotopySourceBasis src E.Lold E.B, normalizedEnd_eq_chainView]

/-- **Non-vacuity, relative**: main's pair at the address gives the old end at any chain view
there. PROVED. -/
theorem chainOldEndAt_nonempty (src : HomotopyFamilySource F.b N) (V : ChainView C D F x U hU)
    (Lold : CommonCoordinateLimitSTE C D F x U hU)
    (B : HomotopySourceBasisIdentification src Lold) : Nonempty (ChainOldEndAt src V) :=
  ⟨⟨Lold, B⟩⟩

end SourceBasis

section PackageBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageV2 W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b))

/-- **The guarded source-comparison leaf over the package with views, phase 2** (tex 4183–4194,
5509–5516, 5605–5617): the comparison with the actual end of the chain view at a chain address,
with the view's limit model at a no-chain address. Definition. -/
def E3Gap_coordinateSourceV2 : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain V => Nonempty (ChainOldEndAt src V)
      | .noChain V => Nonempty (HomotopySourceBasisIdentificationV src V)

/-- **The leaf gives the coordinate gap**: at a chain view from the unit-normalized end value, at
a no-chain view as in phase 1. PROVED. -/
theorem gapCoordinate_of_homotopySourceV2 (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hX : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src)
    (hB : E3Gap_coordinateSourceV2 pkg hF src Δ) :
    Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F)) Δ
      (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := by
  intro e g hrep x hx
  have hB' := hB hadm hh hX x hx
  generalize (pkg.fam Co Ce F hF).addr x = A at hB'
  cases A with
  | chain V =>
    obtain ⟨E⟩ := hB'
    rw [specCoord_of_chainOldEnd src V E]
    exact represented_eq_eta_normalizedEndC V hrep
  | noChain V =>
    obtain ⟨B⟩ := hB'
    rw [specCoord_of_homotopySourceBasisV src V B]
    have hodd : ∀ q ∈ F.Q, Odd q := fun q hq =>
      (V.hprime q hq).1.odd_of_ne_two (V.hprime q hq).2
    rw [← iotaO_representedFraction, (representedFraction_isTExpansion hrep x).unique_left
      V.htilde, V.uTilde_eq, evK_etaOf_vqG ℓ F hodd x,
      ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty V.hU0, map_one, one_mul]

end PackageBasis

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
